"""The PyLean command-line interface.

Commands::

    pylean check file.py [file.py ...] [--json]
                                 elaborate and check theorems in files or
                                 directories
    pylean prove file.py [--json] [--timeout S]
                                 check statements, then theorem/proof pairs
    pylean interactive [file.py]  start an interactive proof session
    pylean inspect NAME [--json]  show a declaration (or a loaded module's
                                 declarations) and its dependencies
    pylean inspect-axioms NAME [--json]  list the axiom footprint of a theorem
    pylean search PATTERN [--json] search declarations by name
    pylean normalize EXPR         normalise a numeric expression
    pylean verify-program file.py [--json]
                                 verify contract-annotated functions
    pylean report file.py         verification report (JSON with --json)
    pylean certificate-verify file.json [--statement NAME] [--json]
                                 re-validate a serialised proof certificate
    pylean version                print the version
"""

from __future__ import annotations

import argparse
import json
import signal
import sys
import time
from typing import List, Optional

from pylean.version import __version__
from pylean.kernel import Environment, KernelError
from pylean.frontend.diagnostics import DiagnosticBag


def _load_user_module(env: Environment, path: str) -> List[str]:
    """Execute a Python file against ``env`` and return the new decls."""
    import os
    from pylean.modules import ModuleManager
    mgr = ModuleManager(env)
    info = mgr.load(path)
    return info.declarations


class CheckTimeout(Exception):
    """Raised when a ``--timeout`` bound expires (``check`` or ``prove``)."""


def _timeout_handler(signum, frame) -> None:
    raise CheckTimeout()


def _run_with_timeout(timeout: Optional[float], fn):
    """Run ``fn``, interrupted by ``CheckTimeout`` after ``timeout`` seconds.

    The bound is a ``SIGALRM`` timer: the kernel checker is ordinary Python,
    so the signal interrupts it at the next bytecode and the ``CheckTimeout``
    unwinds through the caller's ``finally`` blocks instead of leaving a
    half-loaded module behind.  ``None`` keeps the unbounded behaviour.
    """
    if timeout is None:
        return fn()
    if not hasattr(signal, "SIGALRM"):
        raise RuntimeError("--timeout is not supported on this platform")
    previous = signal.signal(signal.SIGALRM, _timeout_handler)
    signal.setitimer(signal.ITIMER_REAL, timeout)
    try:
        return fn()
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, previous)


def _load_with_timeout(env: Environment, path: str, timeout: Optional[float]):
    """Load one module, bounded by ``timeout`` seconds when it is given."""
    return _run_with_timeout(timeout, lambda: _load_user_module(env, path))


def _deadline_left(deadline: Optional[float]) -> Optional[float]:
    """Seconds left before ``deadline``; raises once it has passed.

    A zero or negative bound would *disable* ``setitimer`` rather than fire
    immediately, so an expired deadline is raised here instead of armed.
    """
    if deadline is None:
        return None
    remaining = deadline - time.monotonic()
    if remaining <= 0:
        raise CheckTimeout()
    return remaining


def _seconds_text(seconds: float) -> str:
    return ("%g" % seconds) + "s"


def _check_json_payload(path: str, ok: bool, theorems,
                        error: Optional[str] = None) -> dict:
    """The machine-readable result of ``pylean check --json FILE``."""
    return {
        "file": path,
        "ok": ok,
        "theorems_checked": sum(1 for t in theorems
                                if t["status"] == "ok"),
        "theorems": theorems,
        "error": error,
    }


def _declared_theorems(decls: List[str]) -> List[dict]:
    """Per-theorem entries for the declarations admitted to the env."""
    return [{"name": d, "status": "ok"} for d in decls]


def _rejected_theorems(decls: List[str]) -> List[dict]:
    """Entries for declarations admitted so far plus rejected proofs.

    The module loader stops at the first error, so on failure the
    environment only holds the declarations checked before it.  The
    theorem registry also records statements whose proof was rejected,
    which are reported as ``failed``.
    """
    from pylean import api
    theorems = _declared_theorems(decls)
    seen = set(decls)
    for name, decl in api._REGISTRY.items():
        if decl.value is None and name not in seen:
            theorems.append({"name": name, "status": "failed"})
    return theorems


def _emit_json(payload: dict) -> None:
    print(json.dumps(payload, indent=2))


def _kind_and_line(kind: str):
    """Split an obligation kind into its base and its loop line.

    ``vc_generator`` attributes a loop's obligations as
    ``"loop invariant preservation (line 7)"``.  The JSON carries the two
    pieces as data (``kind`` and ``loop_line``) so a tool does not have to
    parse the label; the human report keeps the joined spelling.
    """
    marker = " (line "
    at = kind.rfind(marker)
    if at < 0 or not kind.endswith(")"):
        return kind, None
    digits = kind[at + len(marker):-1]
    if not digits.isdigit():
        return kind, None
    return kind[:at], int(digits)


def _obligation_payload(o, line_offset: int = 0) -> dict:
    """One obligation in the --json report, with its attribution as data.

    ``line_offset`` is ``_line_offset``'s: the recorded line is relative to the
    function's source block, and the payload names the line in the file.
    """
    kind, loop_line = _kind_and_line(o.kind)
    if loop_line is not None:
        loop_line = loop_line + line_offset
    return {
        "kind": kind,
        "loop_line": loop_line,
        "status": o.status,
        "backend": o.backend,
        "reason": o.reason,
        "formula": str(o.formula),
    }


def _expand_paths(paths: List[str], suffix: str = ".py") -> List[str]:
    """Expand each path: a directory becomes its sorted, recursive files with
    ``suffix`` (``*.py`` for modules, ``*.json`` for certificate documents).

    A path that is not a directory is kept as given, so a missing file is
    reported by the loader (a clear error) rather than silently dropped.
    """
    import os
    expanded: List[str] = []
    for path in paths:
        if not os.path.isdir(path):
            expanded.append(path)
            continue
        found = sorted(
            os.path.join(dirpath, name)
            for dirpath, _dirnames, filenames in os.walk(path)
            for name in filenames if name.endswith(suffix))
        if not found:
            raise ValueError("no " + suffix + " files under " + path)
        expanded.extend(found)
    return expanded


STDIN_PATH = "-"
STDIN_NAME = "<stdin>"


def _read_stdin_module() -> str:
    """Materialise the program on standard input as a temporary module.

    The file is created in the current working directory, so the module's own
    directory - the one the loader resolves a module's imports against - is the
    directory the command was run from (docs/CLI.md).  The caller removes the
    returned path.

    Raises ``ValueError`` for an empty stream or an unwritable directory: both
    are reported as one ``ERROR:`` line by the command, never as a traceback.
    """
    import os
    import sys
    import tempfile
    source = sys.stdin.read()
    if not source.strip():
        raise ValueError("no program on standard input")
    try:
        fd, path = tempfile.mkstemp(prefix=".pylean-stdin-", suffix=".py",
                                   dir=os.getcwd())
    except OSError as e:
        raise ValueError("cannot create a module for standard input: " + str(e))
    with os.fdopen(fd, "w", encoding="utf-8") as f:
        f.write(source)
    return path


def _remove_modules(paths: List[str]) -> None:
    """Delete the temporary modules ``_read_stdin_module`` created."""
    import os
    for path in paths:
        try:
            os.unlink(path)
        except OSError:
            pass


def _prove_entries(jobs, failed_at: Optional[int] = None,
                   proofs_run: bool = True) -> List[dict]:
    """Per-theorem statement/proof status for the deferred proof jobs.

    ``jobs`` are in declaration order and proofs run in that order, so when
    the proof at ``failed_at`` is rejected the ones before it are proven, it
    is ``failed``, and the ones after it never ran.  With ``proofs_run``
    false - a statement error stopped the file before any proof - every
    statement that elaborated is reported as checked with no proof.
    """
    entries = []
    for i, (name, _, _) in enumerate(jobs):
        proof = "not_run"
        if proofs_run:
            if failed_at is None or i < failed_at:
                proof = "ok"
            elif i == failed_at:
                proof = "failed"
        entries.append({"name": name, "statement": "ok", "proof": proof})
    return entries


def _print_proved(jobs, upto: int) -> None:
    """List the theorems proved before a timeout stopped the file."""
    if upto <= 0:
        return
    print("proved %d theorem(s) before the timeout:" % upto)
    for thm_name, _, _ in jobs[:upto]:
        print("  " + thm_name)


def _prove_json_payload(path: str, ok: bool, statements_checked: int,
                        theorems, error: Optional[str] = None) -> dict:
    """The machine-readable result of ``pylean prove --json FILE``."""
    return {
        "file": path,
        "ok": ok,
        "statements_checked": statements_checked,
        "theorems": theorems,
        "error": error,
    }


def _check_one(name: str, path: str, as_json: bool, show_path: bool,
               timeout: Optional[float] = None) -> int:
    """Check one module; return 0 on success, 1 on a failure and 2 on a
    timeout.

    ``timeout`` bounds the check of this file (``check --timeout``): when it
    expires the file is reported as ``TIMEOUT`` and counts as a failure, which
    is a status a batch script can act on - unlike an interrupted process.  The
    timeout is its own status so a batch run can count it (see
    ``_print_summary``); every non-zero status is a failure for the exit code.
    """
    from pylean.api import reset_environment
    if show_path and not as_json:
        print("== " + name)
    prefix = (name + ": ") if show_path and not as_json else ""
    env = reset_environment()
    before = set(env.decl_names())
    try:
        decls = _load_with_timeout(env, path, timeout)
    except CheckTimeout:
        message = "TIMEOUT: checking stopped after " + _seconds_text(timeout)
        if as_json:
            _emit_json(_check_json_payload(
                name, False, _rejected_theorems(
                    sorted(set(env.decl_names()) - before)), message))
        else:
            print(prefix + message, file=sys.stderr)
        return 2
    except KernelError as e:
        if as_json:
            _emit_json(_check_json_payload(
                name, False, _rejected_theorems(
                    sorted(set(env.decl_names()) - before)),
                "KERNEL ERROR:\n" + e.render()))
        else:
            print(prefix + "KERNEL ERROR:\n" + e.render(), file=sys.stderr)
        return 1
    except Exception as e:
        if as_json:
            _emit_json(_check_json_payload(
                name, False, _rejected_theorems(
                    sorted(set(env.decl_names()) - before)),
                "ERROR: " + str(e)))
        else:
            print(prefix + "ERROR: " + str(e), file=sys.stderr)
        return 1
    if as_json:
        _emit_json(_check_json_payload(
            name, True, _declared_theorems(decls)))
    else:
        print("checked %d declaration(s):" % len(decls))
        for d in decls:
            print("  " + d)
    return 0


def _is_batch(files: List[str], paths: List[str]) -> bool:
    """Whether this invocation is a batch: several files, or a directory.

    A single file keeps its exact old output; a batch run gets the summary
    line, because that is when a reader has to count per-file blocks.
    """
    import os
    if len(paths) > 1:
        return True
    for path in files:
        if os.path.isdir(path):
            return True
    return False


def _print_summary(files: int, passed: int, failed: int,
                   timedout: int = 0) -> None:
    """Print the one-line batch summary on standard error.

    Standard error, not standard output: ``--json`` writes one JSON document
    per file to stdout and the summary must not join them.  The timeout count
    is only non-zero for ``check --timeout``; ``verify-program`` and
    ``report`` have no timeout and always print 0 there.
    """
    print("SUMMARY: %d file(s): %d passed, %d failed, %d timed out"
          % (files, passed, failed, timedout), file=sys.stderr)


def cmd_check(args) -> int:
    """Check one or more files, or every ``*.py`` under a directory.

    Every path is checked even after one fails, so the output covers the
    whole invocation; the exit status is 1 when any of them failed.  With
    ``--json`` each file prints its own JSON document (see docs/CLI.md).
    """
    as_json = getattr(args, "json", False)
    try:
        paths = _expand_paths(args.files)
    except ValueError as e:
        print("ERROR: " + str(e), file=sys.stderr)
        return 1
    # `-` is the program on standard input: it is materialised as a module in
    # the current directory and reported as `<stdin>`.
    entries = []
    temps: List[str] = []
    try:
        for path in paths:
            if path == STDIN_PATH:
                try:
                    tmp = _read_stdin_module()
                except ValueError as e:
                    print("ERROR: " + str(e), file=sys.stderr)
                    return 1
                temps.append(tmp)
                entries.append((STDIN_NAME, tmp))
            else:
                entries.append((path, path))
        batch = _is_batch(args.files, paths)
        show_path = len(entries) > 1
        timeout = getattr(args, "timeout", None)
        passed = 0
        failed = 0
        timedout = 0
        for name, path in entries:
            # `<stdin>` is always named, even as the only entry: the reader
            # cannot see it in the shell history the way they see a file.
            status = _check_one(name, path, as_json,
                                show_path or name == STDIN_NAME, timeout)
            if status == 0:
                passed += 1
            elif status == 2:
                timedout += 1
            else:
                failed += 1
        if batch:
            _print_summary(len(entries), passed, failed, timedout)
        return 1 if (failed + timedout) > 0 else 0
    finally:
        _remove_modules(temps)


def cmd_prove(args) -> int:
    """Check statements first, then proofs, reporting the two separately.

    Loading the module with proofs deferred means every ``@theorem``
    statement is elaborated and type-checked before any ``@prove`` script
    runs.  A statement error is therefore reported on its own, and a proof
    script is never run against a statement that failed to type-check.

    With ``--json`` the result is one object (``_prove_json_payload``) on
    standard output and nothing on standard error; the exit status is the
    same either way and the human text is unchanged without the flag.
    """
    as_json = getattr(args, "json", False)
    # `-` is the program on standard input, the same convention as `check`.
    name = args.file
    path = args.file
    tmp = ""
    if path == STDIN_PATH:
        try:
            tmp = _read_stdin_module()
        except ValueError as e:
            print("ERROR: " + str(e), file=sys.stderr)
            return 1
        name = STDIN_NAME
        path = tmp
    try:
        return _prove_one(name, path, as_json,
                          getattr(args, "timeout", None))
    finally:
        if tmp:
            _remove_modules([tmp])


def _prove_one(name: str, path: str, as_json: bool,
               timeout: Optional[float] = None) -> int:
    """The body of ``prove`` for one already-materialised module."""
    from pylean import api
    from pylean.tactics.engine import TacticError

    env = api.reset_environment()
    deadline = None if timeout is None else time.monotonic() + timeout
    jobs = []
    api._DEFERRED_PROOFS = jobs
    try:
        _load_with_timeout(env, path, _deadline_left(deadline))
    except CheckTimeout:
        message = "TIMEOUT: checking stopped after " + _seconds_text(timeout)
        if as_json:
            _emit_json(_prove_json_payload(
                name, False, len(jobs),
                _prove_entries(jobs, proofs_run=False), message))
        else:
            print(message, file=sys.stderr)
        return 1
    except KernelError as e:
        message = "STATEMENT ERROR:\n" + e.render()
        if as_json:
            _emit_json(_prove_json_payload(
                name, False, len(jobs),
                _prove_entries(jobs, proofs_run=False), message))
        else:
            print(message, file=sys.stderr)
        return 1
    except Exception as e:
        message = "ERROR: " + str(e)
        if as_json:
            _emit_json(_prove_json_payload(
                name, False, len(jobs),
                _prove_entries(jobs, proofs_run=False), message))
        else:
            print(message, file=sys.stderr)
        return 1
    finally:
        api._DEFERRED_PROOFS = None

    if not as_json:
        print("checked %d statement(s)" % len(jobs))
        sys.stdout.flush()
    for index, (thm_name, statement, proof_fn) in enumerate(jobs):
        try:
            _run_with_timeout(
                _deadline_left(deadline),
                lambda: api._check_proof(env, thm_name, statement,
                                         proof_fn))
        except CheckTimeout:
            message = ("TIMEOUT: proving stopped after "
                       + _seconds_text(timeout))
            if as_json:
                _emit_json(_prove_json_payload(
                    name, False, len(jobs),
                    _prove_entries(jobs, failed_at=index), message))
            else:
                print(message, file=sys.stderr)
                _print_proved(jobs, index)
            return 1
        except (KernelError, TacticError) as e:
            detail = e.render() if isinstance(e, KernelError) else str(e)
            message = "PROOF ERROR (%s):\n%s" % (thm_name, detail)
            if as_json:
                _emit_json(_prove_json_payload(
                    name, False, len(jobs),
                    _prove_entries(jobs, failed_at=index), message))
            else:
                print(message, file=sys.stderr)
            return 1
        except Exception as e:
            message = "PROOF ERROR (%s): %s" % (thm_name, e)
            if as_json:
                _emit_json(_prove_json_payload(
                    name, False, len(jobs),
                    _prove_entries(jobs, failed_at=index), message))
            else:
                print(message, file=sys.stderr)
            return 1
    if as_json:
        _emit_json(_prove_json_payload(
            name, True, len(jobs), _prove_entries(jobs)))
    else:
        print("proved %d theorem(s):" % len(jobs))
        for thm_name, _, _ in jobs:
            print("  " + thm_name)
    return 0


def cmd_interactive(args) -> int:
    from pylean.api import reset_environment
    from pylean.interactive.repl import InteractiveSession
    env = reset_environment()
    statement = None
    name = "interactive"
    if args.file:
        _load_user_module(env, args.file)
        # find the last proven theorem to continue interactively
        theorems = env.of_kind(env.TheoremDecl.kind if False else
                               __import__("pylean.kernel",
                                          fromlist=["DeclarationKind"]
                                          ).DeclarationKind.THEOREM)
        if theorems:
            statement = theorems[-1].type
            name = theorems[-1].name
    if statement is None:
        from pylean.kernel import Pi, Const, level_one, App, Var
        Nat = Const("Nat")
        Zero = Const("Nat.zero")
        statement = Pi("n", Nat,
                       App(App(App(Const("Eq", (level_one(),)), Nat),
                               App(App(Const("Nat.add"), Var(0)), Zero)),
                           Var(0)))
        name = "add_zero"
    session = InteractiveSession(env, statement, name)
    print(session.header())
    print(session.current_view())
    while True:
        try:
            line = input("pylean> ")
        except EOFError:
            return 0
        out = session.execute(line)
        print(out)
        if session.finished:
            return 0
        if session.failed:
            return 1


def _module_entries(env, name: str):
    """The declarations a module registered in ``env`` offers, or None.

    A module is what the module system loaded into the environment
    (``env.modules()`` maps its name to the declarations it added), so the
    entries are read back from the environment rather than from the file:
    name, kind and pretty-printed type, sorted by name.
    """
    modules = env.modules()
    if name not in modules:
        return None
    from pylean.interactive.pretty import pretty
    entries = []
    seen = set()
    for decl_name in sorted(modules[name]):
        if decl_name in seen:
            continue
        seen.add(decl_name)
        try:
            decl = env.get(decl_name)
        except KeyError:
            # The module record names a declaration the environment no longer
            # holds; listing it with a made-up kind would be worse than
            # leaving it out.
            continue
        entries.append({
            "name": decl.name,
            "kind": decl.kind.value,
            "type": pretty(decl.type),
        })
    return entries


def _pad(text: str, width: int) -> str:
    out = text
    while len(out) < width:
        out += " "
    return out


def cmd_inspect(args) -> int:
    from pylean.api import get_environment
    from pylean.interactive.pretty import pretty
    env = get_environment()
    as_json = getattr(args, "json", False)
    try:
        decl = env.get(args.name)
    except KeyError:
        entries = _module_entries(env, args.name)
        if entries is None:
            print("unknown declaration: " + args.name, file=sys.stderr)
            return 1
        if as_json:
            _emit_json(entries)
            return 0
        print("module: " + args.name)
        wname = 0
        wkind = 0
        for e in entries:
            if len(e["name"]) > wname:
                wname = len(e["name"])
            if len(e["kind"]) > wkind:
                wkind = len(e["kind"])
        for e in entries:
            print("  " + _pad(e["name"], wname + 2)
                  + _pad(e["kind"], wkind + 2) + e["type"])
        return 0
    deps = env.direct_dependencies(decl.name)
    if as_json:
        _emit_json({
            "name": decl.name,
            "kind": decl.kind.value,
            "type": pretty(decl.type),
            "dependencies": deps,
        })
        return 0
    print("name:      " + decl.name)
    print("kind:      " + decl.kind.value)
    if decl.levels:
        print("levels:    " + ", ".join(decl.levels))
    print("type:      " + pretty(decl.type))
    value = getattr(decl, "value", None)
    if value is not None:
        print("value:     " + pretty(value)[:400])
    if deps:
        print("depends on: " + ", ".join(deps))
    return 0


def cmd_inspect_axioms(args) -> int:
    from pylean.api import get_environment
    env = get_environment()
    try:
        axioms = env.transitive_axioms(args.name)
    except KeyError:
        print("unknown declaration: " + args.name, file=sys.stderr)
        return 1
    if getattr(args, "json", False):
        # transitive_axioms already walks the whole dependency graph, so the
        # list is the transitive footprint and the flag says so.
        _emit_json({
            "name": args.name,
            "axioms": list(axioms),
            "transitive": True,
        })
        return 0
    if axioms:
        print("axiom footprint of %s:" % args.name)
        for a in axioms:
            print("  " + a)
    else:
        print("%s depends on no axioms" % args.name)
    return 0


def cmd_search(args) -> int:
    """Search the declaration names for a regular expression.

    PATTERN is a Python regular expression matched anywhere in the name
    (``re.search``), case-insensitively so a plain word keeps the behaviour
    it had as a substring.  An invalid pattern is one clear error line
    naming it and the parser's reason, and exit 1 - never a traceback.
    """
    import re
    from pylean.api import get_environment
    try:
        regex = re.compile(args.pattern, re.IGNORECASE)
    except re.error as e:
        print("ERROR: invalid search pattern %r: %s" % (args.pattern, e),
              file=sys.stderr)
        return 1
    env = get_environment()
    # decl_names() is the environment's sorted, cached name list, so the
    # output order is that sort and not the order declarations were inserted;
    # --json reads the same list and prints the same order.
    matches = [n for n in env.decl_names() if regex.search(n)]
    if getattr(args, "json", False):
        from pylean.interactive.pretty import pretty
        _emit_json([{"name": n,
                     "kind": env.get(n).kind.value,
                     "type": pretty(env.get(n).type)}
                    for n in matches])
        return 0
    for m in matches:
        print(m)
    print("(%d match(es))" % len(matches))
    return 0


def cmd_normalize(args) -> int:
    from pylean.api import get_environment
    from pylean.kernel import Reducer, Const, App
    env = get_environment()
    # evaluate a Nat expression like "2 + 3"
    expr = args.expression.strip()
    import re
    tokens = re.findall(r"\d+|[+*]|Nat\.zero|Nat\.succ", expr)
    red = Reducer(env)

    def build():
        vals = []
        ops = []
        for t in tokens:
            if t.isdigit():
                vals.append(_num(int(t)))
            elif t == "Nat.zero":
                vals.append(Const("Nat.zero"))
            elif t in ("+", "*"):
                ops.append(t)
        while ops and len(vals) >= 2:
            op = ops.pop(0)
            a = vals.pop(0)
            b = vals.pop(0)
            if op == "+":
                vals.insert(0, App(App(Const("Nat.add"), a), b))
            else:
                vals.insert(0, App(App(Const("Nat.mul"), a), b))
        return vals[0] if vals else None

    def _num(n):
        result = Const("Nat.zero")
        for _ in range(n):
            result = App(Const("Nat.succ"), result)
        return result

    term = build()
    if term is None:
        print("could not parse the expression", file=sys.stderr)
        return 1
    print(red.nf(term).to_string())
    return 0


def _source_lines(path: str):
    """The verified file's lines, for the report's source attribution.

    Returns None when the file cannot be read: the report is still printed,
    just without the `line N:` text it would add under a FAILED obligation.
    """
    try:
        with open(path, encoding="utf-8") as fh:
            return fh.read().splitlines()
    except OSError:
        return None


def _line_offset(fn) -> int:
    """Where ``fn``'s source block starts in its file, as a 0-based offset.

    The verifier translates ``inspect.getsource(fn)`` - the function and its
    decorators - so the line numbers it records are relative to that block.
    The report prints them against the file, so the block's first file line
    (``inspect.getsourcelines``) is subtracted here, at the one place that
    knows both.
    """
    import inspect
    try:
        return inspect.getsourcelines(fn)[1] - 1
    except (OSError, TypeError):
        return 0


def _verify_file(path: str, as_json: bool, show_path: bool = False) -> int:
    import importlib.util
    from pylean.verification import verify_program
    from pylean.kernel import Environment as Env
    if show_path and not as_json:
        print("== " + path)
    # execute the module in a sandboxed namespace to collect functions
    spec = importlib.util.spec_from_file_location("pylean_vfile", path)
    module = importlib.util.module_from_spec(spec)
    try:
        spec.loader.exec_module(module)
    except Exception as e:
        print("ERROR loading " + path + ": " + str(e), file=sys.stderr)
        return 1
    targets = []
    for name in dir(module):
        fn = getattr(module, name)
        if callable(fn) and getattr(fn, "__pylean_contract__", False):
            targets.append(fn)
    if not targets:
        print("no @contract functions found in " + path)
        return 0
    reports = []
    offsets = {}
    ok = True
    for fn in targets:
        try:
            report = verify_program(fn)
        except Exception as e:
            print("ERROR verifying %s: %s" % (fn.__name__, e),
                  file=sys.stderr)
            ok = False
            continue
        reports.append(report)
        offset = _line_offset(fn)
        offsets[report.function] = offset
        if not as_json:
            print(report.render(_source_lines(path), offset))
            print()
        if not report.verified:
            ok = False
    if as_json:
        payload = []
        for r in reports:
            payload.append({
                "function": r.function,
                "verified": r.verified,
                "obligations": [
                    _obligation_payload(o, offsets[r.function])
                    for o in r.obligations],
            })
        print(json.dumps(payload, indent=2))
    return 0 if ok else 1


def _verify_paths(files: List[str], as_json: bool) -> int:
    """Verify every file, or every ``*.py`` under a directory.

    A directory is expanded recursively and sorted, exactly as ``check``
    does (``_expand_paths``).  Every file is processed even after one fails,
    so the output covers the whole invocation, and the exit status is 1 when
    any file has an unresolved obligation.
    """
    try:
        paths = _expand_paths(files)
    except ValueError as e:
        print("ERROR: " + str(e), file=sys.stderr)
        return 1
    batch = _is_batch(files, paths)
    show_path = len(paths) > 1
    passed = 0
    failed = 0
    for path in paths:
        if _verify_file(path, as_json, show_path) == 0:
            passed += 1
        else:
            failed += 1
    if batch:
        _print_summary(len(paths), passed, failed)
    return 1 if failed > 0 else 0


def cmd_verify_program(args) -> int:
    return _verify_paths(args.files, as_json=getattr(args, "json", False))


def cmd_report(args) -> int:
    return _verify_paths(args.files, as_json=args.json)


def cmd_version(args) -> int:
    print("PyLean " + __version__)
    return 0


def _certificate_one(path: str, as_json: bool, statement: str,
                     show_path: bool) -> int:
    """Re-validate one certificate document; 0 verified, 1 rejected.

    The document is read and parsed first (a malformed one never reaches the
    kernel), then handed to ``check_certificate`` against a fresh standard
    library.  A rejection is 1: a certificate is either independently
    verified or it is not.
    """
    from pylean.api import reset_environment
    from pylean.cli.certificate import CertificateError, load_certificate
    from pylean.kernel.certificates import check_certificate

    def fail(message: str, name=None, axioms=None, kernel_version=None):
        payload = {
            "file": path,
            "ok": False,
            "name": name,
            "axioms": axioms or [],
            "kernel_version": kernel_version,
            "error": message,
        }
        if as_json:
            _emit_json(payload)
        else:
            print("CERTIFICATE ERROR: " + message, file=sys.stderr)
        return 1

    if show_path and not as_json:
        print("== " + path)
    try:
        with open(path, encoding="utf-8") as fh:
            text = fh.read()
    except OSError as e:
        return fail("cannot read " + path + ": " + str(e))
    try:
        cert = load_certificate(text)
    except CertificateError as e:
        return fail(str(e))

    env = reset_environment()
    if statement:
        # The certificate says what it proves, but nothing said it is the
        # theorem the caller asked for: a valid certificate for a *different*
        # statement passes check_certificate. `--statement NAME` compares the
        # recorded statement with the declaration of that name before the
        # kernel re-checks anything, using definitional equality because the
        # statement was rebuilt from text (binder names and unfolding may
        # differ while the proposition does not).
        from pylean.kernel import Converter
        decl = env.find(statement)
        if decl is None:
            return fail("unknown declaration: " + statement,
                        cert.name, cert.axioms, cert.kernel_version)
        if not Converter(env).is_def_eq(cert.statement, decl.type):
            return fail(
                "statement mismatch: the certificate proves %s, but %s is "
                "declared as %s" % (cert.statement.to_string(),
                                    statement, decl.type.to_string()),
                cert.name, cert.axioms, cert.kernel_version)
    report = check_certificate(env, cert)
    payload = {
        "file": path,
        "ok": report.ok,
        "name": cert.name,
        "axioms": list(cert.axioms),
        "kernel_version": cert.kernel_version,
        "error": None if report.ok else report.message,
    }
    if as_json:
        _emit_json(payload)
    else:
        print("certificate: " + cert.name)
        print("  kernel version: " + cert.kernel_version)
        axioms = list(cert.axioms)
        print("  axioms: " + (", ".join(axioms) if axioms else "none"))
        if report.ok:
            print("  result: VERIFIED")
        else:
            print("  result: REJECTED: " + report.message)
    return 0 if report.ok else 1


def _certificate_emit(name: str, as_json: bool) -> int:
    """The producing half: NAME's certificate in the reader's schema."""
    from pylean.api import reset_environment
    from pylean.kernel.certificates import make_certificate

    def fail(message: str):
        payload = {
            "file": None,
            "ok": False,
            "name": None,
            "axioms": [],
            "kernel_version": None,
            "error": message,
        }
        if as_json:
            _emit_json(payload)
        else:
            print("CERTIFICATE ERROR: " + message, file=sys.stderr)
        return 1

    env = reset_environment()
    decl = env.find(name)
    if decl is None:
        return fail("unknown declaration: " + name)
    value = getattr(decl, "value", None)
    if value is None:
        return fail("declaration %s has no proof term to certify" % name)
    try:
        cert = make_certificate(env, name, decl.type, value)
    except KernelError as e:
        return fail("the kernel rejected %s's declaration: %s"
                    % (name, e.message))
    print(json.dumps(cert.to_dict(), indent=2))
    return 0


def cmd_certificate_verify(args) -> int:
    """Re-validate serialised proof certificates with the kernel.

    Every file argument is processed - several files, or a directory expanded
    recursively to its sorted ``*.json`` - and every document is attempted
    even after one is rejected, so the exit status (1 when any was rejected)
    covers the whole invocation.  A batch run ends with one summary line on
    standard error, like ``check``'s, which keeps ``--json``'s documents on
    standard output machine-readable.

    With ``--emit NAME`` the command does the opposite: it builds the
    certificate of the standard library's declaration ``NAME`` and prints it
    in the same schema, so the verifier can be run on it unchanged.  ``--emit``
    is one document, so it takes no certificate files.
    """
    as_json = getattr(args, "json", False)
    emit = getattr(args, "emit", None)
    files = list(getattr(args, "file", []) or [])
    if emit:
        if files:
            print("usage: --emit NAME writes one certificate and takes no "
                  "certificate files", file=sys.stderr)
            return 2
        return _certificate_emit(emit, as_json)

    try:
        paths = _expand_paths(files, ".json")
    except ValueError as e:
        print("ERROR: " + str(e), file=sys.stderr)
        return 1
    batch = _is_batch(files, paths)
    show_path = len(paths) > 1
    verified = 0
    rejected = 0
    for path in paths:
        if _certificate_one(path, as_json, getattr(args, "statement", None),
                            show_path) == 0:
            verified += 1
        else:
            rejected += 1
    if batch:
        print("SUMMARY: %d certificate(s): %d verified, %d rejected"
              % (len(paths), verified, rejected), file=sys.stderr)
    return 1 if rejected > 0 else 0


def _positive_seconds(text: str) -> float:
    """argparse type for ``--timeout``: a positive number of seconds."""
    try:
        value = float(text)
    except ValueError:
        raise argparse.ArgumentTypeError("not a number: " + text)
    if value <= 0:
        raise argparse.ArgumentTypeError("must be positive: " + text)
    return value


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="pylean",
        description="PyLean: a Python-native theorem prover")
    sub = parser.add_subparsers(dest="command")

    p = sub.add_parser("check", help="check a file of theorems")
    p.add_argument("files", nargs="+", metavar="FILE",
                   help="files, or directories to search recursively")
    p.add_argument("--json", action="store_true",
                   help="print a machine-readable result per file")
    p.add_argument("--timeout", type=_positive_seconds, default=None,
                   metavar="SECONDS",
                   help="stop checking a file after SECONDS and report a "
                        "timeout")
    p.set_defaults(fn=cmd_check)

    p = sub.add_parser("prove", help="check statements then proofs in a file")
    p.add_argument("file")
    p.add_argument("--json", action="store_true",
                   help="print a machine-readable result")
    p.add_argument("--timeout", type=_positive_seconds, default=None,
                   metavar="SECONDS",
                   help="stop proving a file after SECONDS and report a "
                        "timeout")
    p.set_defaults(fn=cmd_prove)

    p = sub.add_parser("interactive", help="interactive proof session")
    p.add_argument("file", nargs="?")
    p.set_defaults(fn=cmd_interactive)

    p = sub.add_parser("inspect", help="inspect a declaration")
    p.add_argument("name")
    p.add_argument("--json", action="store_true",
                   help="print a machine-readable result")
    p.set_defaults(fn=cmd_inspect)

    p = sub.add_parser("inspect-axioms", help="axiom footprint of a theorem")
    p.add_argument("name")
    p.add_argument("--json", action="store_true",
                   help="print a machine-readable result")
    p.set_defaults(fn=cmd_inspect_axioms)

    p = sub.add_parser("search", help="search declarations")
    p.add_argument("pattern")
    p.add_argument("--json", action="store_true",
                   help="print a machine-readable result")
    p.set_defaults(fn=cmd_search)

    p = sub.add_parser("normalize", help="normalise a numeric expression")
    p.add_argument("expression")
    p.set_defaults(fn=cmd_normalize)

    p = sub.add_parser("verify-program", help="verify contract-annotated "
                                               "functions in a file")
    p.add_argument("files", nargs="+", metavar="FILE",
                   help="files, or directories to search recursively")
    p.add_argument("--json", action="store_true",
                   help="print a machine-readable report")
    p.set_defaults(fn=cmd_verify_program)

    p = sub.add_parser("report", help="verification report (JSON with --json)")
    p.add_argument("files", nargs="+", metavar="FILE",
                   help="files, or directories to search recursively")
    p.add_argument("--json", action="store_true")
    p.set_defaults(fn=cmd_report)

    p = sub.add_parser("version", help="print the version")
    p.set_defaults(fn=cmd_version)

    p = sub.add_parser("certificate-verify",
                       help="re-validate a serialised proof certificate, "
                            "or write one")
    source = p.add_mutually_exclusive_group(required=True)
    source.add_argument("file", nargs="*", metavar="FILE",
                        help="certificate documents to re-validate, or a "
                             "directory to expand recursively")
    source.add_argument("--emit", metavar="NAME",
                        help="write the certificate of NAME as JSON instead "
                             "of reading one")
    p.add_argument("--json", action="store_true",
                   help="print the result as one JSON object (ignored by "
                        "--emit, whose document is already JSON)")
    p.add_argument("--statement", metavar="NAME",
                   help="require the certificate's statement to be the "
                        "declaration of NAME in the standard library")
    p.set_defaults(fn=cmd_certificate_verify)
    return parser


def main(argv: Optional[List[str]] = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if not args.command:
        parser.print_help()
        return 0
    return args.fn(args)


if __name__ == "__main__":
    sys.exit(main())
