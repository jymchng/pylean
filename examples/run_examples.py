#!/usr/bin/env python3
"""Run every example in ``examples/theorems`` and ``examples/engineering``.

Each example is a standalone file executed in its own subprocess, so one
failure (or one polluted global environment) cannot affect the others.
By default an example is run with the current interpreter:

    python examples/theorems/01_implication.py

A file may override that with a directive comment in its first lines:

    # RUN: pylean check

which is expanded to ``python -m pylean.cli.main check <file>`` (the same
thing as the installed ``pylean`` command).  ``{file}`` in a directive is
replaced by the file's path relative to the repository root.

Exit status is 0 only when every example exits 0.  This is what the CI
"Examples" step runs, so examples cannot rot silently.
"""

from __future__ import annotations

import argparse
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import List, Optional

EXAMPLES_DIR = Path(__file__).resolve().parent
ROOT = EXAMPLES_DIR.parent
TRACKS = ("theorems", "engineering")
RUN_DIRECTIVE = re.compile(r"#\s*RUN:\s*(.+)$")


def command_for(path: Path) -> List[str]:
    """The argv for one example, honouring an optional ``# RUN:`` directive."""
    directive = "python {file}"
    for line in path.read_text(encoding="utf-8").splitlines()[:10]:
        match = RUN_DIRECTIVE.match(line.strip())
        if match:
            directive = match.group(1).strip()
            break
    parts = directive.format(file=path.relative_to(ROOT)).split()
    if parts[0] == "pylean":
        exe = shutil.which("pylean")
        if exe is not None:
            return [exe, *parts[1:]]
        return [sys.executable, "-W", "ignore", "-m", "pylean.cli.main",
                *parts[1:]]
    if parts[0] in ("python", "python3"):
        return [sys.executable, *parts[1:]]
    return parts


def collect(only: Optional[str] = None) -> List[Path]:
    files: List[Path] = []
    for track in TRACKS:
        for path in sorted((EXAMPLES_DIR / track).glob("*.py")):
            if path.name.startswith("_"):
                continue
            if only and only not in str(path):
                continue
            files.append(path)
    return files


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--only", metavar="SUBSTRING",
                        help="run only examples whose path contains it")
    parser.add_argument("--quiet", action="store_true",
                        help="print just the summary")
    args = parser.parse_args(argv)

    files = collect(args.only)
    if not files:
        print("no examples found", file=sys.stderr)
        return 1

    failures: List[Path] = []
    for path in files:
        cmd = command_for(path)
        if not args.quiet:
            print("=" * 72)
            print("$ " + " ".join(cmd))
        proc = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
        if not args.quiet:
            sys.stdout.write(proc.stdout)
            sys.stderr.write(proc.stderr)
        if proc.returncode != 0:
            failures.append(path)
            print("FAILED (exit %d): %s" % (proc.returncode, path),
                  file=sys.stderr)
            if args.quiet:
                sys.stdout.write(proc.stdout)
                sys.stderr.write(proc.stderr)
        elif not args.quiet:
            print("ok: " + path.relative_to(ROOT).as_posix())

    print()
    print("%d example(s) run, %d failure(s)" % (len(files), len(failures)))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
