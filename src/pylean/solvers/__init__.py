"""Optional solver backends.

**Trust boundary** (non-negotiable): a solver's ``sat``/``unsat`` answer
is *not* a proof.  Results obtained from a backend are always reported as
``UNVERIFIED (solver)``.  Certificates would need to be reconstructed in
PyLean's own logic before they could count as theorems; no backend
implements certificate reconstruction yet, so no solver result ever
enters the environment.

Backends register through :func:`register_backend` and are attempted in
registration order.  All backends are optional: PyLean works fully
without them.
"""

from __future__ import annotations

from typing import Callable, Dict, List, Optional

SolverFn = Callable[[str], Optional[str]]   # smt-lib script -> answer

_BACKENDS: Dict[str, SolverFn] = {}


def register_backend(name: str, fn: SolverFn) -> None:
    if name in _BACKENDS:
        raise ValueError("duplicate solver backend: " + name)
    _BACKENDS[name] = fn


def available_backends() -> List[str]:
    return sorted(_BACKENDS.keys())


def query(name: str, smtlib: str) -> Optional[str]:
    fn = _BACKENDS.get(name)
    if fn is None:
        raise KeyError("unknown solver backend: " + name)
    return fn(smtlib)


def try_all(smtlib: str) -> Dict[str, Optional[str]]:
    """Run every registered backend; returns name -> answer (or None)."""
    return {name: fn(smtlib) for name, fn in _BACKENDS.items()}


def reset_backends() -> None:
    _BACKENDS.clear()


# ---------------------------------------------------------------------------
# built-in backends (optional dependencies, guarded imports)
# ---------------------------------------------------------------------------

def _z3_backend(smtlib: str) -> Optional[str]:
    try:
        import z3  # type: ignore
    except ImportError:
        return None
    try:
        solver = z3.Solver()
        solver.from_string(smtlib)
        result = solver.check()
        if result == z3.sat:
            return "sat"
        if result == z3.unsat:
            return "unsat"
        return "unknown"
    except Exception:
        return None


def _sympy_backend(smtlib: str) -> Optional[str]:
    """A very small SymPy-backed checker for conjunctions of linear
    (in)equalities over free integer symbols.

    The backend parses a restricted SMT-LIB subset: ``(assert ...)`` and
    ``(check-sat)``.  It is a demonstration of the backend interface, not
    a general SMT solver.
    """
    try:
        import sympy  # type: ignore
    except ImportError:
        return None
    try:
        asserts = _parse_asserts(smtlib)
        if not asserts:
            return "sat"
        symbols = {}
        exprs = []
        for a in asserts:
            expr = _to_sympy(a, symbols, sympy)
            exprs.append(expr)
        # satisfiability over the reals is decided by sympy.solve; we ask
        # whether the conjunction has a solution
        combined = sympy.And(*exprs) if len(exprs) > 1 else exprs[0]
        free = list(symbols.values())
        sols = sympy.solve(combined, free, dict=True)
        return "sat" if sols else "unsat"
    except Exception:
        return None


def _parse_asserts(smtlib: str) -> List[str]:
    """Extract the assertion bodies from a tiny SMT-LIB script."""
    text = smtlib
    out = []
    idx = 0
    while True:
        start = text.find("(assert ", idx)
        if start < 0:
            break
        depth = 0
        i = start + len("(assert ")
        body_start = i
        while i < len(text):
            if text[i] == "(":
                depth += 1
            elif text[i] == ")":
                if depth == 0:
                    out.append(text[body_start:i].strip())
                    break
                depth -= 1
            i += 1
        idx = i
    return out


def _to_sympy(text: str, symbols: Dict[str, "sympy.Symbol"], sympy):
    """Translate a tiny SMT-LIB arithmetic expression to SymPy."""
    text = text.strip()
    if text.startswith("("):
        # (op arg1 arg2 ...)
        inner = text[1:-1].strip()
        parts = _split_top(inner)
        op = parts[0]
        args = [_to_sympy(a, symbols, sympy) for a in parts[1:]]
        if op in ("+", "-", "*", "and", "or"):
            if op == "and":
                return sympy.And(*args)
            if op == "or":
                return sympy.Or(*args)
            acc = args[0]
            for a in args[1:]:
                if op == "+":
                    acc = acc + a
                elif op == "-":
                    acc = acc - a
                else:
                    acc = acc * a
            return acc
        if op in ("=", "<", "<=", ">", ">="):
            left, right = args[0], args[1]
            return {"=": sympy.Eq, "<": sympy.Lt, "<=": sympy.Le,
                    ">": sympy.Gt, ">=": sympy.Ge}[op](left, right)
        if op == "not":
            return sympy.Not(args[0])
        raise ValueError("unsupported SMT operator: " + op)
    if text.lstrip("+-").isdigit():
        return sympy.Integer(text)
    if text not in symbols:
        symbols[text] = sympy.Symbol(text, integer=True)
    return symbols[text]


def _split_top(text: str) -> List[str]:
    parts = []
    depth = 0
    cur = []
    for ch in text:
        if ch == "(":
            depth += 1
            cur.append(ch)
        elif ch == ")":
            depth -= 1
            cur.append(ch)
        elif ch == " " and depth == 0:
            if cur:
                parts.append("".join(cur))
                cur = []
        else:
            cur.append(ch)
    if cur:
        parts.append("".join(cur))
    return parts


register_backend("sympy", _sympy_backend)
register_backend("z3", _z3_backend)
