#!/usr/bin/env python
"""Benchmark the trusted kernel's type checking.

Measures two things with the standard library only:

* ``stdlib-check`` -- re-checking every proof term the standard library
  declares (``TheoremDecl``) against its statement with a fresh
  :class:`~pylean.kernel.TypeChecker`.
* ``generated-check`` -- checking a small generated proof: a chain of
  ``eq_trans`` applications whose length is set by ``--size``.

Each benchmark is repeated (``--repeats``, after ``--warmup`` runs that
are not timed) and the median, minimum and maximum are reported in
milliseconds.  With ``--ceiling-ms`` (or the per-benchmark overrides) the
process exits non-zero when a median exceeds its ceiling, so CI can gate
on it.

Because a single check can be shorter than the clock's resolution, one
timed sample repeats the workload as many times as needed to last at
least ``--target-ms`` and reports the time per iteration.  The iteration
count is calibrated automatically (``--inner`` fixes it instead).

The kernel is pure Python, so absolute numbers depend on the machine; the
point of the harness is to make a slowdown visible, not to hit a target.

Usage::

    python scripts/bench.py
    python scripts/bench.py --repeats 9 --size 120
    python scripts/bench.py --ceiling-ms 50
"""

from __future__ import annotations

import argparse
import json
import os
import statistics
import sys
import time
from typing import Callable, Dict, List, Optional


def _ensure_importable() -> None:
    """Import from the checkout when PyLean is not installed."""
    try:
        import pylean  # noqa: F401
    except ImportError:
        root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
        sys.path.insert(0, os.path.join(root, "src"))


_ensure_importable()

from pylean.kernel import (  # noqa: E402
    App,
    Const,
    DeclarationKind,
    DefDecl,
    Environment,
    TheoremDecl,
    TypeChecker,
    level_one,
)
from pylean.stdlib import build_stdlib  # noqa: E402


def _eq_nat(a, b):
    return App(App(App(Const("Eq", (level_one(),)), Const("Nat")), a), b)


def _refl_nat():
    return App(App(Const("Eq.refl", (level_one(),)), Const("Nat")),
               Const("Nat.zero"))


def generate_proof(size: int):
    """A proof of ``Eq Nat zero zero`` as ``size`` nested ``eq_trans`` steps.

    Each step is ``eq_trans Nat zero zero zero refl inner``; the kernel
    has to infer and check every application, so the work grows with the
    chain length.  Deterministic, so runs are comparable.
    """
    if size < 0:
        raise ValueError("size must be non-negative")
    proof = _refl_nat()
    for _ in range(size):
        proof = App(App(App(App(App(App(Const("eq_trans"),
                                        Const("Nat")),
                                    Const("Nat.zero")),
                                Const("Nat.zero")),
                            Const("Nat.zero")),
                        _refl_nat()),
                    proof)
    return proof


def stdlib_proofs(env: Environment) -> List[TheoremDecl]:
    """Every theorem the standard library declared, in a stable order."""
    decls = env.of_kind(DeclarationKind.THEOREM)
    return sorted(decls, key=lambda d: d.name)


class Benchmark:
    """One named measurement: a sample function plus what it covers."""

    def __init__(self, name: str, detail: str,
                 sample: Callable[[], None]) -> None:
        self.name = name
        self.detail = detail
        self.sample = sample


def synthetic_env(n: int) -> Environment:
    """An environment with ``n`` synthetic definitions.

    The environment is the symbol table every check goes through, so its
    lookup cost is the kernel's baseline cost; ``n`` is the scale a large
    standard library or a batch of loaded modules reaches.
    """
    env = Environment()
    for i in range(n):
        env.add(DefDecl("bench.d%d" % i, (), Const("Nat"),
                        Const("Nat.zero")))
    return env


def make_env_benchmarks(n: int) -> List[Benchmark]:
    """Lookup, contains, decl_names and of_kind over ``n`` declarations."""
    env = synthetic_env(n)
    names = env.decl_names()
    present = names[len(names) // 2]

    def find_all() -> None:
        for name in names:
            env.find(name)

    def has_all() -> None:
        for name in names:
            env.has(name)

    def get_all() -> None:
        for name in names:
            env.get(name)

    def decl_names() -> None:
        env.decl_names()

    def of_kind() -> None:
        env.of_kind(DeclarationKind.DEF)

    return [
        Benchmark("env-find", f"{n} declarations, find each", find_all),
        Benchmark("env-has", f"{n} declarations, has each", has_all),
        Benchmark("env-get", f"{n} declarations, get each", get_all),
        Benchmark("env-decl-names", f"{n} declarations, decl_names()",
                  decl_names),
        Benchmark("env-of-kind", f"{n} declarations, of_kind(DEF)", of_kind),
    ]


def make_benchmarks(env: Environment, size: int) -> List[Benchmark]:
    proofs = stdlib_proofs(env)

    def check_stdlib() -> None:
        tc = TypeChecker(env)
        for decl in proofs:
            tc.check_proof(decl.value, decl.type)

    generated = generate_proof(size)
    generated_ty = _eq_nat(Const("Nat.zero"), Const("Nat.zero"))

    def check_generated() -> None:
        TypeChecker(env).check_proof(generated, generated_ty)

    return [
        Benchmark("stdlib-check",
                  f"{len(proofs)} standard-library proof terms", check_stdlib),
        Benchmark("generated-check",
                  f"eq_trans chain of length {size}", check_generated),
    ]


def _time_once(bench: Benchmark, inner: int) -> int:
    """Run ``inner`` samples; return the elapsed nanoseconds."""
    start = time.perf_counter_ns()
    for _ in range(inner):
        bench.sample()
    return time.perf_counter_ns() - start


def calibrate(bench: Benchmark, target_ns: int) -> int:
    """Smallest iteration count whose sample lasts at least ``target_ns``.

    The clock on some machines (notably VMs) only ticks every few
    milliseconds, so a single short check can measure as zero.  Scaling
    the work up until it is well above the clock's resolution keeps the
    per-iteration number meaningful.
    """
    inner = 1
    while True:
        elapsed = _time_once(bench, inner)
        if elapsed >= target_ns:
            return inner
        if elapsed <= 0:
            inner *= 10
        else:
            factor = target_ns / elapsed
            inner = max(inner + 1, int(inner * factor * 1.2) + 1)


def run(bench: Benchmark, repeats: int, warmup: int, target_ms: float,
        inner: Optional[int] = None) -> Dict[str, float]:
    """Time ``repeats`` samples (in ms/iteration) after ``warmup`` runs."""
    for _ in range(warmup):
        bench.sample()
    target_ns = int(target_ms * 1e6)
    iters = inner if inner is not None else calibrate(bench, target_ns)
    samples: List[float] = []
    for _ in range(repeats):
        elapsed = _time_once(bench, iters)
        samples.append(elapsed / iters / 1e6)
    return {
        "median_ms": statistics.median(samples),
        "min_ms": min(samples),
        "max_ms": max(samples),
        "iters": iters,
    }


def parse_args(argv: Optional[List[str]]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Benchmark kernel type checking (stdlib only).")
    parser.add_argument("--repeats", type=int, default=5,
                        help="timed samples per benchmark (default: 5)")
    parser.add_argument("--warmup", type=int, default=1,
                        help="untimed samples before timing (default: 1)")
    parser.add_argument("--env-size", type=int, default=10000,
                        help="declarations in the environment benchmarks "
                             "(default: 10000)")
    parser.add_argument("--size", type=int, default=80,
                        help="eq_trans chain length for the generated proof "
                             "(default: 80)")
    parser.add_argument("--target-ms", type=float, default=200.0,
                        help="minimum duration of one timed sample; the "
                             "iteration count is calibrated to reach it "
                             "(default: 200)")
    parser.add_argument("--inner", type=int, default=None,
                        help="fixed iterations per sample (skips calibration)")
    parser.add_argument("--ceiling-ms", type=float, default=None,
                        help="fail when a benchmark's median exceeds this "
                             "many milliseconds")
    parser.add_argument("--stdlib-ceiling-ms", type=float, default=None,
                        help="override --ceiling-ms for stdlib-check")
    parser.add_argument("--generated-ceiling-ms", type=float, default=None,
                        help="override --ceiling-ms for generated-check")
    parser.add_argument("--json", action="store_true",
                        help="print the results as JSON")
    args = parser.parse_args(argv)
    if args.repeats < 1:
        parser.error("--repeats must be at least 1")
    if args.warmup < 0:
        parser.error("--warmup must be non-negative")
    if args.size < 0:
        parser.error("--size must be non-negative")
    if args.env_size < 1:
        parser.error("--env-size must be at least 1")
    if args.target_ms <= 0:
        parser.error("--target-ms must be positive")
    if args.inner is not None and args.inner < 1:
        parser.error("--inner must be at least 1")
    return args


def _ceiling_for(args: argparse.Namespace, name: str) -> Optional[float]:
    override = {
        "stdlib-check": args.stdlib_ceiling_ms,
        "generated-check": args.generated_ceiling_ms,
    }.get(name)
    return override if override is not None else args.ceiling_ms


def exceeded(median_ms: float, ceiling_ms: Optional[float]) -> bool:
    """Does ``median_ms`` exceed the ceiling?  No ceiling never does."""
    return ceiling_ms is not None and median_ms > ceiling_ms


def main(argv: Optional[List[str]] = None) -> int:
    args = parse_args(argv)
    env = build_stdlib()
    results = []
    benches = make_benchmarks(env, args.size) + make_env_benchmarks(args.env_size)
    for bench in benches:
        stats = run(bench, args.repeats, args.warmup, args.target_ms,
                    args.inner)
        ceiling = _ceiling_for(args, bench.name)
        stats["ceiling_ms"] = ceiling
        stats["exceeded"] = exceeded(stats["median_ms"], ceiling)
        results.append({"name": bench.name, "detail": bench.detail, **stats})

    if args.json:
        print(json.dumps({"repeats": args.repeats, "warmup": args.warmup,
                          "size": args.size, "benchmarks": results},
                         indent=2))
    else:
        print(f"repeats={args.repeats} warmup={args.warmup} "
              f"size={args.size} target={args.target_ms:g}ms (ms/iteration)")
        print(f"{'benchmark':<18}{'median':>10}{'min':>10}{'max':>10}"
              f"{'iters':>8}{'ceiling':>10}")
        for row in results:
            ceiling = ("-" if row["ceiling_ms"] is None
                       else f"{row['ceiling_ms']:.3f}")
            print(f"{row['name']:<18}{row['median_ms']:>10.3f}"
                  f"{row['min_ms']:>10.3f}{row['max_ms']:>10.3f}"
                  f"{row['iters']:>8}{ceiling:>10}")
        for row in results:
            print(f"  {row['name']}: {row['detail']}")

    over = [row for row in results if row["exceeded"]]
    for row in over:
        print(f"CEILING EXCEEDED: {row['name']} median "
              f"{row['median_ms']:.3f} ms > {row['ceiling_ms']:.3f} ms",
              file=sys.stderr)
    return 1 if over else 0


if __name__ == "__main__":
    sys.exit(main())
