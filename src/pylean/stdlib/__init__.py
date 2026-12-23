"""Build the PyLean standard library into an environment."""

from __future__ import annotations

from pylean.kernel import Environment
from pylean.stdlib.base import declare_base
from pylean.stdlib.nat import declare_nat
from pylean.stdlib.lists import declare_lists
from pylean.stdlib.primes import declare_primes


def build_stdlib(env: Environment | None = None) -> Environment:
    """Create an environment containing the whole standard library."""
    if env is None:
        env = Environment()
    declare_base(env)      # Nat, Eq, Bool, logic, equality lemmas
    declare_nat(env)       # arithmetic and order
    declare_lists(env)     # lists
    declare_primes(env)    # divisibility, primes, Euclid
    return env


__all__ = ["build_stdlib", "declare_base", "declare_nat", "declare_lists", "declare_primes"]
