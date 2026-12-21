"""End-to-end CLI: ``pylean verify-program`` and ``pylean report --json``.

What it demonstrates
--------------------
* The command line entry point (``pylean.cli.main.main``) discovers every
  ``@contract`` function in a Python file, verifies it and prints the
  human-readable report; ``report --json`` emits the same run as JSON.
* The example drives the CLI *on itself*: when the file is imported by the
  CLI, ``__name__`` is not ``"__main__"``, so the driver block below does
  not recurse.  Running the file directly therefore exercises the real
  command-line code path end to end.
* Exit status is 0 when every function verifies, 1 otherwise -- the example
  asserts the codes.

Expected outcome
----------------
Two VERIFIED reports (increment, swap_add), then the JSON array; both exit
codes are 0.
"""

from pylean.cli.main import main
from pylean.verification import contract, ensures, requires


@contract
@requires(lambda x: x >= 0)
@ensures(lambda x, result: result == x + 1)
def increment(x: int) -> int:
    y = x + 1
    return y


@contract
@ensures(lambda a, b, result: result == b + a)
def swap_add(a: int, b: int) -> int:
    t = a
    a = b
    b = t
    return a + b


if __name__ == "__main__":
    print("---- pylean verify-program ----")
    code = main(["verify-program", __file__])
    print("exit code:", code)
    assert code == 0

    print("---- pylean report --json ----")
    code = main(["report", __file__, "--json"])
    print("exit code:", code)
    assert code == 0
