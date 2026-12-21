"""A custom inductive type and a function defined by its recursor.

What it demonstrates
--------------------
* ``declare_inductive`` validates a declaration (strict positivity, sort
  discipline) and automatically generates the constructors and the
  recursor.  ``Colour`` has three nullary constructors and lives in Type.
* ``Colour.rec`` is applied by hand: every argument is explicit in a kernel
  term -- the motive, one method per constructor, then the target.  The
  motive ``fun _ => Nat`` eliminates into Type, so the recursor is used at
  motive level 1 (``Sort 1``).
* ``Colour.to_nat`` then computes by the iota rule, so equations about it
  are proved by ``rfl`` alone.

Expected outcome
----------------
``Colour.to_nat`` is declared and both equations are proved by
reflexivity; exits 0.
"""

from pylean.kernel import (App, Const, DefDecl, Lam, Pi, TypeChecker, Var,
                           app_n, declare_inductive, level_one)
from pylean.stdlib import build_stdlib
from pylean.tactics import ProofRunner, rfl

env = build_stdlib()
NAT = Const("Nat")
COLOUR = Const("Colour")


def numeral(n: int):
    result = Const("Nat.zero")
    for _ in range(n):
        result = App(Const("Nat.succ"), result)
    return result


# ---------------------------------------------------------------------------
# 1. Declare the inductive type: three nullary constructors, sort Type.
# ---------------------------------------------------------------------------
declare_inductive(
    env, "Colour", (), [], [],
    [("Colour.red", COLOUR),
     ("Colour.green", COLOUR),
     ("Colour.blue", COLOUR)],
    level_one())
print("constructors:", env.get("Colour").ctors)
print("recursor type:", env.get("Colour.rec").type.to_string()[:100], "...")


# ---------------------------------------------------------------------------
# 2. Define Colour.to_nat by the recursor.
# ---------------------------------------------------------------------------
# Colour.rec.{1} : (motive : Colour -> Sort 1) ->
#                  motive red -> motive green -> motive blue -> Colour ->
#                  motive colour
motive = Lam("_c", COLOUR, NAT)
rec = app_n(Const("Colour.rec", (level_one(),)),
            [motive, numeral(0), numeral(1), numeral(2), Var(0)])
to_nat = Lam("c", COLOUR, rec)
TypeChecker(env).check_declaration(
    DefDecl("Colour.to_nat", (), Pi("c", COLOUR, NAT), to_nat))
env.add(DefDecl("Colour.to_nat", (), Pi("c", COLOUR, NAT), to_nat))
print("declared Colour.to_nat : Colour -> Nat")


# ---------------------------------------------------------------------------
# 3. Equations hold by computation (iota): rfl closes them.
# ---------------------------------------------------------------------------
def eq_nat(a, b):
    return App(App(App(Const("Eq", (level_one(),)), NAT), a), b)


def prove(name: str, statement) -> object:
    term = ProofRunner(env).run(name, statement, rfl)
    print("proved %-12s : %s" % (name, term.to_string()[:70]))
    return term


prove("to_nat_red",
      eq_nat(App(Const("Colour.to_nat"), Const("Colour.red")), numeral(0)))
prove("to_nat_blue",
      eq_nat(App(Const("Colour.to_nat"), Const("Colour.blue")), numeral(2)))
print("all custom inductive examples checked by the kernel")
