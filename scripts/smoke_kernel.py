"""Smoke test: kernel basics end-to-end (run manually during development)."""
import sys
sys.path.insert(0, "/home/z/my-project/pylean/src")

from pylean.kernel import (
    Environment, Sort, Var, Const, App, Lam, Pi, BinderInfo, DefDecl,
    level_zero, level_param, level_one, app_n,
    Reducer, TypeChecker, declare_inductive, declare_empty, KernelError,
)

env = Environment()
tc = TypeChecker(env)
prop = Sort(level_zero())
print("Prop :", tc.infer(prop))

# --- Nat ---------------------------------------------------------------
Nat = Const("Nat")
zero = Const("Nat.zero")
succ = Const("Nat.succ")
_nat = declare_inductive(
    env, "Nat", (), [], [],
    [
        ("Nat.zero", Nat),
        ("Nat.succ", Pi("n", Nat, Nat)),
    ],
    level_one(),
)
nat_decl = env.find("Nat")
print("Nat declared. ctors:", nat_decl.ctors, "large_elim:", nat_decl.large_elim)
print("Nat.rec type:", env.find("Nat.rec").type.to_string())

tc = TypeChecker(env)
tc.check(zero, Nat)
tc.check(App(succ, zero), Nat)
print("zero : Nat OK;  succ zero : Nat OK")

fn = Lam("n", Nat, App(succ, Var(0)))
tc.check(fn, Pi("n", Nat, Nat))
print("fun n => succ n : Nat -> Nat OK")

red = Reducer(env)
lhs = App(Lam("n", Nat, App(succ, Var(0))), zero)
print("beta:", red.whnf(lhs).to_string(), "== succ zero:",
      red.whnf(lhs) == App(succ, zero))
assert tc.is_def_eq(lhs, App(succ, zero))
print("def_eq OK")

# --- iota ---------------------------------------------------------------
motive = Lam("n", Nat, Nat)
m_zero = zero
m_succ = Lam("n", Nat, Lam("ih", Nat, App(succ, Var(0))))
target = App(succ, zero)
rec = app_n(Const("Nat.rec", (level_one(),)), [motive, m_zero, m_succ, target])
tc.check(rec, Nat)
result = red.whnf(rec)
print("iota result:", result.to_string())
assert tc.is_def_eq(result, App(succ, zero)), "iota failed"
print("iota OK")

rec0 = app_n(Const("Nat.rec", (level_one(),)), [motive, m_zero, m_succ, zero])
assert tc.is_def_eq(red.whnf(rec0), zero)
two = App(succ, App(succ, zero))
rec2 = app_n(Const("Nat.rec", (level_one(),)), [motive, m_zero, m_succ, two])
assert tc.is_def_eq(red.whnf(rec2), App(succ, App(succ, zero)))
print("rec on 2 OK")

# --- add via recursor -----------------------------------------------------
add = Lam("a", Nat, Lam("b", Nat, app_n(Const("Nat.rec", (level_one(),)), [
    Lam("_n", Nat, Nat),
    Var(0),
    Lam("n", Nat, Lam("ih", Nat, App(succ, Var(0)))),
    Var(1),
])))
add_ty = Pi("a", Nat, Pi("b", Nat, Nat))
tc.check(add, add_ty)
env.add(DefDecl("Nat.add", (), add_ty, add))
add_c = Const("Nat.add")
three = App(succ, two)
r = red.whnf(App(App(add_c, two), three))
expected = App(succ, App(succ, App(succ, App(succ, App(succ, zero)))))
assert tc.is_def_eq(red.nf(r), expected)
print("add iota OK: 2 + 3 = 5")

# --- Eq (Prop with large elimination via singleton rule) --------------------
u = level_param("u")
_eq = declare_inductive(
    env, "Eq", ("u",),
    [("A", Sort(u)), ("a", Var(0))],
    [("b", Var(1))],
    [("Eq.refl", Pi("A", Sort(u),
                    Pi("a", Var(0),
                       app_n(Const("Eq", (u,)), [Var(1), Var(0), Var(0)]))))],
    level_zero(),
)
eq_decl = env.find("Eq")
print("Eq declared. ctors:", eq_decl.ctors, "is_prop:", eq_decl.is_prop,
      "large_elim:", eq_decl.large_elim)
assert eq_decl.is_prop and eq_decl.large_elim
eq_rec = env.find("Eq.rec")
print("Eq.rec type:", eq_rec.type.to_string())

# eq_refl applied: Eq.refl Nat zero : Eq Nat zero zero
eq_refl_ty = tc.infer(Const("Eq.refl", (level_one(),)))
refl_term = App(App(Const("Eq.refl", (level_one(),)), Nat), zero)
prop_ty = tc.infer(refl_term)
print("Eq Nat zero zero:", prop_ty.to_string())
tc.check(refl_term, prop_ty)

# transport through Eq.rec (large elimination): motive : (b : Nat) -> Eq Nat zero b -> Sort 1
motive = Lam("b", Nat, Lam("h", app_n(Const("Eq", (level_one(),)), [Nat, zero, Var(0)]), Nat))
m_refl = zero  # motive zero refl = Nat  (target value zero)
b_arg = App(succ, zero)         # b := succ zero; but Eq Nat zero (succ zero) is not inhabited...
# transport the *value* only via the type: rec needs h : Eq Nat zero b. Use b := zero.
rec_eq = app_n(Const("Eq.rec", (level_one(), level_one())),
               [Nat, zero, motive, m_refl, zero, refl_term])
tc.check(rec_eq, Nat)
assert tc.is_def_eq(red.whnf(rec_eq), zero)
print("Eq.rec iota OK")

# --- Bool ------------------------------------------------------------------
_bool = declare_inductive(
    env, "Bool", (), [], [],
    [("Bool.true", Const("Bool")), ("Bool.false", Const("Bool"))],
    level_one(),
)
tt = Const("Bool.true")
bnot = Lam("b", Const("Bool"), app_n(Const("Bool.rec"), [
    Lam("_", Const("Bool"), Const("Bool")),
    Const("Bool.false"),
    Const("Bool.true"),
    Var(0),
]))
env.add(DefDecl("Bool.not", (), Pi("b", Const("Bool"), Const("Bool")), bnot))
assert tc.is_def_eq(red.whnf(App(Const("Bool.not"), tt)), Const("Bool.false"))
print("Bool.not iota OK")

# --- List -------------------------------------------------------------------
u = level_param("u")
_list = declare_inductive(
    env, "List", ("u",),
    [("A", Sort(u))],
    [],
    [("List.nil", Pi("A", Sort(u), app_n(Const("List", (u,)), [Var(0)]))),
     ("List.cons", Pi("A", Sort(u),
                      Pi("head", Var(0),
                         Pi("tail", app_n(Const("List", (u,)), [Var(1)]),
                            app_n(Const("List", (u,)), [Var(2)])))))],
    Sort(u).level.normalize(),
)
list_decl = env.find("List")
print("List declared:", list_decl.ctors, list_decl.large_elim)
nil = App(Const("List.nil", (level_one(),)), Nat)
one = App(succ, zero)
cons = App(App(App(Const("List.cons", (level_one(),)), Nat), one), nil)
tc.check(cons, app_n(Const("List", (level_one(),)), [Nat]))
lst_rec = app_n(Const("List.rec", (level_one(), level_one())), [
    Nat,                                   # param A
    Lam("l", app_n(Const("List", (level_one(),)), [Nat]), Nat),   # motive
    zero,                                  # nil case
    Lam("h", Nat, Lam("t", app_n(Const("List", (level_one(),)), [Nat]),
                      Lam("ih", Nat, App(succ, Var(0))))),  # cons case: succ ih
    cons,                                  # target
])
tc.check(lst_rec, Nat)
assert tc.is_def_eq(red.whnf(lst_rec), one)
print("List.rec iota OK (length of [1] = 1)")

# --- positivity must reject a negative occurrence ----------------------------
try:
    declare_inductive(env, "Bad", (), [], [],
                      [("Bad.mk", Pi("f", Pi("x", Const("Bad"), Const("Bad")),
                                     Const("Bad")))],
                      level_one())
    print("ERROR: negative occurrence accepted!")
except KernelError as e:
    print("negative occurrence rejected OK:", str(e)[:80])

# --- Empty -------------------------------------------------------------------
_fls = declare_empty(Environment(), "False")
env2 = _fls and Environment()  # declare_empty returns the decl; rebuild env for lookup
fls = _fls
print("False declared:", fls.ctors, fls.large_elim)

print("ALL KERNEL SMOKE TESTS PASSED")
