"""PyLean: a Python-native theorem prover, dependent type system and
program verification framework.

The public API is re-exported here.  The trusted kernel lives in
:mod:`pylean.kernel` and only uses the Python standard library; everything
else (tactics, automation, solvers) is untrusted and must produce proof
terms that the kernel independently validates.
"""

from pylean.version import __version__

# Trusted kernel -----------------------------------------------------------
from pylean.kernel.expressions import (
    Expr,
    Sort,
    Var,
    Const,
    App,
    Lam,
    Pi,
    Let,
    Meta,
    BinderInfo,
    app_n,
    unfold_app,
)
from pylean.kernel.universes import (
    Level,
    level_zero,
    level_succ,
    level_max,
    level_imax,
    level_param,
    LevelConstraint,
)
from pylean.kernel.substitution import (
    lift,
    lower,
    instantiate,
    instantiate_many,
    replace_var,
    subst_binder,
)
from pylean.kernel.context import LocalContext, LocalDecl
from pylean.kernel.environment import (
    Environment,
    DeclarationKind,
    Declaration,
    DefDecl,
    TheoremDecl,
    AxiomDecl,
    InductiveDecl,
    ConstructorDecl,
    RecursorDecl,
)
from pylean.kernel.reduction import Reducer, ReductionError
from pylean.kernel.conversion import Converter
from pylean.kernel.typecheck import TypeChecker, KernelError
from pylean.kernel.inductives import declare_inductive, PositiveOccurrenceError
from pylean.kernel.recursion import check_structural_recursion
from pylean.kernel.certificates import ProofCertificate, check_certificate
from pylean.kernel.recursion import check_structural_recursion

# Untrusted layers ---------------------------------------------------------
from pylean.elaboration.metavariables import MetaContext, new_meta
from pylean.elaboration.unification import Unifier, UnificationError
from pylean.interactive.pretty import pretty
from pylean.tactics import (
    intro, intros, exact, assumption, apply, rfl, constructor, exfalso,
    contradiction, have, show, cases, induction, rewrite, trivial, simp,
    tauto, norm_num, split, left, right, ProofRunner, TacticError,
)
from pylean.automation import (
    simp_goal, tauto_goal, norm_num_goal, ProofSearch, SearchLimits,
    SearchResult,
)
from pylean.verification import (
    contract, requires, ensures, invariant, verify_program,
    VerificationReport,
)
from pylean.solvers import available_backends, try_all, register_backend
from pylean.modules import ModuleManager, ModuleError
from pylean.interactive.repl import run_session, repl, InteractiveSession
from pylean.api import (
    theorem, prove, axiom, declare_def, simp as api_simp, inductive,
    constructor as api_constructor, get_environment, reset_environment,
    EnvironmentSnapshot,
)

__all__ = [
    "__version__",
    # kernel expressions
    "Expr", "Sort", "Var", "Const", "App", "Lam", "Pi", "Let", "Meta",
    "BinderInfo", "app_n", "unfold_app",
    # universes
    "Level", "level_zero", "level_succ", "level_max", "level_imax",
    "level_param", "LevelConstraint",
    # substitution
    "lift", "lower", "instantiate", "instantiate_many", "replace_var",
    "subst_binder",
    # contexts / environment
    "LocalContext", "LocalDecl", "Environment", "DeclarationKind",
    "Declaration", "DefDecl", "TheoremDecl", "AxiomDecl", "InductiveDecl",
    "ConstructorDecl", "RecursorDecl",
    # reduction / conversion / type checking
    "Reducer", "ReductionError", "Converter", "TypeChecker", "KernelError",
    # inductives
    "declare_inductive", "PositiveOccurrenceError",
    "check_structural_recursion",
    "ProofCertificate", "check_certificate", "check_structural_recursion",
    # elaboration
    "MetaContext", "new_meta", "Unifier", "UnificationError",
    # tactics
    "intro", "intros", "exact", "assumption", "apply", "rfl", "constructor",
    "exfalso", "contradiction", "have", "show", "cases", "induction",
    "rewrite", "trivial", "simp", "tauto", "norm_num", "split", "left",
    "right", "ProofRunner", "TacticError",
    # automation
    "simp_goal", "tauto_goal", "norm_num_goal", "ProofSearch",
    "SearchLimits", "SearchResult",
    # verification
    "contract", "requires", "ensures", "invariant", "verify_program",
    "VerificationReport",
    # solvers / modules / interactive
    "available_backends", "try_all", "register_backend",
    "ModuleManager", "ModuleError", "run_session", "repl",
    "InteractiveSession", "pretty",
    # api
    "theorem", "prove", "axiom", "declare_def", "api_simp", "inductive",
    "api_constructor", "get_environment", "reset_environment",
    "EnvironmentSnapshot",
]
