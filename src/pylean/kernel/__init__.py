"""Trusted kernel of PyLean.

This package is the trusted computing base.  It must only use the Python
standard library and must never import tactics, solvers, automation or any
network/AI component.  See ``docs/trusted_computing_base.md``.
"""

from pylean.kernel.expressions import (
    Expr, Sort, Var, Const, App, Lam, Pi, Let, Meta,
    BinderInfo, app_n, unfold_app, substitute_levels_in_expr,
)
from pylean.kernel.universes import (
    Level, level_zero, level_one, level_succ, level_max, level_imax,
    level_param, LevelConstraint, level_le, level_is_def_eq,
    substitute_levels, level_of_int,
)
from pylean.kernel.substitution import (
    lift, lower, instantiate, instantiate_many, replace_var, subst_binder,
    occurs, occurs_with_lift,
)
from pylean.kernel.context import LocalContext, LocalDecl
from pylean.kernel.environment import (
    Environment, DeclarationKind, Declaration, DefDecl, TheoremDecl,
    AxiomDecl, InductiveDecl, ConstructorDecl, RecursorDecl,
)
from pylean.kernel.reduction import Reducer, ReductionError, DEFAULT_FUEL
from pylean.kernel.conversion import Converter
from pylean.kernel.errors import KernelError
from pylean.kernel.typecheck import TypeChecker
from pylean.kernel.inductives import (
    declare_inductive, declare_empty, PositiveOccurrenceError,
)
from pylean.kernel.recursion import check_structural_recursion, RecursionError
from pylean.kernel.certificates import (
    ProofCertificate, CertificateReport, make_certificate, check_certificate,
)
from pylean.elaboration.metavariables import MetaContext

__all__ = [
    "Expr", "Sort", "Var", "Const", "App", "Lam", "Pi", "Let", "Meta",
    "BinderInfo", "app_n", "unfold_app", "substitute_levels_in_expr",
    "Level", "level_zero", "level_succ", "level_max", "level_imax",
    "level_param", "LevelConstraint", "level_le", "level_is_def_eq",
    "substitute_levels",
    "lift", "lower", "instantiate", "instantiate_many", "replace_var",
    "subst_binder", "occurs", "occurs_with_lift",
    "LocalContext", "LocalDecl",
    "Environment", "DeclarationKind", "Declaration", "DefDecl",
    "TheoremDecl", "AxiomDecl", "InductiveDecl", "ConstructorDecl",
    "RecursorDecl",
    "Reducer", "ReductionError", "DEFAULT_FUEL", "Converter",
    "TypeChecker", "KernelError",
    "declare_inductive", "declare_empty", "PositiveOccurrenceError",
    "check_structural_recursion", "RecursionError",
    "ProofCertificate", "CertificateReport", "make_certificate",
    "check_certificate", "MetaContext",
]
