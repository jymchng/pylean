"""The user-facing Python API: ``@theorem``, ``@prove``, ``@simp``,
``@inductive`` and friends.

This module maintains a default global environment (built from the
standard library) and a registry of declared theorems.
"""

from __future__ import annotations

import ast as pyast
import ast
import functools
from typing import Callable, Dict, List, Optional

from pylean.kernel import (
    Environment,
    Expr,
    Sort,
    Var,
    Const,
    App,
    Lam,
    Pi,
    LocalContext,
    level_zero,
    level_one,
    level_param,
    declare_inductive,
    TheoremDecl,
    AxiomDecl,
    DefDecl,
    KernelError,
    TypeChecker,
)
from pylean.version import __version__
from pylean.frontend.diagnostics import DiagnosticBag
from pylean.frontend.python_ast import StatementTranslator, TranslationError
from pylean.tactics.engine import ProofRunner, TacticError, CURRENT

_DEFAULT_ENV: Optional[Environment] = None
_REGISTRY: Dict[str, TheoremDecl] = {}

# When not ``None``, ``@prove`` records its proof instead of running it, so a
# caller (``pylean prove``) can check every statement before any proof.  The
# list holds ``(theorem_name, statement, proof_function)`` tuples; the caller
# runs them with :func:`_check_proof`.
_DEFERRED_PROOFS: Optional[List] = None


# ---------------------------------------------------------------------------
# environment management
# ---------------------------------------------------------------------------

def get_environment() -> Environment:
    """The default environment (built once, loaded with the standard
    library)."""
    global _DEFAULT_ENV
    if _DEFAULT_ENV is None:
        from pylean.stdlib import build_stdlib
        _DEFAULT_ENV = build_stdlib()
    return _DEFAULT_ENV


def reset_environment(env: Optional[Environment] = None) -> Environment:
    """Replace the default environment (used by tests and the CLI)."""
    global _DEFAULT_ENV, _REGISTRY
    if env is None:
        from pylean.stdlib import build_stdlib
        env = build_stdlib()
    _DEFAULT_ENV = env
    _REGISTRY = {}
    return env


class EnvironmentSnapshot:
    """A saved copy of the default environment."""

    def __init__(self, env: Environment) -> None:
        self.env = env.copy()

    def restore(self) -> Environment:
        return reset_environment(self.env)


# ---------------------------------------------------------------------------
# scope building: map Python parameter names to de Bruijn variables
# ---------------------------------------------------------------------------

def _theorem_scope(env: Environment, arg_names: List[str]):
    """Build the translation scope for a theorem with the given parameters.

    Python binds parameters left-to-right; the statement body sees them as
    de Bruijn variables with the LAST parameter innermost?  No: we build
    the Pi telescope ``Pi(a1, T1, Pi(a2, T2, body))`` -- inside the body,
    ``a1`` is Var(len-1), ``a2`` is Var(len-2), ..., the last is Var(0).
    """
    scope = {}
    n = len(arg_names)
    for i, name in enumerate(arg_names):
        scope[name] = ("var", n - 1 - i)
    return scope


def _param_type_from_annotation(env: Environment, annotation) -> Expr:
    """Translate a Python type annotation into a kernel type."""
    if annotation is None:
        return Const("Nat")
    if isinstance(annotation, ast.Name):
        table = {
            "Nat": Const("Nat"),
            "Bool": Const("Bool"),
            "Prop": Sort(level_zero()),
            "Type": Sort(level_one()),
        }
        if annotation.id in table:
            return table[annotation.id]
        decl = env.find(annotation.id)
        if decl is not None:
            return Const(decl.name,
                         tuple(level_param(lv) for lv in decl.levels))
        return Const("Nat")
    if isinstance(annotation, ast.Constant):
        return Const("Nat")
    if isinstance(annotation, ast.Subscript):
        # List[Nat], Option[Nat], ...
        base = annotation.value
        if isinstance(base, ast.Name):
            decl = env.find(base.id)
            if decl is not None:
                inner = _param_type_from_annotation(env, annotation.slice)
                return App(Const(decl.name,
                                 tuple(level_param(lv)
                                       for lv in decl.levels)), inner)
    return Const("Nat")


# ---------------------------------------------------------------------------
# @theorem
# ---------------------------------------------------------------------------

def theorem(func: Optional[Callable] = None, *, name: Optional[str] = None):
    """Declare a theorem: the function's parameters are the universally
    quantified variables and its body is the proposition.

    Example::

        @theorem
        def eq_refl_nat(n: Nat):
            return n == n
    """
    def deco(f: Callable) -> Callable:
        env = get_environment()
        thm_name = name or f.__name__
        diag = DiagnosticBag()
        args = f.__code__.co_varnames[:f.__code__.co_argcount]
        # annotations from the source (via AST of the function's code)
        scope = _theorem_scope(env, list(args))
        tree = pyast.parse(_source(f)).body[0]
        fn_node = tree if isinstance(tree, ast.FunctionDef) else tree.body[0]
        annotations = {}
        defaults_ty = {}
        for a in fn_node.args.args:
            annotations[a.arg] = a.annotation
        # build the Pi telescope
        ctx_types = []
        for a in args:
            ty = _param_type_from_annotation(env, annotations.get(a))
            ctx_types.append((a, ty))
        # the statement body: parameter i is Var(n-1-i)
        translator = StatementTranslator(scope, diag,
                                         getattr(f, "__globals__", {}).get(
                                             "__file__", "<stdin>"))
        body_node = fn_node.body[0]
        if isinstance(body_node, ast.Return):
            stmt_node = body_node.value
        else:
            stmt_node = body_node
        statement = translator.translate(stmt_node)
        if diag.has_errors:
            raise KernelError(diag.render(), kind="elaboration")
        # build the full Pi type: Pi(a1, T1, Pi(a2, T2, ... statement))
        full_ty = statement
        for aname, aty in reversed(ctx_types):
            full_ty = Pi(aname, aty, full_ty)
        # the statement was translated with vars relative to the telescope:
        # Var(0) = last param, ..., Var(n-1) = first -- matches the Pi
        # telescope where the last binder is innermost.  Correct by
        # construction.
        tc = TypeChecker(env)
        tc.ensure_type(full_ty)
        # NOTE: the theorem is NOT added to the environment until a proof
        # has been kernel-checked -- an unproven statement can never be
        # used as a fact.
        _REGISTRY[thm_name] = TheoremDecl(thm_name, (), full_ty, None)

        @functools.wraps(f)
        def wrapper(*a, **k):
            raise KernelError(
                "theorem '%s' is declared but not yet proven; use "
                "@prove to attach a proof" % thm_name)
        wrapper.__pylean_theorem__ = thm_name
        wrapper.__pylean_statement__ = full_ty
        return wrapper

    if func is not None:
        return deco(func)
    return deco


def _source(f: Callable) -> str:
    import inspect
    try:
        src = inspect.getsource(f)
    except (OSError, TypeError) as exc:
        # fail closed: never elaborate a different function than the user
        # wrote
        raise KernelError(
            "cannot read the source of the theorem declaration (it must be "
            "defined in a real file)", kind="elaboration") from exc
    # dedent for functions defined inside other scopes
    import textwrap
    return textwrap.dedent(src)


# ---------------------------------------------------------------------------
# @prove
# ---------------------------------------------------------------------------

def _check_proof(env: Environment, thm_name: str, statement: Expr,
                 f: Callable) -> Expr:
    """Run a proof script against ``statement`` and admit it only if the
    kernel accepts the resulting term."""
    runner = ProofRunner(env)
    proof = runner.run(thm_name, statement, f)
    proven = TheoremDecl(thm_name, (), statement, proof)
    env.add(proven)          # admitted only after the kernel checked it
    _REGISTRY[thm_name] = proven
    return proof


def prove(theorem_obj: Callable) -> Callable:
    """Attach an interactive proof to a declared theorem.

    Example::

        @prove(eq_refl_nat)
        def eq_refl_nat_proof():
            rfl()
    """
    env = get_environment()
    thm_name = theorem_obj.__pylean_theorem__
    statement = theorem_obj.__pylean_statement__

    def deco(f: Callable) -> Callable:
        if _DEFERRED_PROOFS is not None:
            _DEFERRED_PROOFS.append((thm_name, statement, f))

            @functools.wraps(f)
            def deferred(*a, **k):
                decl = _REGISTRY.get(thm_name)
                if decl is None or decl.value is None:
                    raise KernelError(
                        "theorem '%s' has a deferred proof that has not been "
                        "checked yet" % thm_name)
                return decl
            deferred.__pylean_proof__ = None
            return deferred
        proof = _check_proof(env, thm_name, statement, f)

        @functools.wraps(f)
        def wrapper(*a, **k):
            return proven
        wrapper.__pylean_proof__ = proof
        return wrapper
    return deco


# ---------------------------------------------------------------------------
# @simp
# ---------------------------------------------------------------------------

def simp(theorem_obj: Callable) -> Callable:
    """Mark a proven theorem as a simp lemma."""
    env = get_environment()
    thm_name = theorem_obj.__pylean_theorem__
    env.add_simp_lemma(thm_name)
    return theorem_obj


# ---------------------------------------------------------------------------
# axioms and definitions
# ---------------------------------------------------------------------------

def axiom(name: str, prop: Expr, comment: str = "") -> AxiomDecl:
    """Register an explicit axiom (always visible in dependency reports)."""
    env = get_environment()
    decl = AxiomDecl(name, (), prop, comment)
    TypeChecker(env).check_declaration(decl)
    env.add(decl)
    return decl


def declare_def(name: str, ty: Expr, value: Expr) -> DefDecl:
    env = get_environment()
    decl = DefDecl(name, (), ty, value)
    TypeChecker(env).check_declaration(decl)
    env.add(decl)
    return decl


# ---------------------------------------------------------------------------
# @inductive
# ---------------------------------------------------------------------------

def constructor(*field_types):
    """Marker used inside ``@inductive`` classes."""
    return ("__constructor__", field_types)


def inductive(cls: Optional[type] = None, *, sort: str = "Type"):
    """Declare an inductive type from a Python class::

        @inductive
        class Nat:
            Zero = constructor()
            Succ = constructor(Nat)

    Recursive field types reference the class object; they are resolved to
    the inductive being declared.
    """
    def deco(c: type) -> type:
        env = get_environment()
        iname = c.__name__
        fields = []
        for attr_name in dir(c):
            if attr_name.startswith("_"):
                continue
            val = getattr(c, attr_name)
            if isinstance(val, tuple) and val and val[0] == "__constructor__":
                fields.append((attr_name, val[1]))
        if not fields:
            raise KernelError("inductive %s has no constructors" % iname,
                              kind="declaration")
        # for the Python-facing API we require all field types to be either
        # the inductive itself or already-declared constants
        ctor_specs = []
        for k, (fname, ftypes) in enumerate(fields):
            telescope = []
            for ft in ftypes:
                if ft is c:
                    telescope.append(Const(iname))
                elif isinstance(ft, str) or hasattr(ft, "__name__"):
                    ref = ft.__name__ if hasattr(ft, "__name__") else ft
                    telescope.append(Const(ref))
                else:
                    raise KernelError(
                        "constructor %s.%s: unsupported field type"
                        % (iname, fname), kind="declaration")
            ctor_type = _telescope_type(telescope, iname, len(ftypes))
            ctor_specs.append(("%s.%s" % (iname, fname), ctor_type))
        sort_level = level_zero() if sort == "Prop" else level_one()
        declare_inductive(env, iname, (), [], ctor_specs, sort_level)
        return c

    if cls is not None:
        return deco(cls)
    return deco


def _telescope_type(field_types: List[Expr], iname: str,
                    num_fields: int) -> Expr:
    """``Pi(f1, T1, Pi(f2, T2, ... INAME))`` -- de Bruijn shifts handled."""
    result = Const(iname)
    for i, ft in enumerate(reversed(field_types)):
        # fields were given in order; the later ones live under earlier
        # binders, so shift their free references
        from pylean.kernel.substitution import lift
        result = Pi("f%d" % (num_fields - 1 - i),
                    lift(ft, i), result)
    return result
