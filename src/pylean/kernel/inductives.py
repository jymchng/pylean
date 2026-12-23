"""Inductive type declarations.

Implements declaration validation, strictly-positivity checking, the
Coq/Lean *singleton* rule for large elimination of propositional
inductives, and recursor (elimination principle) generation.

The inductive's sort is declared explicitly (as in Lean/Coq).  For a
``Prop``-sorted inductive every constructor field must itself be a proof
(live in ``Prop``) -- this is what makes the impredicative ``Prop`` sound.

Termination is guaranteed by construction: recursive functions are
expressed through recursors (see :mod:`pylean.kernel.recursion`), and the
iota rule only reduces a recursor applied to a constructor application,
which strictly decreases the size of the major argument.
"""

from __future__ import annotations

from typing import List, Optional, Tuple

from pylean.kernel.environment import (
    Environment,
    InductiveDecl,
    ConstructorDecl,
    RecursorDecl,
)
from pylean.kernel.expressions import (
    Expr,
    Sort,
    Var,
    Const,
    App,
    Lam,
    Pi,
    BinderInfo,
    app_n,
    unfold_app,
)
from pylean.kernel.universes import (
    Level,
    level_zero,
    level_param,
    level_is_def_eq,
    level_max,
)
from pylean.kernel.typecheck import TypeChecker, KernelError
from pylean.kernel.context import LocalContext


class PositiveOccurrenceError(KernelError):
    """A constructor argument contains a negative or nested recursive
    occurrence."""


class _Telescope:
    """Tracks binder names while building a telescope; provides de Bruijn
    references (innermost first)."""

    def __init__(self) -> None:
        self._stack: List[str] = []          # innermost first

    def push(self, name: str) -> None:
        self._stack.insert(0, name)

    def pop(self) -> None:
        self._stack.pop(0)

    def ref(self, name: str) -> Var:
        if name not in self._stack:
            raise KeyError("binder '" + name + "' is not in scope")
        return Var(self._stack.index(name))


def build_pi(binders: List[Tuple[str, Expr, BinderInfo]], body: Expr) -> Expr:
    """Build a ``Pi`` telescope: ``binders[i]``'s type lives in the scope of
    ``binders[:i]``; ``body`` lives in the scope of all binders."""
    result = body
    for name, ty, info in reversed(binders):
        result = Pi(name, ty, result, info)
    return result


def _ctx_of(binders: List[Tuple[str, Expr]]) -> LocalContext:
    """Build a LocalContext from a telescope (outermost bound last)."""
    ctx = LocalContext()
    for name, ty in binders:
        ctx = ctx.push(name, ty)
    return ctx


# ---------------------------------------------------------------------------
# entry point
# ---------------------------------------------------------------------------

def declare_inductive(env: Environment,
                      name: str,
                      levels: Tuple[str, ...],
                      params: List[Tuple[str, Expr]],
                      indices: List[Tuple[str, Expr]],
                      ctors: List[Tuple[str, Expr]],
                      sort: Level,
                      ) -> InductiveDecl:
    """Declare an inductive type, validate it, and install the type, its
    constructors and its recursor into the environment.

    ``params`` / ``indices`` are ``(name, type)`` pairs where each type may
    refer to previous binders.  ``ctors`` are ``(name, type)`` pairs; the
    constructor type must be a telescope whose first ``len(params)``
    binders repeat the inductive parameters and whose result is the
    inductive applied to the parameters and the indices.  ``sort`` is the
    universe the type itself lives in (``level_zero`` for ``Prop``).
    """
    checker = TypeChecker(env)
    levels = tuple(levels)
    num_params = len(params)
    num_indices = len(indices)
    self_levels = tuple(level_param(lv) for lv in levels)
    self_const = Const(name, self_levels)
    sort = sort.normalize()

    if env.has(name):
        raise KernelError("duplicate inductive declaration: " + name,
                          kind="duplicate")

    # -- 1. the parameter/index telescopes must be well formed ----------------
    acc: List[Tuple[str, Expr]] = []
    for pname, pty in params:
        checker.ensure_type(pty, _ctx_of(acc))
        acc = acc + [(pname, pty)]
    for iname, ity in indices:
        checker.ensure_type(ity, _ctx_of(acc))
        acc = acc + [(iname, ity)]

    is_prop = sort.is_zero()

    # -- 2. the inductive type: Pi params, Pi indices, Sort l ------------------
    ind_binders: List[Tuple[str, Expr, BinderInfo]] = []
    for pname, pty in params:
        ind_binders.append((pname, pty, BinderInfo.IMPLICIT))
    for iname, ity in indices:
        ind_binders.append((iname, ity, BinderInfo.IMPLICIT))
    ind_type = build_pi(ind_binders, Sort(sort))

    ind_decl = InductiveDecl(name, levels, ind_type, num_params, num_indices,
                             tuple(cname for cname, _ in ctors),
                             is_prop, False)
    env.add(ind_decl)       # provisional; large_elim patched after validation

    added = [ind_decl]
    try:
        return _finish_inductive(env, checker, name, levels, self_levels,
                                 params, indices, ctors, sort, is_prop,
                                 num_params, num_indices, ind_binders,
                                 ind_type, ind_decl, added)
    except BaseException:
        # fail closed: remove every partially installed declaration
        for d in reversed(added):
            if env.has(d.name):
                env.remove(d.name)
        raise


def _finish_inductive(env, checker, name, levels, self_levels,
                      params, indices, ctors, sort, is_prop,
                      num_params, num_indices, ind_binders,
                      ind_type, ind_decl, added):
    self_const = Const(name, self_levels)

    # -- 3. validate constructors ------------------------------------------------
    ctor_fields: List[List[Tuple[str, Expr]]] = []
    ctor_field_sorts: List[List[Level]] = []
    ctor_recursive: List[Tuple[int, ...]] = []
    ctor_index_args: List[List[Expr]] = []

    for index, (ctor_name, ctor_ty) in enumerate(ctors):
        if env.has(ctor_name):
            raise KernelError("duplicate declaration: " + ctor_name,
                              kind="duplicate")
        info = _validate_constructor(
            checker, name, self_const, levels, params, num_params,
            num_indices, ctor_name, ctor_ty, is_prop)
        ctor_fields.append(info["fields"])
        ctor_field_sorts.append(info["field_sorts"])
        ctor_recursive.append(info["recursive_fields"])
        ctor_index_args.append(info["index_args"])

    # -- 4. elimination rule (Coq/Lean singleton rule) ----------------------------
    if not is_prop:
        large_elim = True
    elif len(ctors) == 0:
        # empty propositions eliminate into anything (ex falso)
        large_elim = True
    elif len(ctors) == 1:
        # singleton rule: the only constructor must have only proof fields
        large_elim = all(s.is_zero() for s in ctor_field_sorts[0])
    else:
        large_elim = False

    ind_decl.large_elim = large_elim

    # -- 5. install constructors ---------------------------------------------------
    for index, (ctor_name, ctor_ty) in enumerate(ctors):
        ctor_decl = ConstructorDecl(ctor_name, levels, ctor_ty, name, index,
                                    ctor_recursive[index])
        env.add(ctor_decl)
        added.append(ctor_decl)

    # -- 6. build and install the recursor --------------------------------------------
    container_names = []
    for fs in ctor_fields:
        for _fn, fty in fs:
            if _nested_element(fty, name) is not None:
                container_names.append(unfold_app(fty)[0].name)
    for container in dict.fromkeys(container_names):
        _require_standard_container(env, container)
    rec_name = name + ".rec"
    rec_type, rec_levels = _build_recursor_type(
        name, levels, params, indices, num_params, num_indices,
        ctors, ctor_fields, ctor_recursive, ctor_index_args,
        is_prop, large_elim)
    num_min_args = num_params + 1 + len(ctors) + num_indices
    rec_decl = RecursorDecl(rec_name, rec_levels, rec_type, name,
                            num_params, num_indices, 1, num_min_args,
                            len(ctors))
    env.add(rec_decl)
    # recorded for rollback like the constructors: a failure after this point
    # (the recursor's own type check, or a later member of a mutual block)
    # must leave no recursor behind either.
    added.append(rec_decl)

    # -- 7. the recursor type must itself be well typed ---------------------------
    checker.ensure_type(rec_type)

    return ind_decl


class MutualInductive:
    """One member of a mutual block (see :func:`declare_mutual_inductives`)."""

    __slots__ = ("name", "ctors", "sort", "levels", "params", "indices")

    def __init__(self, name: str, ctors: List[Tuple[str, Expr]], sort: Level,
                 levels: Tuple[str, ...] = (),
                 params: List[Tuple[str, Expr]] = (),
                 indices: List[Tuple[str, Expr]] = ()) -> None:
        self.name = name
        self.ctors = list(ctors)
        self.sort = sort
        self.levels = tuple(levels)
        self.params = list(params)
        self.indices = list(indices)


def declare_mutual_inductives(env: Environment,
                              members: List[MutualInductive],
                              ) -> List[InductiveDecl]:
    """Declare a block of inductives whose members may refer to each other.

    A block is declared atomically: every member's header is installed
    first, so a telescope or a constructor of one member can name any other,
    then every telescope and every constructor is validated, then the
    constructors and per-member recursors are installed.  Any failure
    removes every declaration the block installed, so the environment is
    left exactly as it was - a half-declared mutual block is never
    observable.

    The rules of the block:

    * every member shares one parameter telescope (same length, and each
      parameter type definitionally equal to the first member's).  This is
      what makes the cross-member strict-positivity check exact: it reads a
      member's parameters as the leading binders of another member's
      constructor;
    * strict positivity is checked for every member of the block in every
      field of every constructor, so ``Odd -> Even`` is a positive field
      while ``(Even -> Odd) -> Even`` is rejected;
    * every member gets the block-wide elimination principle: one motive per
      member (each abstracting that member's indices), one case per
      constructor of the whole block, and an induction hypothesis for a field
      of any member typed by that member's motive at the field's indices.
      Every member must share one universe-level tuple, so a cross-member
      recursive call can be spelled with the applied recursor's levels;
      otherwise the block is refused rather than declared without the mutual
      principle.
    """
    if not members:
        return []
    checker = TypeChecker(env)

    # -- 0. names are fresh, and distinct inside the block ---------------------
    seen: List[str] = []
    for m in members:
        if env.has(m.name) or m.name in seen:
            raise KernelError("duplicate inductive declaration: " + m.name,
                              kind="duplicate")
        seen.append(m.name)
        for cname, _ in m.ctors:
            if env.has(cname):
                raise KernelError("duplicate declaration: " + cname,
                                  kind="duplicate")

    if not _mutual_elim_supported(members):
        # The block exists to give the mutual elimination principle, and a
        # cross-member recursive call is spelled with the applied recursor's
        # levels, so every member must share one level tuple.  Refusing is the
        # honest answer: a block declared with per-member recursors would
        # silently lack the cross-member induction hypothesis.
        raise KernelError(
            "a mutual block that the mutual elimination principle does not "
            "cover yet: every member must share the same universe levels; "
            "declare the members separately if their own recursors are enough",
            kind="declaration")

    added = []
    headers: List[InductiveDecl] = []
    try:
        # -- 1. install every header, so members can name each other ----------
        for m in members:
            ind_binders = [(p, t, BinderInfo.IMPLICIT)
                           for p, t in m.params] + \
                          [(i, t, BinderInfo.IMPLICIT)
                           for i, t in m.indices]
            ind_type = build_pi(ind_binders, Sort(m.sort))
            header = InductiveDecl(m.name, tuple(m.levels), ind_type,
                                   len(m.params), len(m.indices),
                                   tuple(c for c, _ in m.ctors),
                                   m.sort.is_zero(), False)
            env.add(header)
            added.append(header)
            headers.append(header)

        # -- 2. the telescopes, against the whole block -----------------------
        for m in members:
            acc: List[Tuple[str, Expr]] = []
            for pname, pty in m.params:
                checker.ensure_type(pty, _ctx_of(acc))
                acc = acc + [(pname, pty)]
            for iname, ity in m.indices:
                checker.ensure_type(ity, _ctx_of(acc))
                acc = acc + [(iname, ity)]

        # -- 2b. one shared parameter telescope -------------------------------
        first_params = members[0].params
        for m in members[1:]:
            if len(m.params) != len(first_params):
                raise KernelError(
                    "mutual inductive %s has %d parameter(s) but %s has %d: a "
                    "mutual block shares one parameter telescope"
                    % (m.name, len(m.params), members[0].name,
                       len(first_params)), kind="declaration")
            for k in range(len(first_params)):
                if not checker.is_def_eq(m.params[k][1],
                                         first_params[k][1]):
                    raise KernelError(
                        "mutual inductive %s parameter %d does not match %s's"
                        % (m.name, k, members[0].name),
                        kind="type", expr=m.params[k][1],
                        expected=first_params[k][1])

        # -- 3. constructors, constructors and recursors per member ----------
        for mi, m in enumerate(members):
            _finish_inductive(env, checker, m.name, tuple(m.levels),
                              tuple(level_param(lv) for lv in m.levels),
                              m.params, m.indices, m.ctors, m.sort,
                              m.sort.is_zero(), len(m.params),
                              len(m.indices), [], headers[mi].type,
                              headers[mi], added)

        # -- 4. strict positivity across the block ----------------------------
        # _finish_inductive checked each member against itself; a field may
        # name another member, and a negative occurrence of *any* member is
        # just as unsound as a negative occurrence of the owner.
        for m in members:
            for cname, ctor_ty in m.ctors:
                ty = ctor_ty
                for _ in range(len(m.params)):
                    if not isinstance(ty, Pi):
                        break
                    ty = ty.codomain
                field_pos = 0
                while isinstance(ty, Pi):
                    fty = ty.domain
                    for other in members:
                        if _occurs_const(fty, other.name) and not _pos_check(
                                fty, other.name, len(other.params),
                                field_pos, 0):
                            raise PositiveOccurrenceError(
                                "constructor %s: recursive occurrence of %s "
                                "in field %d is not strictly positive"
                                % (cname, other.name, field_pos),
                                kind="positivity", expr=fty)
                        if _nested_element(fty, other.name) is not None:
                            # the block's eliminator gives an IH only for a
                            # direct member occurrence; a nested one would be
                            # silently left without one
                            raise PositiveOccurrenceError(
                                "constructor %s: nested recursive occurrence "
                                "of %s is not strictly positive in a mutual "
                                "block; only direct occurrences are supported"
                                % (cname, other.name),
                                kind="positivity", expr=fty)
                    # A cross-member field has to be the other member applied
                    # to this block's own parameters - the mutual recursor's
                    # induction hypothesis reads it as `motive_j field`, and
                    # the recursive call passes the block's parameters.
                    fhead, fargs = unfold_app(fty)
                    if isinstance(fhead, Const) and fhead.name in [
                            o.name for o in members]:
                        if len(fargs) < len(m.params):
                            raise KernelError(
                                "constructor %s: field of %s must be applied "
                                "to the block's %d parameter(s)"
                                % (cname, fhead.name, len(m.params)),
                                kind="declaration", expr=fty)
                        for r in range(len(m.params)):
                            if fargs[r] != Var(field_pos + (len(m.params) - 1 - r)):
                                raise KernelError(
                                    "constructor %s: field of %s is not "
                                    "applied to the block's parameters"
                                    % (cname, fhead.name),
                                    kind="declaration", expr=fty)
                    field_pos += 1
                    ty = ty.codomain
        # -- 5. the mutual elimination principle --------------------------------
        if _mutual_elim_supported(members):
            _install_mutual_recursors(env, members, added)
    except BaseException:
        # fail closed: a block is all or nothing
        for decl in reversed(added):
            if env.has(decl.name):
                env.remove(decl.name)
        raise
    return headers


def declare_empty(env: Environment, name: str = "Empty",
                  sort: Optional[Level] = None) -> InductiveDecl:
    """Declare an empty (zero-constructor) type: ``False`` in Prop or an
    empty data type otherwise."""
    return declare_inductive(env, name, (), [], [], [],
                             sort if sort is not None else level_zero())


# ---------------------------------------------------------------------------
# constructor validation
# ---------------------------------------------------------------------------

def _validate_constructor(checker: TypeChecker,
                          ind_name: str,
                          self_const: Const,
                          levels: Tuple[str, ...],
                          params: List[Tuple[str, Expr]],
                          num_params: int,
                          num_indices: int,
                          ctor_name: str,
                          ctor_ty: Expr,
                          is_prop: bool,
                          ) -> dict:
    """Validate one constructor type; returns field/level information."""
    # (a) the constructor type must be a well-formed type
    inferred = checker.infer(ctor_ty)
    inferred_w = checker.whnf(inferred)
    if not isinstance(inferred_w, Sort):
        raise KernelError(
            "constructor %s must be a type; its type is %s"
            % (ctor_name, inferred_w.to_string()),
            kind="not-a-type", expr=ctor_ty)

    # (b) walk the telescope: first num_params binders must repeat the
    #     parameters, the rest are the fields
    fields: List[Tuple[str, Expr]] = []
    field_sorts: List[Level] = []
    ty = ctor_ty
    seen_binders: List[Tuple[str, Expr]] = []
    for i in range(num_params):
        if not isinstance(ty, Pi):
            raise KernelError(
                "constructor %s must start with the %d parameter binders of %s"
                % (ctor_name, num_params, ind_name),
                kind="declaration", expr=ctor_ty)
        if not checker.is_def_eq(ty.domain, params[i][1]):
            raise KernelError(
                "constructor %s parameter %d does not match the inductive "
                "parameter" % (ctor_name, i),
                kind="type", expr=ctor_ty,
                expected=params[i][1], actual=ty.domain)
        seen_binders.append((ty.name, ty.domain))
        ty = ty.codomain
    while isinstance(ty, Pi):
        sort_of_field = checker.ensure_type(ty.domain, _ctx_of(seen_binders))
        field_sorts.append(sort_of_field)
        fields.append((ty.name, ty.domain))
        seen_binders.append((ty.name, ty.domain))
        ty = ty.codomain

    # NOTE: a Prop-sorted inductive MAY have non-proof fields (e.g. the
    # witness of ``Exists``); soundness is preserved by the elimination
    # restriction -- such types only eliminate into Prop unless they pass
    # the singleton rule checked below.

    # (c) the result must be the inductive applied to params (+ indices)
    head, args = unfold_app(ty)
    if not isinstance(head, Const) or head.name != ind_name:
        raise KernelError(
            "constructor %s must return %s" % (ctor_name, ind_name),
            kind="declaration", expr=ty)
    if len(head.levels) != len(levels) or any(
            not level_is_def_eq(a, b)
            for a, b in zip(head.levels, tuple(level_param(lv) for lv in levels))):
        raise KernelError(
            "constructor %s returns %s with wrong universe levels"
            % (ctor_name, ind_name), kind="universe", expr=ty)
    if len(args) != num_params + num_indices:
        raise KernelError(
            "constructor %s result must be %s applied to its parameters and "
            "indices" % (ctor_name, ind_name), kind="declaration", expr=ty)

    # parameters of the result must be the telescope parameters themselves
    for j in range(num_params):
        expected_ref = Var(num_params + len(fields) - 1 - j)
        if args[j] != expected_ref:
            raise KernelError(
                "constructor %s must apply %s to its own parameters"
                % (ctor_name, ind_name),
                kind="declaration", expr=ty)

    # (d) strict positivity of the recursive occurrences in the fields
    recursive_fields: List[int] = []
    for pos, (fname, fty) in enumerate(fields):
        if _occurs_const(fty, ind_name):
            if not _pos_check(fty, ind_name, num_params, pos, 0):
                container = _nested_container(fty, ind_name)
                if container and container not in _NESTED_CONTAINERS:
                    hint = ""
                    decl = checker.env.find(container)
                    if isinstance(decl, InductiveDecl) and decl.num_indices:
                        hint = (" (an indexed container's index is not "
                                "remapped through the fold)")
                    raise PositiveOccurrenceError(
                        "constructor %s: nested recursive occurrence of %s "
                        "inside %s is not supported; only %s nest%s"
                        % (ctor_name, ind_name, container,
                           " and ".join(_NESTED_CONTAINERS), hint),
                        kind="positivity", expr=fty)
                raise PositiveOccurrenceError(
                    "constructor %s: recursive occurrence of %s in field "
                    "'%s' is not strictly positive"
                    % (ctor_name, ind_name, fname),
                    kind="positivity", expr=fty)
            if _nested_element(fty, ind_name) is not None \
                    and num_indices > 0:
                raise PositiveOccurrenceError(
                    "constructor %s: nested recursive occurrence of an "
                    "indexed inductive is not supported" % ctor_name,
                    kind="positivity", expr=fty)
            recursive_fields.append(pos)

    return {
        "fields": fields,
        "field_sorts": field_sorts,
        "recursive_fields": tuple(recursive_fields),
        "index_args": args[num_params:],
    }


def _occurs_const(e: Expr, name: str) -> bool:
    for node, _ in e._walk_with_depth():
        if isinstance(node, Const) and node.name == name:
            return True
    return False


class _NestedContainer:
    """One container the kernel can map an induction hypothesis through.

    ``num_params`` is the container's parameter count, ``ctors`` its
    constructor names (the standard shape the fold is built against) and
    ``fold`` the ``Reducer`` method that builds the fold value at iota.
    """

    __slots__ = ("name", "num_params", "ctors", "fold")

    def __init__(self, name: str, num_params: int, ctors: Tuple[str, ...],
                 fold: str) -> None:
        self.name = name
        self.num_params = num_params
        self.ctors = ctors
        self.fold = fold


# The single table: adding a container is one entry here (and its fold method
# in `kernel/reduction.py`).  Only containers with a single parameter and no
# indices are listed; the element must be that parameter.
_NESTED_CONTAINERS = {
    "List": _NestedContainer("List", 1, ("List.nil", "List.cons"),
                             "_fold_list"),
    "Option": _NestedContainer("Option", 1, ("Option.none", "Option.some"),
                               "_fold_option"),
}


def _nested_element(fty: Expr, ind_name: str) -> Optional[Expr]:
    """If ``fty`` is ``K X`` for a supported container ``K`` and ``X`` is a
    *direct* occurrence of ``ind_name``, return X.

    A supported container is one in `_NESTED_CONTAINERS`; any other nesting
    stays refused, and so does a deeper one (``List (List T)``), which the
    fold could not type.
    """
    head, args = unfold_app(fty)
    if not isinstance(head, Const):
        return None
    entry = _NESTED_CONTAINERS.get(head.name)
    if entry is None or len(args) != entry.num_params:
        return None
    elem_head, _elem_args = unfold_app(args[0])
    if isinstance(elem_head, Const) and elem_head.name == ind_name:
        return args[0]
    return None


def _nested_container(fty: Expr, ind_name: str) -> str:
    """The name of a non-supported inductive ``fty`` nests ``ind_name`` in."""
    if isinstance(fty, App):
        head, args = unfold_app(fty)
        if (isinstance(head, Const) and head.name != ind_name
                and any(_occurs_const(a, ind_name) for a in args)):
            return head.name
    for child in fty.children():
        found = _nested_container(child, ind_name)
        if found:
            return found
    return ""


def _require_standard_container(env: Environment, container: str) -> None:
    """The fold is built with the container's own recursor, so the container
    must have the standard shape recorded in the table."""
    entry = _NESTED_CONTAINERS[container]
    decl = env.find(container)
    if (not isinstance(decl, InductiveDecl)
            or decl.num_params != entry.num_params
            or decl.ctors != entry.ctors):
        raise KernelError(
            "a nested %s field needs the standard %s (%d parameter(s), %s)"
            % (container, container, entry.num_params,
               " and ".join(entry.ctors)), kind="declaration")


def _pos_check(ty: Expr, ind_name: str, num_params: int,
               field_pos: int, depth: int) -> bool:
    """Strict positivity check for one field type.

    ``field_pos`` is the number of fields bound before this one, so the
    constructor's parameters are ``Var(field_pos + depth + (m-1-j))`` in the
    current scope.  The rules:

    * inside the domain of a Pi the inductive must not occur at all;
    * the inductive may only occur as the head of the field type, applied
      to exactly the constructor's parameters;
    * nested occurrences (inside other type constructors' arguments) are
      rejected.
    """
    if isinstance(ty, Pi):
        # no occurrence allowed in the domain
        if _occurs_const(ty.domain, ind_name):
            return False
        return _pos_check(ty.codomain, ind_name, num_params, field_pos,
                          depth + 1)
    head, args = unfold_app(ty)
    if isinstance(head, Const) and head.name == ind_name:
        # must be applied to exactly the parameters
        if len(args) < num_params:
            return False
        for j in range(num_params):
            expected = Var(field_pos + depth + (num_params - 1 - j))
            if args[j] != expected:
                return False
        # index arguments must not mention the inductive
        for a in args[num_params:]:
            if _occurs_const(a, ind_name):
                return False
        return True
    # a nested occurrence is allowed only through List, where the recursor
    # generator can map the induction hypothesis through List.rec; the
    # element is checked as a field type in its own right (so a negative
    # occurrence inside the list is still rejected).
    elem = _nested_element(ty, ind_name)
    if elem is not None:
        return _pos_check(elem, ind_name, num_params, field_pos, depth)
    # any other occurrence is nested: reject
    return not _occurs_const(ty, ind_name)


# ---------------------------------------------------------------------------
# recursor construction
# ---------------------------------------------------------------------------

def _build_recursor_type(ind_name: str,
                         levels: Tuple[str, ...],
                         params: List[Tuple[str, Expr]],
                         indices: List[Tuple[str, Expr]],
                         num_params: int,
                         num_indices: int,
                         ctors: List[Tuple[str, Expr]],
                         ctor_fields: List[List[Tuple[str, Expr]]],
                         ctor_recursive: List[Tuple[int, ...]],
                         ctor_index_args: List[List[Expr]],
                         is_prop: bool,
                         large_elim: bool,
                         ) -> Tuple[Expr, Tuple[str, ...]]:
    """Build the type of ``ind.rec``.

    Layout (all binders in order)::

        Pi (params...)      implicit
        Pi (motive)         implicit
        Pi (methods...)     explicit, one per constructor
        Pi (indices...)     implicit
        Pi (target)         explicit
        motive indices target

    The motive maps the parameters, the indices and the target to
    ``Sort u``.  For propositional inductives without large elimination the
    motive is fixed to ``Prop`` and no extra universe parameter is needed.
    """
    telescope = _Telescope()
    self_levels = tuple(level_param(lv) for lv in levels)
    self_const = Const(ind_name, self_levels)

    binders: List[Tuple[str, Expr, BinderInfo]] = []

    # parameters (implicit)
    for pname, pty in params:
        binders.append((pname, pty, BinderInfo.IMPLICIT))
        telescope.push(pname)

    # -- 2. the motive: Pi indices, Pi (t : ind params indices), Sort u ------------
    num_methods = len(ctors)
    if is_prop and not large_elim:
        rec_levels = levels
        motive_sort: Expr = Sort(level_zero())
    else:
        motive_level_name = _fresh_level(levels)
        rec_levels = levels + (motive_level_name,)
        motive_sort = Sort(level_param(motive_level_name))

    # index binders inside the motive (scope: params + previous indices)
    motive_index_binders: List[Tuple[str, Expr, BinderInfo]] = []
    for iname, ity in indices:
        motive_index_binders.append((iname, ity, BinderInfo.IMPLICIT))
    # target type inside the motive: ind params indices, expressed in the
    # motive's own telescope (params, then indices, then the target binder)
    m = num_params
    n = num_indices
    ind_args = [Var(n + m - 1 - j) for j in range(m)] + \
               [Var(n - 1 - j) for j in range(n)]
    target_in_motive = app_n(self_const, ind_args)
    motive_type = build_pi(
        motive_index_binders + [("__t", target_in_motive, BinderInfo.DEFAULT)],
        motive_sort)

    binders.append(("motive", motive_type, BinderInfo.IMPLICIT))
    telescope.push("motive")
    from pylean.kernel.substitution import lift as _lift

    def motive_applied(extra_refs: List[Expr]) -> Expr:
        # the motive does not take the inductive's parameters as arguments:
        # they are already bound by the recursor and appear free in the
        # motive's type (Lean convention)
        return app_n(telescope.ref("motive"), list(extra_refs))

    # methods
    for k, (ctor_name, _ctor_ty) in enumerate(ctors):
        method_type = _build_method_type(
            telescope, ctor_name, self_levels, params, num_params,
            ctor_fields[k], ctor_recursive[k], ctor_index_args[k],
            1 + k, motive_applied, ind_name, motive_sort)
        mname = "case_" + ctor_name.split(".")[-1]
        binders.append((mname, method_type, BinderInfo.DEFAULT))
        telescope.push(mname)

    # indices (implicit) and target (explicit)
    for i, (iname, ity) in enumerate(indices):
        # index binder types are written in the inductive's telescope scope
        # (params + previous indices); in the recursor telescope the motive
        # and the methods sit between the parameters and the indices, so
        # parameter references shift by (1 + num_methods) while references
        # to previous indices are unchanged
        binders.append((iname, _lift(ity, 1 + num_methods, i), BinderInfo.IMPLICIT))
        telescope.push(iname)
    ind_args = [telescope.ref(pname) for pname, _ in params] + \
               [telescope.ref(iname) for iname, _ in indices]
    binders.append(("self", app_n(self_const, ind_args), BinderInfo.DEFAULT))
    telescope.push("self")

    body = motive_applied([telescope.ref(iname) for iname, _ in indices]
                          + [telescope.ref("self")])
    rec_type = build_pi(binders, body)
    return rec_type, rec_levels


# ---------------------------------------------------------------------------
# the mutual elimination principle
# ---------------------------------------------------------------------------

def _mutual_elim_supported(members: List[MutualInductive]) -> bool:
    """Whether the mutual elimination principle is generated for this block.

    Parameters (one shared telescope, abstracted once) and per-member indices
    are supported.  Every member's recursor has to share one level tuple for a
    cross call to be spelled with the applied recursor's levels, so a block
    with differing levels keeps its per-member recursors.
    """
    first = members[0]
    for m in members:
        if m.levels != first.levels:
            return False
    return True


def _member_field(fty: Expr, member_names: List[str]) -> str:
    """The member whose type a field is applied as, or ""."""
    head, _args = unfold_app(fty)
    if isinstance(head, Const):
        for n in member_names:
            if head.name == n:
                return n
    return ""


def _member_index(names: List[str], n: str) -> int:
    for i, cand in enumerate(names):
        if cand == n:
            return i
    return -1


def _build_mutual_recursor_type(
        members: List[MutualInductive], owner: int,
        levels: Tuple[str, ...],
) -> Tuple[Expr, Tuple[str, ...]]:
    """Build the type of ``members[owner].rec`` with the mutual elimination
    principle.

    Layout: the shared parameters, one motive per member, one method per
    constructor of the whole block, then the owner's indices and target::

        Pi (params...)
        Pi (motive_0 : (idx_0...) -> M0 params idx_0 -> Sort u) ...
        Pi (case_c : fields, ihs, motive_owner (c params fields)) ...
        Pi (idx_owner...)
        Pi (self : Mowner params idx_owner)
        motive_owner idx_owner self

    Each motive abstracts its member's own index telescope, so a member may
    have indices of its own (they need not be the same telescope as another
    member's).  A method's induction hypotheses are the fields whose type is a
    member, typed by that member's motive at the field's index arguments; that
    is the whole difference from the per-member recursor.

    The de Bruijn bookkeeping is explicit: a method's own binders are not part
    of the scope the next method is written in, so an outer binder's index is
    ``outer position + number of the method's binders already written``, and
    the parameters are the outermost binders of everything below.

    Every place a binder count enters is by its plain count: a motive is one
    binder however many indices it abstracts, so ``num_members`` motives and
    ``k`` earlier methods sit between the parameters and a method's fields.
    """
    from pylean.kernel.substitution import lift as _lift

    self_levels = tuple(level_param(lv) for lv in levels)
    member_names = [m.name for m in members]
    num_members = len(members)
    params = members[0].params
    num_params = len(params)
    member_indices = [list(m.indices) for m in members]
    num_indices = [len(ix) for ix in member_indices]
    motive_level = _fresh_level(levels)
    rec_levels = levels + (motive_level,)
    motive_sort = Sort(level_param(motive_level))

    binders: List[Tuple[str, Expr, BinderInfo]] = []

    # shared parameters
    for pname, pty in params:
        binders.append((pname, pty, BinderInfo.IMPLICIT))

    # motives: motive_j : (idx_j...) -> Mj params idx_j -> Sort u.  The
    # telescope before motive_j is the parameters and the j motives already
    # bound, so parameter references shift by j while the indices of this
    # member's own telescope stay in place (cutoff i for the i-th one).
    for j, m in enumerate(members):
        nj = num_indices[j]
        motive_binders: List[Tuple[str, Expr, BinderInfo]] = []
        for i, (iname, ity) in enumerate(member_indices[j]):
            motive_binders.append((iname, _lift(ity, j, i),
                                   BinderInfo.IMPLICIT))
        # target inside the motive: Mj params idx_j, with the indices and
        # motives of this motive's own telescope in scope
        target_args = [Var(nj + j + (num_params - 1 - r))
                       for r in range(num_params)] + \
                      [Var(nj - 1 - i) for i in range(nj)]
        motive_binders.append(
            ("__t", app_n(Const(m.name, self_levels), target_args),
             BinderInfo.DEFAULT))
        binders.append(("motive_" + m.name,
                        build_pi(motive_binders, motive_sort),
                        BinderInfo.IMPLICIT))

    # methods, one per constructor of every member, in block order
    k = 0
    for mi, m in enumerate(members):
        for ctor_name, ctor_ty in m.ctors:
            fields: List[Tuple[str, Expr]] = []
            ty = ctor_ty
            for _ in range(num_params):
                if not isinstance(ty, Pi):
                    break
                ty = ty.codomain
            while isinstance(ty, Pi):
                fields.append((ty.name, ty.domain))
                ty = ty.codomain
            n = len(fields)
            method_binders: List[Tuple[str, Expr, BinderInfo]] = []
            for pos, (fname, fty) in enumerate(fields):
                # the field type is written in the constructor's telescope
                # (parameters, then fields); the method scope adds the motives
                # and the previous methods before it, so references to the
                # parameters shift by that and the fields before this one stay.
                method_binders.append(
                    (fname, _lift(fty, num_members + k, pos),
                     BinderInfo.DEFAULT))
            ih_binders: List[Tuple[str, Expr, BinderInfo]] = []
            for pos, (fname, fty) in enumerate(fields):
                mem = _member_field(fty, member_names)
                if not mem:
                    continue
                j = _member_index(member_names, mem)
                h = len(ih_binders)
                # Map the field type into the scope where this IH is written:
                # h earlier IHs, n fields, the k earlier methods, the
                # num_members motives and the parameters are bound.  The
                # parameters shift past the motives and methods; the earlier
                # fields shift past the fields that follow them and the IHs.
                fty_m = _lift(_lift(fty, num_members + k, pos), n - pos + h, 0)
                tele: List[Tuple[str, Expr]] = []
                t = fty_m
                while isinstance(t, Pi):
                    tele.append((t.name, t.domain))
                    t = t.codomain
                nt = len(tele)
                _head, fargs = unfold_app(t)
                idx_args = list(fargs[num_params:])   # innermost scope
                field_ref = Var((n - 1 - pos) + h + nt)
                tele_refs = [Var(nt - 1 - q) for q in range(nt)]
                f_applied = (app_n(field_ref, tele_refs) if nt
                             else Var((n - 1 - pos) + h))
                motive_ref = Var(h + n + k + (num_members - 1 - j) + nt)
                ih_inner = app_n(motive_ref, idx_args + [f_applied])
                ih_ty = ih_inner
                for nm, dom in reversed(tele):
                    ih_ty = Pi(nm, dom, ih_ty)
                ih_binders.append(("ih_" + fname, ih_ty, BinderInfo.DEFAULT))
            num_ihs = len(ih_binders)

            # remap the constructor's result index arguments into the method
            # scope: first over the motive/previous-method binders (cutoff =
            # number of fields), then over the IH binders
            _res_head, res_args = unfold_app(ty)
            remapped_idx = [_lift(_lift(a, num_members + k, n), num_ihs)
                            for a in res_args[num_params:]]

            ctor_args = []
            for r in range(num_params):
                ctor_args.append(
                    Var(num_members + k + (num_params - 1 - r)
                        + n + num_ihs))
            for pos in range(n):
                ctor_args.append(Var((n - 1 - pos) + num_ihs))
            ctor_val = app_n(Const(ctor_name, self_levels), ctor_args)
            result = app_n(
                Var(k + (num_members - 1 - mi) + n + num_ihs),
                remapped_idx + [ctor_val])
            mname = "case_" + m.name + "_" + ctor_name.split(".")[-1]
            binders.append((mname, build_pi(method_binders + ih_binders,
                                            result), BinderInfo.DEFAULT))
            k += 1

    # target: the owner's indices, then self
    total_methods = k
    n_owner = num_indices[owner]
    for i, (iname, ity) in enumerate(member_indices[owner]):
        # written in the inductive's telescope (params + previous indices);
        # the motives and methods sit between the parameters and the indices
        binders.append((iname, _lift(ity, num_members + total_methods, i),
                        BinderInfo.IMPLICIT))
    self_args = [Var(n_owner + total_methods + num_members
                     + (num_params - 1 - r)) for r in range(num_params)] + \
                [Var(n_owner - 1 - i) for i in range(n_owner)]
    binders.append(("self", app_n(Const(members[owner].name, self_levels),
                                  self_args), BinderInfo.DEFAULT))
    body = app_n(
        Var(1 + n_owner + total_methods + (num_members - 1 - owner)),
        [Var(n_owner - i) for i in range(n_owner)] + [Var(0)])
    return build_pi(binders, body), rec_levels


def _install_mutual_recursors(env: Environment,
                              members: List[MutualInductive], added) -> None:
    """Replace each member's ordinary recursor with the mutual principle."""
    member_names = [m.name for m in members]
    num_params = len(members[0].params)
    method_pos = {}
    k = 0
    for m in members:
        for ctor_name, _ in m.ctors:
            method_pos[ctor_name] = k
            k += 1
    total_methods = k
    levels = tuple(members[0].levels)

    # the constructors to the block's method list, and record the fields whose
    # type is another member
    for m in members:
        for ctor_name, ctor_ty in m.ctors:
            decl = env.get(ctor_name)
            decl.mutual_index = method_pos[ctor_name]
            fields: List[Tuple[int, str]] = []
            ty = ctor_ty
            num_params = len(m.params)
            for _ in range(num_params):
                if not isinstance(ty, Pi):
                    break
                ty = ty.codomain
            pos = 0
            while isinstance(ty, Pi):
                mem = _member_field(ty.domain, member_names)
                if mem:
                    fields.append((pos, mem))
                pos += 1
                ty = ty.codomain
            decl.mutual_fields = tuple(fields)

    for owner, m in enumerate(members):
        rec_name = m.name + ".rec"
        if env.has(rec_name):
            env.remove(rec_name)
        rec_type, rec_levels = _build_mutual_recursor_type(members, owner,
                                                           levels)
        num_owner_indices = len(m.indices)
        decl = RecursorDecl(rec_name, rec_levels, rec_type, m.name,
                            num_params, num_owner_indices, len(members),
                            num_params + len(members) + total_methods
                            + num_owner_indices,
                            total_methods)
        env.add(decl)
        added.append(decl)
        # checked like any recursor, before it can be used
        TypeChecker(env).ensure_type(rec_type)


def _fresh_level(levels: Tuple[str, ...]) -> str:
    base = "u"
    candidate = base
    k = 1
    while candidate in levels:
        candidate = base + "_" + str(k)
        k += 1
    return candidate


def _nested_fold_type(telescope: _Telescope, elem: Expr,
                      motive_sort: Expr) -> Expr:
    """The induction hypothesis for a ``List elem`` field: a fold that gives,
    for every element, the motive at that element.

    ``(C : Sort u) -> ((h : elem) -> motive h -> C -> C) -> C -> C``

    ``telescope`` already holds the method's fields and earlier IHs; the
    helper pushes and pops its own binders so every reference is by name.
    """
    from pylean.kernel.substitution import lift as _lift

    telescope.push("__C")
    c_binder = ("__C", motive_sort, BinderInfo.IMPLICIT)

    # f : (h : elem) -> motive h -> __C -> __C, built under __C
    telescope.push("__h")
    h_dom = _lift(elem, 1)
    ph_dom = app_n(telescope.ref("motive"), [telescope.ref("__h")])
    telescope.push("__ph")
    acc_dom = telescope.ref("__C")
    telescope.push("__acc")
    f_body = telescope.ref("__C")
    for _ in range(3):
        telescope.pop()
    f_dom = build_pi([("__h", h_dom, BinderInfo.DEFAULT),
                      ("__ph", ph_dom, BinderInfo.DEFAULT),
                      ("__acc", acc_dom, BinderInfo.DEFAULT)], f_body)

    f_binder = ("__f", f_dom, BinderInfo.DEFAULT)
    telescope.push("__f")
    z_binder = ("__z", telescope.ref("__C"), BinderInfo.DEFAULT)
    telescope.push("__z")
    body = telescope.ref("__C")
    for _ in range(3):
        telescope.pop()
    return build_pi([c_binder, f_binder, z_binder], body)


def _build_method_type(telescope: _Telescope,
                       ctor_name: str,
                       ctor_levels: Tuple[Level, ...],
                       params: List[Tuple[str, Expr]],
                       num_params: int,
                       fields: List[Tuple[str, Expr]],
                       recursive_fields: Tuple[int, ...],
                       index_args: List[Expr],
                       binder_offset: int,
                       motive_applied,
                       ind_name: str,
                       motive_sort: Expr) -> Expr:
    """Minor premise for one constructor, following the Lean layout
    (all fields first, then the induction hypotheses)::

        Pi (f1 : T1) ... (fr : Tr) (ih1 : motive f1) ... 
            motive idx-args (C params f1 ... fr)

    Field types come from the constructor telescope; the method's scope has
    ``binder_offset`` extra binders (the motive plus the previous methods)
    before the fields, so each field type is lifted accordingly above the
    fields that precede it.  The index arguments of the constructor result
    are remapped the same way, plus the number of IH binders.
    """
    from pylean.kernel.substitution import lift as _lift

    num_fields = len(fields)
    num_ihs = len(recursive_fields)
    method_binders: List[Tuple[str, Expr, BinderInfo]] = []
    pushed = 0
    field_refs: List[Expr] = []
    for pos, (fname, fty) in enumerate(fields):
        # lift over the motive and previous method binders; references to
        # previous fields (indices < pos) keep their position
        method_binders.append((fname, _lift(fty, binder_offset, pos),
                               BinderInfo.DEFAULT))
        telescope.push(fname)
        pushed += 1
        field_refs.append(telescope.ref(fname))

    ih_binders: List[Tuple[str, Expr, BinderInfo]] = []
    for k, pos in enumerate(recursive_fields):
        ih_name = "ih_" + fields[pos][0]
        # The induction hypothesis for a recursive field generalises the
        # direct case: for a field of type ``Pi args, ind params idx`` it
        # is ``Pi args, motive idx (field args)``; for a direct recursive
        # field ``ind params idx`` it is ``motive idx field``.
        fty = fields[pos][1]
        # map the field type into the scope where this IH binder lives
        # (after all fields and the previously built IH binders):
        # - references to previous fields shift past the motive and the
        #   previous methods (and the IH binders built so far),
        # - references to the inductive's parameters additionally shift
        #   past the previous methods.
        k_m = binder_offset - 1                 # previous methods
        d1 = k + num_fields - pos
        fty_m = _lift(_lift(fty, d1, 0), k_m, pos + d1)

        # A nested occurrence in a List container: the IH is the fold that
        # gives the motive for every element (built with List.rec at iota).
        elem = _nested_element(fty, ind_name)
        if elem is not None:
            # map into the IH scope: parameters past the motives/methods,
            # earlier fields past the later fields and the earlier IHs
            nested_m = _lift(_lift(fty, binder_offset, pos),
                             num_fields - pos + k, 0)
            _list_head, list_args = unfold_app(nested_m)
            elem_m = list_args[0]
            ih_binders.append(
                (ih_name, _nested_fold_type(telescope, elem_m, motive_sort),
                 BinderInfo.DEFAULT))
            telescope.push(ih_name)
            pushed += 1
            continue

        # walk the field's Pi telescope
        tele: List[Tuple[str, Expr]] = []
        t = fty_m
        while isinstance(t, Pi):
            tele.append((t.name, t.domain))
            t = t.codomain
        n = len(tele)
        _head, fargs = unfold_app(t)
        idx_args = list(fargs[num_params:])     # in the innermost scope
        motive_ref = telescope.ref("motive")    # Var in the IH scope
        field_ref = telescope.ref(fields[pos][0])
        tele_refs = [Var(n - 1 - j) for j in range(n)]
        f_applied = (app_n(Var(field_ref.index + n), tele_refs)
                     if n else field_ref)
        ih_inner = app_n(Var(motive_ref.index + n),
                         idx_args + [f_applied])
        ih_ty = ih_inner
        for nm, dom in reversed(tele):
            ih_ty = Pi(nm, dom, ih_ty)
        ih_binders.append((ih_name, ih_ty, BinderInfo.DEFAULT))
        telescope.push(ih_name)
        pushed += 1

    # remap the constructor's result index arguments into the method scope:
    # first over the motive/previous-method binders (cutoff = number of
    # fields), then over the IH binders
    remapped_idx = [_lift(_lift(a, binder_offset, num_fields), num_ihs)
                    for a in index_args]

    # field references are recomputed here: the IH binders pushed above sit
    # innermost, so earlier references would be stale
    final_field_refs = [telescope.ref(fname) for fname, _ in fields]
    ctor_term = app_n(Const(ctor_name, ctor_levels),
                      [telescope.ref(pname) for pname, _ in params]
                      + list(final_field_refs))
    result = motive_applied(list(remapped_idx) + [ctor_term])
    for _ in range(pushed):
        telescope.pop()
    return build_pi(method_binders + ih_binders, result)
