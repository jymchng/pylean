"""Elaboration metavariables.

Metavariables are placeholders for terms that the elaborator or a tactic
still has to fill in.  They live in a :class:`MetaContext` which tracks

* the expected type of each metavariable,
* the assignment of each metavariable,
* an occurs check preventing circular assignments.

Metavariables are *never* accepted by the kernel: before a proof term is
handed to :class:`pylean.kernel.typecheck.TypeChecker` every metavariable
must be assigned (fail closed).
"""

from __future__ import annotations

from typing import Callable, Dict, List, Optional

from pylean.kernel.context import LocalContext
from pylean.kernel.expressions import Expr, Meta, App, Lam, Pi, Let, Var, Sort, Const


class MetaContext:
    """Assignment store for elaboration metavariables."""

    def __init__(self) -> None:
        self._types: Dict[int, Expr] = {}
        self._binders: Dict[int, int] = {}
        self._contexts: Dict[int, LocalContext] = {}
        self._assign: Dict[int, Expr] = {}
        self._next_id = 0

    # -- creation ----------------------------------------------------------------
    def new_meta(self, ty: Expr, binders: int = 0,
                 context: Optional[LocalContext] = None) -> Meta:
        """Create a metavariable with expected type ``ty`` living over
        ``binders`` binders of the local context.

        ``context`` is the local context the metavariable was created in,
        when the caller has one: it is what an unsolvable-metavariable error
        renders, so a reader sees the hypotheses that were in scope.
        """
        mid = self._next_id
        self._next_id += 1
        self._types[mid] = ty
        self._binders[mid] = binders
        if context is not None:
            self._contexts[mid] = context
        return Meta(mid)

    def meta_type(self, mid: int) -> Expr:
        try:
            return self._types[mid]
        except KeyError:
            # fail closed with a structured error: a term may only refer
            # to metavariables this context actually created
            from pylean.kernel.typecheck import KernelError
            raise KernelError("unknown metavariable ?m%d" % mid,
                              kind="meta") from None

    def meta_context(self, mid: int) -> LocalContext:
        """The local context a metavariable was created in (empty when the
        caller did not record one)."""
        return self._contexts.get(mid, LocalContext())

    def meta_binders(self, mid: int) -> int:
        try:
            return self._binders[mid]
        except KeyError:
            from pylean.kernel.typecheck import KernelError
            raise KernelError("unknown metavariable ?m%d" % mid,
                              kind="meta") from None

    # -- assignment -----------------------------------------------------------------
    def is_assigned(self, mid: int) -> bool:
        return mid in self._assign

    def assignment(self, mid: int) -> Optional[Expr]:
        return self._assign.get(mid)

    def assign(self, mid: int, value: Expr) -> None:
        """Assign ``value`` to meta ``mid`` after an occurs check."""
        if mid in self._assign:
            raise ValueError("metavariable ?m%d is already assigned" % mid)
        if self._occurs(mid, value):
            raise ValueError(
                "occurs check failed: ?m%d occurs in the assigned value" % mid)
        self._assign[mid] = value

    def _occurs(self, mid: int, e: Expr) -> bool:
        for node, _ in e._walk_with_depth():
            if isinstance(node, Meta):
                if node.id == mid:
                    return True
                if node.id in self._assign and self._occurs(
                        mid, self._assign[node.id]):
                    return True
        return False

    # -- dereferencing ------------------------------------------------------------------
    def deref_shallow(self, e: Expr) -> Expr:
        """Replace assigned metavariables at the top of the term."""
        if isinstance(e, Meta) and e.id in self._assign:
            return self._assign[e.id]
        return e

    def deref(self, e: Expr) -> Expr:
        """Fully dereference assigned metavariables (deep)."""
        changed = True
        while changed:
            changed = False
            e = self._deref_once(e)
            if isinstance(e, Meta) and e.id in self._assign:
                changed = True
        return e

    def _deref_once(self, e: Expr) -> Expr:
        if isinstance(e, Meta):
            if e.id in self._assign:
                # recurse into the assigned value: it may itself contain
                # assigned metavariables
                return self._deref_once(self._assign[e.id])
            return e
        if isinstance(e, App):
            return App(self._deref_once(e.fn), self._deref_once(e.arg))
        if isinstance(e, Lam):
            return Lam(e.name, self._deref_once(e.domain),
                       self._deref_once(e.body), e.info)
        if isinstance(e, Pi):
            return Pi(e.name, self._deref_once(e.domain),
                      self._deref_once(e.codomain), e.info)
        if isinstance(e, Let):
            return Let(e.name, self._deref_once(e.type),
                       self._deref_once(e.value), self._deref_once(e.body))
        return e

    def instantiate_mvars(self, e: Expr) -> Expr:
        """Alias of :meth:`deref` (Lean naming)."""
        return self.deref(e)

    # -- inspection -------------------------------------------------------------------------
    def unassigned_metas(self, e: Expr) -> List[int]:
        """Metavariables occurring in ``e`` (after deref) with no assignment."""
        e = self.deref(e)
        found: List[int] = []
        seen = set()

        def visit(node: Expr) -> None:
            if isinstance(node, Meta):
                if node.id not in self._assign and node.id not in seen:
                    seen.add(node.id)
                    found.append(node.id)
                if node.id in self._assign:
                    visit(self._assign[node.id])
                return
            if isinstance(node, App):
                visit(node.fn)
                visit(node.arg)
            elif isinstance(node, Lam):
                visit(node.domain)
                visit(node.body)
            elif isinstance(node, Pi):
                visit(node.domain)
                visit(node.codomain)
            elif isinstance(node, Let):
                visit(node.type)
                visit(node.value)
                visit(node.body)

        visit(e)
        return found

    def has_unassigned(self, e: Expr) -> bool:
        return bool(self.unassigned_metas(e))

    # -- equality with metas --------------------------------------------------------------
    def def_eq_with_metas(self, e1: Expr, e2: Expr,
                          core_def_eq: Callable[[Expr, Expr, int], bool]) -> bool:
        """Definitional equality used during elaboration.

        An unassigned metavariable is assigned to the other side (with an
        occurs check) -- this is the standard elaboration behaviour and is
        still kernel-checked later.
        """
        e1 = self.deref(e1)
        e2 = self.deref(e2)
        if e1 == e2:
            return True
        if isinstance(e1, Meta) and isinstance(e2, Meta):
            return e1.id == e2.id
        if isinstance(e1, Meta):
            self.assign(e1.id, e2)
            return True
        if isinstance(e2, Meta):
            self.assign(e2.id, e1)
            return True
        return core_def_eq(e1, e2, 0)


def new_meta(metas: MetaContext, ty: Expr, binders: int = 0) -> Meta:
    """Convenience wrapper creating a metavariable inside ``metas``."""
    return metas.new_meta(ty, binders)
