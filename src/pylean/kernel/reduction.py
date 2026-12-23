"""Reduction: weak-head and full normalisation.

Supported reduction rules (all of them are part of the trusted kernel):

* beta   -- ``(fun x => b) a`` reduces to ``b[a/x]``.
* delta  -- a reducible constant with a definition unfolds to its value.
* zeta   -- ``let x : T := v in b`` reduces to ``b[v/x]``.
* iota   -- a recursor applied to a constructor application reduces to the
  corresponding minor premise applied to the fields (with recursive calls
  inserted for recursive fields).

Every step consumes one unit of *fuel*; exhaustion raises
:class:`ReductionError`, which is a :class:`KernelError` naming the term and
the budget (the kernel fails closed on resource exhaustion, and a term that
grows under reduction is a bounded, typed failure rather than a hang).
"""

from __future__ import annotations

from typing import List, Optional, Tuple

from pylean.kernel.errors import KernelError
from pylean.kernel.environment import (
    Environment,
    DefDecl,
    ConstructorDecl,
    RecursorDecl,
)
from pylean.kernel.expressions import (
    Expr,
    App,
    Lam,
    Pi,
    Let,
    Sort,
    Var,
    Const,
    Meta,
    app_n,
    unfold_app,
)
from pylean.kernel.substitution import instantiate, instantiate_many
from pylean.kernel.universes import substitute_levels

DEFAULT_FUEL = 200_000


def _mentions(e: Expr, name: str) -> bool:
    """Whether ``e`` contains the constant ``name``."""
    for node, _ in e._walk_with_depth():
        if isinstance(node, Const) and node.name == name:
            return True
    return False


def _nested_entry(domain: Expr):
    """The table entry for a nested container field type, or None."""
    from pylean.kernel.inductives import _NESTED_CONTAINERS
    head, args = unfold_app(domain)
    if isinstance(head, Const):
        entry = _NESTED_CONTAINERS.get(head.name)
        if entry is not None and len(args) == entry.num_params:
            return entry
    return None


class ReductionError(KernelError):
    """Raised when reduction runs out of fuel or encounters an inconsistent
    environment.

    It is a :class:`KernelError` (kind ``reduction``), so callers that catch
    kernel errors -- and the CLI that renders them -- see an exhausted budget
    as a typed kernel rejection, while ``except ReductionError`` keeps
    working for the reduction-specific sites.
    """

    def __init__(self, message: str, expr: Optional[Expr] = None) -> None:
        super().__init__(message, kind="reduction", expr=expr)


class Reducer:
    """Performs reduction inside a fixed environment."""

    def __init__(self, env: Environment, fuel: int = DEFAULT_FUEL) -> None:
        self.env = env
        self.fuel = fuel
        self.steps = 0

    # -- fuel -----------------------------------------------------------------
    def _tick(self, expr: Optional[Expr] = None) -> None:
        self.steps += 1
        if self.steps > self.fuel:
            shown = expr.to_string() if expr is not None else "<term>"
            raise ReductionError(
                "reduction fuel exhausted after %d steps (budget %d) while "
                "reducing %s" % (self.steps, self.fuel, shown), expr)

    # -- weak head normal form -------------------------------------------------
    def whnf(self, e: Expr) -> Expr:
        """Reduce ``e`` until its head is no longer reducible."""
        while True:
            nxt = self._step(e)
            if nxt is None:
                return e
            e = nxt

    def _step(self, e: Expr) -> Optional[Expr]:
        """One reduction step at the head; ``None`` when stuck."""
        if isinstance(e, Let):
            self._tick(e)
            return instantiate(e.body, e.value)          # zeta

        if isinstance(e, App):
            head, args = unfold_app(e)
            if isinstance(head, Let):
                self._tick(e)
                return app_n(instantiate(head.body, head.value), args)
            head_w = self.whnf(head)
            if head_w is not head:
                return app_n(head_w, args)
            if isinstance(head_w, Lam) and args:
                self._tick(e)
                return app_n(instantiate(head_w.body, args[0]), args[1:])  # beta
            if isinstance(head_w, Const):
                return self._step_const_app(head_w, args)
            return None

        if isinstance(e, Const):
            return self._unfold_const(e)                 # delta

        return None

    # -- delta / iota at a constant spine ----------------------------------------
    def _step_const_app(self, head: Const, args: List[Expr]) -> Optional[Expr]:
        decl = self.env.find(head.name)

        if isinstance(decl, DefDecl) and decl.reducible:
            self._tick(app_n(head, args))
            mapping = {name: lv for name, lv in zip(decl.levels, head.levels)}
            from pylean.kernel.expressions import substitute_levels_in_expr
            value = substitute_levels_in_expr(decl.value, mapping)
            return app_n(value, args)

        if isinstance(decl, RecursorDecl):
            expected = decl.num_min_args + 1
            if len(args) < expected:
                return None
            target = args[expected - 1]
            target_whnf = self.whnf(target)
            if target_whnf is not target:
                rebuilt = args[:expected - 1] + [target_whnf] + args[expected:]
                return app_n(head, rebuilt)
            reduced = self._iota(decl, head, args[:expected], target_whnf)
            if reduced is None:
                return None
            return app_n(reduced, args[expected:])

        return None

    # -- delta -----------------------------------------------------------------
    def _unfold_const(self, c: Const) -> Optional[Expr]:
        decl = self.env.find(c.name)
        if isinstance(decl, DefDecl) and decl.reducible:
            self._tick(c)
            mapping = {name: lv for name, lv in zip(decl.levels, c.levels)}
            from pylean.kernel.expressions import substitute_levels_in_expr
            value = substitute_levels_in_expr(decl.value, mapping)
            return value
        return None

    # -- iota ------------------------------------------------------------------
    def _iota(self, rec: RecursorDecl, head: Const, args: List[Expr],
              target: Expr) -> Optional[Expr]:
        ctor_head, ctor_args = unfold_app(target)
        if not isinstance(ctor_head, Const):
            return None
        ctor_decl = self.env.find(ctor_head.name)
        if not isinstance(ctor_decl, ConstructorDecl):
            return None
        if ctor_decl.induct != rec.induct:
            raise ReductionError(
                "recursor %s applied to constructor %s of %s"
                % (rec.name, ctor_head.name, ctor_decl.induct), target)

        num_params = rec.num_params
        num_motives = rec.num_motives
        num_ctors = rec.num_ctors
        params = args[:num_params]
        motives = args[num_params: num_params + num_motives]
        methods = args[num_params + num_motives:
                       num_params + num_motives + num_ctors]

        if len(ctor_args) < num_params:
            raise ReductionError(
                "constructor %s under-applied in iota reduction" % ctor_head.name,
                target)

        fields = ctor_args[num_params:]

        # the method of this constructor, applied to all fields first and
        # then to the recursive calls of the recursive fields (Lean layout).
        # `mutual_index` is the method's position in the block's method list;
        # for an ordinary recursor it is unset and `index` is that position.
        method_index = ctor_decl.mutual_index
        if method_index < 0:
            method_index = ctor_decl.index
        method = methods[method_index]
        rec_levels = head.levels

        result = method
        for field in fields:
            result = App(result, field)
        if ctor_decl.mutual_index >= 0:
            # In a mutual block every member-typed field got exactly one
            # induction hypothesis, in field order (the block's method
            # layout), including fields of the constructor's own member.
            for pos, member in ctor_decl.mutual_fields:
                result = App(result, self._recursive_call(
                    Const(member + ".rec", rec_levels), ctor_decl, pos,
                    ctor_args, params, motives, methods))
        else:
            for pos in ctor_decl.recursive_fields:
                domain = self._field_type(ctor_decl, pos, ctor_args)
                d_head, d_args = unfold_app(domain)
                if (_nested_entry(domain) is not None
                        and _mentions(d_args[0], ctor_decl.induct)):
                    result = App(result, self._nested_fold_value(
                        rec, head, ctor_decl, pos, ctor_args, params,
                        motives, methods, domain))
                else:
                    result = App(result, self._recursive_call(
                        Const(rec.name, rec_levels), ctor_decl, pos,
                        ctor_args, params, motives, methods))
        self._tick(target)
        return result

    def _nested_fold_value(self, rec: RecursorDecl, head: Const,
                           ctor: ConstructorDecl, pos: int,
                           ctor_args: List[Expr], params: List[Expr],
                           motives: List[Expr], methods: List[Expr],
                           domain: Expr) -> Expr:
        """The induction hypothesis for a nested container field: a fold that
        carries the motive for every element, built with the container's own
        recursor.

        The shape is ``fun C f z => K.rec (fun _ => C) z (steps...) children``
        so ``f`` sees each element together with its recursive result.  The
        container-specific part is one method per entry of the table.
        """
        from pylean.kernel.substitution import lift as _lift
        from pylean.kernel.universes import level_zero, level_one

        ind = self.env.get(ctor.induct)
        num_params = ind.num_params
        children = ctor_args[num_params + pos]
        _lh, largs = unfold_app(domain)
        elem = largs[0]
        param_level = level_zero() if ind.is_prop else level_one()
        motive_level = (head.levels[-1]
                        if len(head.levels) > len(ind.levels)
                        else level_zero())
        entry = _nested_entry(domain)
        container = self.env.get(entry.name)
        container_rec = self.env.get(entry.name + ".rec")
        # the container's own universe parameters are instantiated at the
        # element's level; its last recursor level is the motive's
        container_levels = (param_level,) * len(container.levels)
        rec_levels = tuple(
            motive_level if i == len(container_rec.levels) - 1
            else param_level
            for i in range(len(container_rec.levels)))
        ctx = {
            "rec": rec, "head": head, "elem": elem, "children": children,
            "motive": motives[0], "param_level": param_level,
            "motive_level": motive_level, "params": params,
            "motives": motives, "methods": methods,
            "elem_idx": unfold_app(elem)[1][num_params:],
            "container_levels": container_levels, "rec_levels": rec_levels,
        }
        fold = getattr(self, entry.fold)

        def f_type(k: int) -> Expr:
            # k outer local binders (C is the outermost)
            return Pi("__h", _lift(elem, k),
                      Pi("__ph", app_n(_lift(ctx["motive"], k + 1), [Var(0)]),
                         Pi("__acc", Var(k + 1), Var(k + 2))))

        def build(k: int) -> Expr:
            if k == 3:
                return fold(ctx, 3)
            if k == 0:
                return Lam("__C", Sort(motive_level), build(1))
            if k == 1:
                return Lam("__f", f_type(1), build(2))
            return Lam("__z", Var(1), build(3))

        return build(0)

    def _nested_r_call(self, ctx: dict, h: Expr, k: int) -> Expr:
        """The recursive result on element ``h``, with ``k`` local binders."""
        from pylean.kernel.substitution import lift as _lift
        return app_n(
            Const(ctx["rec"].name, ctx["head"].levels),
            [_lift(x, k) for x in
             list(ctx["params"]) + list(ctx["motives"]) + list(ctx["methods"])]
            + [_lift(x, k) for x in ctx["elem_idx"]]
            + [h])

    def _fold_list(self, ctx: dict, k: int) -> Expr:
        from pylean.kernel.substitution import lift as _lift
        elem = ctx["elem"]
        param_level = ctx["param_level"]
        list_ty = app_n(Const("List", ctx["container_levels"]), [elem])
        motive_list = Lam("__l", _lift(list_ty, k), Var(k))
        h_dom = _lift(elem, k)
        t_dom = _lift(list_ty, k + 1)
        ih_dom = Var(k + 1)
        r_h = self._nested_r_call(ctx, Var(2), k + 3)
        cons_body = App(App(App(Var(k + 1), Var(2)), r_h), Var(0))
        case_cons = Lam("__h", h_dom,
                        Lam("__t", t_dom,
                            Lam("__ih", ih_dom, cons_body)))
        return app_n(
            Const("List.rec", ctx["rec_levels"]),
            [_lift(elem, k), motive_list, Var(0), case_cons,
             _lift(ctx["children"], k)])

    def _fold_option(self, ctx: dict, k: int) -> Expr:
        from pylean.kernel.substitution import lift as _lift
        elem = ctx["elem"]
        param_level = ctx["param_level"]
        opt_ty = app_n(Const("Option", ctx["container_levels"]), [elem])
        motive_opt = Lam("__o", _lift(opt_ty, k), Var(k))
        r_a = self._nested_r_call(ctx, Var(0), k + 1)
        # one element, then the base value: f a (rec a) z
        case_some = Lam("__a", _lift(elem, k),
                        App(App(App(Var(k - 1), Var(0)), r_a), Var(1)))
        return app_n(
            Const("Option.rec", ctx["rec_levels"]),
            [_lift(elem, k), motive_opt, Var(0), case_some,
             _lift(ctx["children"], k)])

    def _recursive_call(self, rec_const: Const, ctor: ConstructorDecl,
                        pos: int, ctor_args: List[Expr],
                        params: List[Expr], motives: List[Expr],
                        methods: List[Expr]) -> Expr:
        """The induction hypothesis for the field at ``pos``: the member's
        recursor applied to the field's own index arguments (not the
        constructor's result indices), and to the field itself.

        A field whose type is a function returning the member gets a
        function-valued IH, so the call is wrapped in the field's Pi
        telescope.
        """
        from pylean.kernel.substitution import lift as _lift

        num_params = self.env.get(ctor.induct).num_params
        if len(ctor_args) <= num_params + pos:
            raise ReductionError(
                "cannot compute index arguments for under-applied constructor "
                + ctor.name, None)
        field = ctor_args[num_params + pos]
        domain = self._field_type(ctor, pos, ctor_args)
        tele: List[Tuple[str, Expr]] = []
        t = domain
        while isinstance(t, Pi):
            tele.append((t.name, t.domain))
            t = t.codomain
        _head, fargs = unfold_app(t)
        idx_args = list(fargs[num_params:])
        nt = len(tele)
        if nt == 0:
            return app_n(rec_const, list(params) + list(motives)
                         + list(methods) + idx_args + [field])
        outer = [_lift(a, nt) for a in
                 list(params) + list(motives) + list(methods)]
        field_applied = app_n(_lift(field, nt),
                              [Var(nt - 1 - q) for q in range(nt)])
        call = app_n(rec_const, outer + idx_args + [field_applied])
        for nm, dom in reversed(tele):
            call = Lam(nm, dom, call)
        return call

    def _field_type(self, ctor: ConstructorDecl, pos: int,
                    ctor_args: List[Expr]) -> Expr:
        """The type of the constructor's ``pos``-th field, instantiated at
        the actual parameters and preceding fields."""
        num_params = self.env.get(ctor.induct).num_params
        ty = ctor.type
        for _ in range(num_params + pos):
            if not isinstance(ty, Pi):
                raise ReductionError(
                    "constructor %s is under-applied at field %d"
                    % (ctor.name, pos), None)
            ty = ty.codomain
        if not isinstance(ty, Pi):
            raise ReductionError(
                "constructor %s has no field %d" % (ctor.name, pos), None)
        # the field domain lives under the outer binders; instantiate_many
        # counts Var(0) from the innermost, so the actual arguments go in
        # reverse telescope order
        return instantiate_many(ty.domain,
                                list(reversed(ctor_args[:num_params + pos])))

    # -- full normalisation -------------------------------------------------------
    def nf(self, e: Expr) -> Expr:
        """Full normalisation (whnf at every position)."""
        e = self.whnf(e)
        if isinstance(e, App):
            return App(self.nf(e.fn), self.nf(e.arg))
        if isinstance(e, Lam):
            return Lam(e.name, self.nf(e.domain), self.nf(e.body), e.info)
        if isinstance(e, Pi):
            return Pi(e.name, self.nf(e.domain), self.nf(e.codomain), e.info)
        if isinstance(e, Let):
            # whnf should have zeta-reduced this; keep for safety
            return self.nf(instantiate(e.body, e.value))
        return e

    # -- helpers used by tactics ----------------------------------------------------
    def is_constructor_app(self, e: Expr) -> Optional[Tuple[Const, List[Expr]]]:
        """If ``whnf(e)`` is a constructor application, return it."""
        w = self.whnf(e)
        head, args = unfold_app(w)
        if isinstance(head, Const):
            decl = self.env.find(head.name)
            if isinstance(decl, ConstructorDecl):
                return (head, args)
        return None

    def is_lambda(self, e: Expr) -> bool:
        return isinstance(self.whnf(e), Lam)
