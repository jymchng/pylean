"""The global environment: declarations of definitions, theorems, axioms,
inductive types, constructors and recursors.

The environment is the trusted declaration store.  Every declaration that
carries a ``value`` has been kernel-checked before being admitted.  Axioms
are recorded explicitly and are always visible in dependency reports.
"""

from __future__ import annotations

from enum import Enum
from typing import Dict, List, Optional, Tuple

from pylean.kernel.expressions import Expr, Const
from pylean.kernel.universes import Level


class DeclarationKind(Enum):
    DEF = "def"
    THEOREM = "theorem"
    AXIOM = "axiom"
    INDUCTIVE = "inductive"
    CONSTRUCTOR = "constructor"
    RECURSOR = "recursor"


class Declaration:
    """Base class of all declarations."""

    kind: DeclarationKind

    def __init__(self, name: str, levels: Tuple[str, ...], ty: Expr) -> None:
        self.name = name
        self.levels = tuple(levels)          # bound universe parameter names
        self.type = ty

    def __repr__(self) -> str:
        return "%s(%s)" % (self.kind.value, self.name)


class DefDecl(Declaration):
    """A (possibly recursive) definition with a computational value."""

    kind = DeclarationKind.DEF

    def __init__(self, name: str, levels: Tuple[str, ...], ty: Expr,
                 value: Expr, reducible: bool = True) -> None:
        super().__init__(name, levels, ty)
        self.value = value
        self.reducible = reducible


class TheoremDecl(Declaration):
    """A proven proposition; the value is a kernel-checked proof term."""

    kind = DeclarationKind.THEOREM

    def __init__(self, name: str, levels: Tuple[str, ...], ty: Expr,
                 value: Expr) -> None:
        super().__init__(name, levels, ty)
        self.value = value


class AxiomDecl(Declaration):
    """An explicitly declared assumption.  Never disguisable as a theorem."""

    kind = DeclarationKind.AXIOM

    def __init__(self, name: str, levels: Tuple[str, ...], ty: Expr,
                 comment: str = "") -> None:
        super().__init__(name, levels, ty)
        self.comment = comment


class ConstructorDecl(Declaration):
    """A constructor of an inductive type."""

    kind = DeclarationKind.CONSTRUCTOR

    def __init__(self, name: str, levels: Tuple[str, ...], ty: Expr,
                 induct: str, index: int,
                 recursive_fields: Tuple[int, ...] = ()) -> None:
        super().__init__(name, levels, ty)
        self.induct = induct
        self.index = index          # 0-based position among the constructors
        # positions (0-based, among the non-parameter fields) whose type
        # mentions the inductive type itself; these receive induction
        # hypotheses in the recursor
        self.recursive_fields = tuple(recursive_fields)
        # positions whose type is another member of the same mutual block,
        # with that member's name: the mutual elimination principle gives each
        # one an induction hypothesis typed by that member's motive.  Empty
        # for every ordinary inductive.
        self.mutual_fields: Tuple[Tuple[int, str], ...] = ()
        # position among the block's methods, when this constructor belongs to
        # a mutual block (-1 otherwise): `index` is the position among its own
        # inductive's constructors, which is not the block's.
        self.mutual_index: int = -1

    def field_count(self) -> int:
        """Number of non-parameter fields (from the stored type)."""
        from pylean.kernel.expressions import Pi
        n = 0
        ty = self.type
        while isinstance(ty, Pi):
            ty = ty.codomain
            n += 1
        return n


class RecursorDecl(Declaration):
    """The eliminator generated for an inductive type."""

    kind = DeclarationKind.RECURSOR

    def __init__(self, name: str, levels: Tuple[str, ...], ty: Expr,
                 induct: str, num_params: int, num_indices: int,
                 num_motives: int, num_min_args: int,
                 num_ctors: int) -> None:
        super().__init__(name, levels, ty)
        self.induct = induct
        self.num_params = num_params
        self.num_indices = num_indices
        self.num_motives = num_motives
        # number of arguments before the major target: params + motive +
        # methods + indices
        self.num_min_args = num_min_args
        self.num_ctors = num_ctors


class InductiveDecl(Declaration):
    """An inductive type declaration."""

    kind = DeclarationKind.INDUCTIVE

    def __init__(self, name: str, levels: Tuple[str, ...], ty: Expr,
                 num_params: int, num_indices: int,
                 ctors: Tuple[str, ...], is_prop: bool,
                 large_elim: bool) -> None:
        super().__init__(name, levels, ty)
        self.num_params = num_params
        self.num_indices = num_indices
        self.ctors = tuple(ctors)               # constructor names in order
        self.is_prop = is_prop                  # declared in Prop
        self.large_elim = large_elim            # may eliminate into Type


def _same_declaration(a: Declaration, b: Declaration) -> bool:
    """Whether admitting ``b`` beside ``a`` would change nothing.

    Two declarations are the same when they are the same object, or when they
    have the same class, universe parameters, type and (for definitions and
    theorems) value.  Metadata such as an axiom's comment or a constructor's
    position is derived from the declaration itself, so it is not compared.
    """
    if a is b:
        return True
    if type(a) is not type(b):
        return False
    if a.levels != b.levels:
        return False
    if a.type != b.type:
        return False
    return getattr(a, "value", None) == getattr(b, "value", None)


class Environment:
    """An append-only map from names to declarations."""

    def __init__(self) -> None:
        self._decls: Dict[str, Declaration] = {}
        self._version = 0
        # Indexes over _decls, kept in step with it: the declarations of each
        # kind (of_kind) and the sorted names (decl_names).  Both are derived,
        # so every mutation goes through add/remove and both are invalidated
        # here - a lookup is a dict hit, and the two scans that were not
        # (decl_names sorts, of_kind filters) read an index instead.
        self._by_kind: Dict[DeclarationKind, List[Declaration]] = {}
        self._names: List[str] = []
        self._names_version = -1          # forces the first decl_names() sort
        # attributes (untrusted metadata, but recorded here for lookup)
        self._simp_lemmas: List[str] = []
        self._modules: Dict[str, List[str]] = {}   # module -> decl names

    # -- queries ---------------------------------------------------------------
    @property
    def version(self) -> int:
        return self._version

    def has(self, name: str) -> bool:
        return name in self._decls

    def find(self, name: str) -> Optional[Declaration]:
        return self._decls.get(name)

    def get(self, name: str) -> Declaration:
        d = self._decls.get(name)
        if d is None:
            raise KeyError("unknown constant: " + name)
        return d

    def decl_names(self) -> List[str]:
        """Every declared name, sorted (a copy: callers may keep or edit it).

        The sorted list is cached and rebuilt only when the environment
        changed, so a caller that asks per file (the CLI does, twice per
        check) pays the sort once per mutation instead of once per call.
        """
        if self._names_version != self._version:
            self._names = sorted(self._decls.keys())
            self._names_version = self._version
        return list(self._names)

    def of_kind(self, kind: DeclarationKind) -> List[Declaration]:
        """The declarations of one kind, in declaration order (a copy)."""
        return list(self._by_kind.get(kind, ()))

    def simp_lemmas(self) -> List[str]:
        return list(self._simp_lemmas)

    def is_simp_lemma(self, name: str) -> bool:
        return name in self._simp_lemmas

    def add_simp_lemma(self, name: str) -> None:
        if not self.has(name):
            raise KeyError("cannot mark unknown declaration as simp: " + name)
        if name not in self._simp_lemmas:
            self._simp_lemmas.append(name)

    def modules(self) -> Dict[str, List[str]]:
        return dict(self._modules)

    # -- updates -----------------------------------------------------------------
    def add(self, decl: Declaration) -> Declaration:
        """Admit ``decl``.

        Importing the same declaration twice is idempotent: a declaration
        identical to the one already stored (same class, universe parameters,
        type and value) is a no-op that returns the stored one and does not
        bump the version.  A *different* declaration under an existing name is
        a name clash and raises a :class:`KernelError` naming both.
        """
        existing = self._decls.get(decl.name)
        if existing is not None:
            if _same_declaration(existing, decl):
                return existing
            # environment is imported by typecheck, so the error class is
            # imported where it is raised rather than at module load.
            from pylean.kernel.typecheck import KernelError
            detail = ""
            if (type(existing) is type(decl) and existing.levels == decl.levels
                    and existing.type == decl.type):
                detail = " (same type, different value)"
            raise KernelError(
                "name clash for declaration `%s`: the environment already "
                "holds %r of type %s; the import declares %r of type %s%s"
                % (decl.name, existing, existing.type.to_string(),
                   decl, decl.type.to_string(), detail),
                kind="scope")
        self._decls[decl.name] = decl
        self._by_kind.setdefault(decl.kind, []).append(decl)
        self._version += 1
        return decl

    def remove(self, name: str) -> None:
        """Remove a declaration.  Only used to roll back failed inductive
        declarations (the kernel fails closed and leaves no partial state)."""
        if name in self._decls:
            decl = self._decls[name]
            del self._decls[name]
            of_kind = self._by_kind.get(decl.kind)
            if of_kind is not None:
                for i, other in enumerate(of_kind):
                    if other is decl:
                        del of_kind[i]
                        break
            self._version += 1

    def add_module(self, module_name: str, decl_names: List[str]) -> None:
        if module_name in self._modules:
            raise ValueError("duplicate module: " + module_name)
        self._modules[module_name] = list(decl_names)

    # -- dependency analysis ------------------------------------------------------
    def collect_consts(self, e: Expr) -> List[str]:
        """All constant names occurring in ``e`` (in traversal order)."""
        out: List[str] = []
        seen = set()
        stack = [e]
        while stack:
            node = stack.pop()
            if isinstance(node, Expr):
                if isinstance(node, Const) and node.name not in seen:
                    seen.add(node.name)
                    out.append(node.name)
                for c in node.children():
                    stack.append(c)
        return out

    def direct_dependencies(self, name: str) -> List[str]:
        decl = self.get(name)
        deps = self.collect_consts(decl.type)
        value = getattr(decl, "value", None)
        if value is not None:
            deps.extend(self.collect_consts(value))
        return deps

    def transitive_dependencies(self, name: str) -> List[str]:
        seen: List[str] = []
        stack = [name]
        while stack:
            cur = stack.pop()
            for dep in self.direct_dependencies(cur):
                if dep not in seen and dep != name:
                    seen.append(dep)
                    stack.append(dep)
        return seen

    def transitive_axioms(self, name: str) -> List[str]:
        """All axioms a theorem depends on (its logical footprint)."""
        axioms: List[str] = []
        stack = [name]
        seen = {name}
        while stack:
            cur = stack.pop()
            decl = self.get(cur)
            if isinstance(decl, AxiomDecl):
                if cur not in axioms:
                    axioms.append(cur)
            for dep in self.direct_dependencies(cur):
                if dep not in seen:
                    seen.add(dep)
                    stack.append(dep)
        return axioms

    def copy(self) -> "Environment":
        clone = Environment()
        clone._decls = dict(self._decls)
        clone._by_kind = {k: list(v) for k, v in self._by_kind.items()}
        clone._names = list(self._names)
        clone._names_version = self._names_version
        clone._simp_lemmas = list(self._simp_lemmas)
        clone._modules = {k: list(v) for k, v in self._modules.items()}
        clone._version = self._version
        return clone
