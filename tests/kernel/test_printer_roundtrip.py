"""Round-trip property of the textual term rendering.

Every kernel term has a textual rendering (``Expr.to_string``), and the
certificate verifier rebuilds terms by parsing that text
(``pylean.cli.certificate.parse_term``).  Nothing pinned print -> parse ->
equal before this file, so an ambiguous rendering would only ever surface as
a puzzling kernel rejection of a certificate that was correct.

This test walks every declaration of the standard library - its type, and
its value when it has one - renders it, parses the text back and asserts the
rebuilt term is *definitionally equal* to the original, not merely
syntactically similar.  Binder names are resolved exactly the way the
certificate verifier resolves them (``parse_term``'s innermost-first name
stack), because that is the reader the property exists for.

``interactive/pretty.py`` is the other renderer and has no inverse: nothing
parses its output, so the round-trip property belongs to ``to_string``, the
rendering certificates and ``inspect``'s textual output are built from.

Known limits of the text format are pinned below rather than hidden: the
rendering prints binder *names*, so a shadowed binder cannot be told apart
from the one it shadows, and a binder literally named ``fun`` or ``let``
collides with the parser's keyword dispatch.  Both are ambiguities of the
format, not of the parser; fixing them would mean renaming binders in the
kernel's ``to_string``, which this card does not do.
"""

import pytest

from pylean.cli.certificate import CertificateError, parse_term
from pylean.kernel import (
    App,
    Const,
    Converter,
    Lam,
    Let,
    Pi,
    Var,
)
from pylean.stdlib import build_stdlib


@pytest.fixture(scope="module")
def env():
    """One standard library for the whole file: it is read-only here."""
    return build_stdlib()


def _nat():
    return Const("Nat")


def _roundtrip(expr):
    """Render, read back - the certificate verifier's own path."""
    return parse_term(expr.to_string())


# ---------------------------------------------------------------------------
# the whole standard library
# ---------------------------------------------------------------------------

# The census this test was measured at: 85 declarations, 49 of which carry a
# value (the theorem and def declarations).  Pinned so a stdlib change is
# re-measured instead of silently shrinking what the round-trip covers.
EXPECTED_DECLARATIONS = 85
EXPECTED_TERMS = 136


def test_every_stdlib_declaration_roundtrips(env):
    """Type and value of every declaration: render, parse, def-eq."""
    conv = Converter(env)
    names = env.decl_names()
    failures = []
    terms = 0
    for name in names:
        decl = env.get(name)
        for label, expr in (("type", decl.type),
                           ("value", getattr(decl, "value", None))):
            if expr is None:
                continue
            terms += 1
            text = expr.to_string()
            try:
                rebuilt = parse_term(text)
            except CertificateError as exc:
                failures.append("%s %s: cannot parse %r (%s)"
                                % (name, label, text, exc))
                continue
            if not conv.is_def_eq(rebuilt, expr):
                failures.append("%s %s: %r reads back as %r"
                                % (name, label, text, rebuilt.to_string()))
    assert failures == []
    assert len(names) == EXPECTED_DECLARATIONS
    assert terms == EXPECTED_TERMS


# ---------------------------------------------------------------------------
# known-ambiguous shapes
# ---------------------------------------------------------------------------


@pytest.mark.parametrize("build", [
    lambda: App(Const("Nat.succ"), Pi("x", _nat(), _nat())),
    lambda: App(Pi("x", _nat(), _nat()), Const("Nat.zero")),
    lambda: Pi("x", Pi("y", _nat(), _nat()), _nat()),
    lambda: Pi("x", _nat(), Lam("y", _nat(), Var(1))),
    lambda: App(Const("Nat.succ"), Lam("y", _nat(), Var(0))),
])
def test_unparenthesised_pi_and_lam_arguments_roundtrip(env, build):
    """A Pi or Lam argument is printed without parentheses, and still reads back.

    ``to_string`` does not wrap a Pi in its own parentheses when it is an
    argument - ``(Nat.succ (x : Nat) -> Nat)`` - so the shape looks
    ambiguous at a glance.  It is pinned here as *correct*: the parser's
    application group is delimited by the outer parentheses, and the Pi
    branch consumes the ``->`` and its codomain before the group continues.
    """
    expr = build()
    assert Converter(env).is_def_eq(_roundtrip(expr), expr), expr.to_string()


def test_shadowed_binder_is_a_documented_limit(env):
    """A shadowed binder makes the text unable to name the outer one.

    The rendering carries names, not indices: ``(x : Nat) -> (x : Nat) ->
    (Nat.succ x)`` prints the reference to the *outer* ``x`` as ``x``, and the
    parser resolves a name to the innermost binder, so the rebuilt term
    refers to the inner one.  The two are not definitionally equal, and no
    parser could recover the difference from the text alone.
    """
    expr = Pi("x", _nat(), Pi("x", _nat(), App(Const("Nat.succ"), Var(1))))
    rebuilt = _roundtrip(expr)
    assert not Converter(env).is_def_eq(rebuilt, expr)
    # ... because the name resolved to the inner binder, i.e. Var(0).
    assert rebuilt.to_string() == expr.to_string()

    # The same shadowing is harmless when the inner scope never mentions the
    # outer binder - which is why the stdlib sweep above passes.
    harmless = Pi("x", _nat(), Pi("x", _nat(), Var(0)))
    assert Converter(env).is_def_eq(_roundtrip(harmless), harmless)


def test_binder_named_like_a_keyword_is_a_documented_limit():
    """`fun` and `let` open the parser's binder forms, so a binder named one
    cannot be read back: ``(fun : Nat) -> Nat`` is taken for a lambda."""
    for name in ("fun", "let"):
        with pytest.raises(CertificateError):
            _roundtrip(Pi(name, _nat(), _nat()))
    # A binder name that is not a keyword is fine, and so is the same name
    # when it is a *constant* rather than a binder.
    assert _roundtrip(Pi("f", _nat(), _nat())) is not None
    assert parse_term(Const("fun").to_string()) == Const("fun")


def test_let_body_binder_shadowing_is_the_same_limit(env):
    """`let` shadows like a Pi binder, and fails the same way."""
    expr = Let("x", _nat(), Const("Nat.zero"),
               Pi("x", _nat(), App(Const("Nat.succ"), Var(1))))
    assert not Converter(env).is_def_eq(_roundtrip(expr), expr)
