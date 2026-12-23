"""Reading a serialised proof certificate for ``pylean certificate-verify``.

``ProofCertificate.to_dict`` (``pylean.kernel.certificates``) renders the
statement and the proof term with ``Expr.to_string``: a compact
s-expression syntax.  The kernel has no inverse of that rendering and this
card must not change the kernel, so the inverse lives here, next to the one
command that needs it.

The document is JSON::

    {
      "schema": "pylean-certificate-1",
      "name": "nat_refl",
      "statement": "(n : Nat) -> (Nat #0 #0)",
      "proof_term": "(fun (n : Nat) => ({Eq.refl 1} Nat #0))",
      "axioms": [],
      "kernel_version": "pylean-kernel-0.9.0",
      "dependencies": [...]
    }

``schema`` identifies the document format (``CERTIFICATE_SCHEMA`` in
``pylean.kernel.certificates``); a document with a missing or different
schema is rejected before any field is read, so an old or foreign format
cannot be silently misread.  Of the fields, ``name``, ``statement`` and
``proof_term`` are required; ``axioms`` defaults to the empty footprint and
``kernel_version`` to the running kernel's version.  A document that does
not parse is an error, never a partially built certificate: the caller
exits 1 with the message.

The text syntax is ambiguous in principle (a ``Pi`` argument is not
parenthesised by ``to_string``), so the parser is deliberately
best-effort: a mis-parse can only make the kernel *reject* a proof, never
accept one, because every certificate is re-type-checked from scratch.
"""

from __future__ import annotations

import json
from typing import List, Optional

from pylean.kernel import (
    App,
    BinderInfo,
    Const,
    Expr,
    Lam,
    Let,
    Meta,
    Pi,
    Sort,
    Var,
    level_imax,
    level_max,
    level_of_int,
    level_one,
    level_param,
    level_succ,
    level_zero,
)
from pylean.kernel.certificates import CERTIFICATE_SCHEMA, ProofCertificate
from pylean.kernel.universes import Level
from pylean.version import KERNEL_VERSION


class CertificateError(Exception):
    """A certificate document that cannot be read as one."""


# -- tokenising the textual term rendering ------------------------------------

_DELIMITERS = "(){}:,"
_ARROWS = ("->", "=>", ":=")


def _tokenize(text: str) -> List[str]:
    toks: List[str] = []
    i = 0
    n = len(text)
    while i < n:
        c = text[i]
        if c.isspace():
            i += 1
            continue
        pair = text[i:i + 2]
        if pair in _ARROWS:
            toks.append(pair)
            i += 2
            continue
        if c in _DELIMITERS:
            toks.append(c)
            i += 1
            continue
        if c == "+":
            # only the level suffix `+1` starts with `+`
            if text[i:i + 2] != "+1":
                raise CertificateError(
                    "unexpected `+` at offset %d of %r" % (i, text))
            toks.append("+1")
            i += 2
            continue
        j = i
        while j < n and not text[j].isspace() and text[j] not in _DELIMITERS:
            if text[j:j + 2] in _ARROWS:
                break
            j += 1
        toks.append(text[i:j])
        i = j
    return toks


class _TermParser:
    """Recursive descent over the rendering ``Expr.to_string`` produces."""

    def __init__(self, text: str) -> None:
        self.text = text
        self.toks = _tokenize(text)
        self.pos = 0
        # Binder names in scope, outermost first: to_string renders a bound
        # variable as its binder's name, so reading one back means resolving
        # that name to a de Bruijn index.
        self.names: List[str] = []

    def _push(self, name: str) -> None:
        self.names.append(name)

    def _pop(self) -> None:
        self.names.pop()

    def _name_or_const(self, name: str) -> Expr:
        for index, bound in enumerate(reversed(self.names)):
            if bound == name:
                return Var(index)
        return Const(name)

    # -- cursor ------------------------------------------------------------
    def peek(self) -> Optional[str]:
        if self.pos >= len(self.toks):
            return None
        return self.toks[self.pos]

    def next(self) -> str:
        tok = self.peek()
        if tok is None:
            raise CertificateError(
                "unexpected end of the term %r" % self.text)
        self.pos += 1
        return tok

    def expect(self, want: str) -> None:
        got = self.next()
        if got != want:
            raise CertificateError(
                "expected %r in the term %r, found %r"
                % (want, self.text, got))

    # -- universe levels ---------------------------------------------------
    def level(self) -> Level:
        tok = self.next()
        if tok in ("max", "imax"):
            self.expect("(")
            left = self.level()
            self.expect(",")
            right = self.level()
            self.expect(")")
            return level_max(left, right) if tok == "max" \
                else level_imax(left, right)
        if tok == "(":
            inner = self.level()
            self.expect("+1")
            self.expect(")")
            return level_succ(inner)
        base = level_of_int(int(tok)) if tok.isdigit() else level_param(tok)
        if self.peek() == "+1":
            self.next()
            return level_succ(base)
        return base

    # -- expressions -------------------------------------------------------
    def expr(self) -> Expr:
        tok = self.peek()
        if tok is None:
            raise CertificateError("the term %r ends early" % self.text)
        if tok == "(":
            return self._paren()
        self.next()
        if tok == "Prop":
            return Sort(level_zero())
        if tok == "Type":
            if self.peek() is not None and self.peek().isdigit():
                return Sort(level_of_int(int(self.next()) + 1))
            return Sort(level_one())
        if tok == "Sort":
            return Sort(self.level())
        if tok == "{":
            name = self.next()
            levels: List[Level] = []
            while self.peek() != "}":
                levels.append(self.level())
            self.expect("}")
            return Const(name, tuple(levels))
        if tok.startswith("#"):
            return Var(int(tok[1:]))
        if tok.startswith("?m"):
            return Meta(int(tok[2:]))
        return self._name_or_const(tok)

    def _paren(self) -> Expr:
        self.expect("(")
        tok = self.peek()
        if tok == "fun":
            self.next()
            self.expect("(")
            name = self.next()
            self.expect(":")
            domain = self.expr()
            self.expect(")")
            self.expect("=>")
            self._push(name)
            body = self.expr()
            self._pop()
            self.expect(")")
            return Lam(name, domain, body, BinderInfo.DEFAULT)
        if tok == "let":
            self.next()
            name = self.next()
            self.expect(":")
            ty = self.expr()
            self.expect(":=")
            value = self.expr()
            self.expect("in")
            self._push(name)
            body = self.expr()
            self._pop()
            self.expect(")")
            return Let(name, ty, value, body)
        after = self.toks[self.pos + 1] if self.pos + 1 < len(self.toks) \
            else None
        if tok is not None and after == ":":
            # a Pi binder group: (name : domain) -> codomain
            name = self.next()
            self.expect(":")
            domain = self.expr()
            self.expect(")")
            self.expect("->")
            self._push(name)
            codomain = self.expr()
            self._pop()
            return Pi(name, domain, codomain, BinderInfo.DEFAULT)
        # an application group: (head arg ...)
        args: List[Expr] = []
        while self.peek() != ")":
            args.append(self.expr())
        self.expect(")")
        if not args:
            raise CertificateError("empty group in the term %r" % self.text)
        result = args[0]
        for arg in args[1:]:
            result = App(result, arg)
        return result

    def parse(self) -> Expr:
        result = self.expr()
        if self.pos != len(self.toks):
            raise CertificateError(
                "trailing %r after the term %r"
                % (" ".join(self.toks[self.pos:]), self.text))
        return result


def parse_term(text: str) -> Expr:
    """Parse the ``Expr.to_string`` rendering back into a kernel term."""
    if not isinstance(text, str) or not text.strip():
        raise CertificateError("a certificate term must be a non-empty string")
    return _TermParser(text).parse()


def load_certificate(text: str) -> ProofCertificate:
    """Read a JSON certificate document into a :class:`ProofCertificate`."""
    try:
        doc = json.loads(text)
    except json.JSONDecodeError as e:
        raise CertificateError("not valid JSON: %s" % e) from e
    if not isinstance(doc, dict):
        raise CertificateError("a certificate document must be a JSON object")

    # The schema is checked before any field is read: the verifier finds the
    # rest of the document by name, so a renamed or re-encoded field in an old
    # format would otherwise be read as something it is not.
    if "schema" not in doc:
        raise CertificateError(
            "the certificate has no 'schema' field: this loader reads %r, "
            "found nothing" % (CERTIFICATE_SCHEMA,))
    schema = doc["schema"]
    if schema != CERTIFICATE_SCHEMA:
        raise CertificateError(
            "unknown certificate schema: this loader reads %r, found %r"
            % (CERTIFICATE_SCHEMA, schema))

    def field(name: str) -> object:
        if name not in doc:
            raise CertificateError("the certificate has no %r field" % name)
        return doc[name]

    name = field("name")
    if not isinstance(name, str) or not name:
        raise CertificateError("the certificate's 'name' must be a string")
    statement = parse_term(field("statement"))
    proof_term = parse_term(field("proof_term"))

    axioms = doc.get("axioms", [])
    if not isinstance(axioms, list) or not all(
            isinstance(a, str) for a in axioms):
        raise CertificateError(
            "the certificate's 'axioms' must be a list of names")
    kernel_version = doc.get("kernel_version", KERNEL_VERSION)
    if not isinstance(kernel_version, str):
        raise CertificateError(
            "the certificate's 'kernel_version' must be a string")

    return ProofCertificate(
        name=name,
        statement=statement,
        proof_term=proof_term,
        axioms=list(axioms),
        kernel_version=kernel_version,
    )
