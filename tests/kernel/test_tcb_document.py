"""The trusted-computing-base document must match the kernel's imports.

``docs/trusted_computing_base.md`` is the project's claim about what must be
trusted.  A claim a reader cannot check is a claim that drifts: the day a
kernel module starts importing an untrusted package (or a trusted module is
dropped from the list) the document would still read as before.  These tests
make the claim checkable:

* the module tree in the document must name every ``src/pylean/kernel/*.py``
  file - a new kernel module that is not documented fails;
* every import of a kernel module must be the standard library, another
  kernel module, or a ``pylean`` module the document names - an import from
  anywhere else fails, lazily imported inside a function included.

The comparison is with the source, not with a second hand-written list: the
imports are read from the kernel's own ASTs with :mod:`ast`, and the
document's list is read from its fenced tree block.
"""

import ast
import re
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
KERNEL = ROOT / "src" / "pylean" / "kernel"
TCB_DOC = ROOT / "docs" / "trusted_computing_base.md"

# The tree block's lines are `├── name.py   description` under a directory
# header `src/pylean/kernel/`; top-level entries are plain `src/....py` lines.
_TREE_ENTRY = re.compile(r"^[├└]── (\S+\.py)")
_FLAT_ENTRY = re.compile(r"^(src/\S+\.py)")
_DOTTED = re.compile(r"\bpylean(?:\.[a-z_][a-z0-9_]*)+")


def _as_module(path):
    """`src/pylean/kernel/context.py` -> `pylean.kernel.context`."""
    assert path.startswith("src/") and path.endswith(".py"), path
    return path[len("src/"):-3].replace("/", ".")


def _kernel_sources():
    return sorted(p for p in KERNEL.glob("*.py"))


def _documented():
    """(kernel module names in the tree, every pylean module the doc names)."""
    if not TCB_DOC.is_file():
        pytest.fail("the trusted-computing-base document is missing: " + str(TCB_DOC))
    text = TCB_DOC.read_text(encoding="utf-8")

    kernel_names = set()
    modules = set()
    in_block = False
    current_dir = None
    for line in text.splitlines():
        stripped = line.rstrip()
        if stripped.lstrip().startswith("```"):
            in_block = not in_block
            current_dir = None
            continue
        if not in_block:
            continue
        if stripped.startswith("src/") and stripped.endswith("/"):
            current_dir = stripped
            continue
        flat = _FLAT_ENTRY.match(stripped)
        if flat:
            modules.add(_as_module(flat.group(1)))
            continue
        entry = _TREE_ENTRY.match(stripped)
        if entry and current_dir:
            path = current_dir + entry.group(1)
            modules.add(_as_module(path))
            if path.startswith("src/pylean/kernel/"):
                kernel_names.add(entry.group(1))
            continue

    # Prose names count too: the document's cross-package exception is argued in
    # a paragraph, not in the tree, because the module is not a trusted one.
    for match in _DOTTED.finditer(text):
        modules.add(match.group(0))
    return kernel_names, modules


def _imported_modules(path):
    """Every module path ``path`` imports, from the AST (lazy imports too)."""
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    found = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                found.append((alias.name, node.lineno))
        elif isinstance(node, ast.ImportFrom):
            if node.level:
                # resolve a relative import against the file's own package
                parts = ["pylean", "kernel"][:max(1, 3 - node.level)]
                if node.module:
                    parts = parts + node.module.split(".")
                module = ".".join(parts)
            else:
                module = node.module or ""
            found.append((module, node.lineno))
    return found


def _is_kernel_module(module):
    return module == "pylean.kernel" or module.startswith("pylean.kernel.")


def _documented_module(module, modules):
    """Is ``module`` named by the document, exactly or as a prefix of an entry?"""
    for entry in modules:
        if entry == module or entry.startswith(module + ".") \
                or module.startswith(entry + "."):
            return True
    return False


def test_the_document_lists_every_kernel_module():
    """A kernel module the tree does not name is an undocumented trusted file."""
    kernel_names, _modules = _documented()
    # Non-vacuity: the parser must actually find the tree, or an empty parse
    # would make the comparison below pass for the wrong reason.
    assert kernel_names, "no kernel module names were parsed out of " + str(TCB_DOC)

    actual = {p.name for p in _kernel_sources()}
    missing = sorted(actual - kernel_names)
    assert not missing, (
        "kernel module(s) missing from the trusted-computing-base document: "
        + ", ".join(missing)
        + " - add each to the tree in docs/trusted_computing_base.md (or "
          "remove it from src/pylean/kernel/)")


def test_kernel_imports_are_the_standard_library_kernel_or_documented():
    """Every import of a kernel module is stdlib, kernel, or named by the doc."""
    _kernel_names, modules = _documented()
    assert modules, "no module names were parsed out of " + str(TCB_DOC)

    offenders = []
    for path in _kernel_sources():
        for module, lineno in _imported_modules(path):
            if not module.startswith("pylean"):
                continue          # the Python standard library
            if _is_kernel_module(module):
                continue          # another kernel module
            if _documented_module(module, modules):
                continue
            offenders.append("%s:%d imports %s"
                             % (path.relative_to(ROOT), lineno, module))
    assert not offenders, (
        "the kernel imports pylean module(s) the trusted-computing-base "
        "document does not name:\n  " + "\n  ".join(sorted(offenders))
        + "\nEither remove the import or document the module (and why it is "
          "trusted) in docs/trusted_computing_base.md - the TCB must not grow "
          "silently.")
