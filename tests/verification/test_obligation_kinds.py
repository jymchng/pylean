"""The obligation table: one documented row per kind the code can produce.

``OBLIGATION_KINDS`` (``verification/vc_generator.py``) is the canonical list
of the base obligation kinds the verifier produces, and ``docs/DESIGN.md``'s
"Obligation kinds" table is the one place they are described together - what
each states, the test that pins it, and whether it can be ``VERIFIED``
automatically today.

This test is the link between the two: it parses the table's first column out
of the document and compares it with the list, so a new kind cannot land
without a docs row (and a row cannot outlive its kind).  It also checks that
every test named in the table exists, because a table that points at a
deleted test is documentation that has stopped measuring anything.
"""

from pathlib import Path

from pylean.verification.vc_generator import (
    OBLIGATION_KINDS,
    OBLIGATION_KIND_ORDER,
    _kind_base,
)

ROOT = Path(__file__).resolve().parents[2]
DESIGN = ROOT / "docs" / "DESIGN.md"


def _cells(line):
    return [cell.strip() for cell in line.strip().strip("|").split("|")]


def _table_rows():
    """The rows of the obligation table, as lists of cells."""
    rows = []
    in_table = False
    for line in DESIGN.read_text(encoding="utf-8").splitlines():
        if not line.strip().startswith("|"):
            if in_table:
                break
            continue
        cells = _cells(line)
        if not in_table:
            if cells and cells[0].lower() == "obligation kind":
                in_table = True
            continue
        if all(set(cell) <= set("-: ") for cell in cells):
            continue
        rows.append(cells)
    assert in_table, "docs/DESIGN.md has no table headed `obligation kind`"
    return rows


def _unquote(cell):
    return cell.strip().strip("`").strip()


def test_the_table_covers_exactly_the_code_kinds():
    """Every kind in the module list has one row, and no row is extra."""
    documented = [_unquote(row[0]) for row in _table_rows()]

    assert len(documented) == len(set(documented)), \
        "a kind is documented more than once: %r" % (documented,)
    missing = [k for k in OBLIGATION_KINDS if k not in documented]
    extra = [k for k in documented if k not in OBLIGATION_KINDS]
    assert not missing, "undocumented obligation kind(s): %r" % (missing,)
    assert not extra, \
        "documented kind(s) the code cannot produce: %r" % (extra,)


def test_the_order_list_holds_the_same_kinds():
    """The report order is a permutation of the canonical list."""
    assert sorted(OBLIGATION_KIND_ORDER) == sorted(OBLIGATION_KINDS)
    assert len(OBLIGATION_KIND_ORDER) == len(set(OBLIGATION_KIND_ORDER))


def test_every_documented_kind_normalizes_to_itself():
    """A table row is a base kind: _kind_base leaves it unchanged."""
    for kind in OBLIGATION_KINDS:
        assert _kind_base(kind) == kind

    # the attributed/reasoned spellings the report really carries map onto them
    assert _kind_base("loop exit (line 7)") == "loop exit"
    assert _kind_base("unsupported construct: a closure") == \
        "unsupported construct"


def test_every_pinned_test_exists():
    """Every test the `pinned by` column names is still in the tree.

    A cell may list several tests, comma-separated (one obligation kind can
    be pinned by more than one): each reference is checked, so a list cannot
    hide a deleted test behind a live one.
    """
    for row in _table_rows():
        cell = _unquote(row[2])
        targets = [t.strip().strip("`").strip() for t in cell.split(",")]
        assert targets and all(targets), \
            "empty test reference in %r" % cell
        for target in targets:
            parts = target.split("::")
            assert len(parts) == 3, \
                "not a file::class::test reference: %r" % target
            path, cls, name = parts
            source = (ROOT / path).read_text(encoding="utf-8")
            assert "class %s" % cls in source, \
                "%s names a class that is gone: %s" % (target, cls)
            assert "def %s" % name in source, \
                "%s names a test that is gone: %s" % (target, name)
