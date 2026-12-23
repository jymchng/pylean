"""The kernel capability table: every row backed by a test that still exists.

``docs/ARCHITECTURE.md`` has one table of what the kernel can and cannot do,
each row naming the test that pins it.  This test parses that table so a
capability cannot rot: the named file must exist and must still define the
named test, every status is one of the three the table documents, and a shape
the kernel does not support has to say why.

The rows are also cross-checked against the kernel sources when they are
written: each names a rule the code implements (``_NESTED_CONTAINERS``,
``declare_mutual_inductives``, ``PositiveOccurrenceError``, ``DEFAULT_FUEL``,
...).  A row for a rule that is not there would be a claim, not a capability.
"""

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ARCHITECTURE = ROOT / "docs" / "ARCHITECTURE.md"
REF = re.compile(r"`(tests/[\w/]+\.py)::(\w+)`")
STATUSES = {"supported", "partial", "rejected"}


def _table_rows():
    """The capability table's rows, as lists of cells."""
    rows = []
    in_table = False
    for line in ARCHITECTURE.read_text(encoding="utf-8").splitlines():
        if not line.strip().startswith("|"):
            if in_table:
                break
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        if not in_table:
            if cells and cells[0].lower() == "capability":
                in_table = True
            continue
        if all(set(c) <= set("-: ") for c in cells):
            continue
        rows.append(cells)
    assert in_table, "ARCHITECTURE.md has no table headed `capability`"
    return rows


def test_the_table_is_there_and_has_rows():
    assert len(_table_rows()) >= 10


def test_every_row_names_an_existing_test():
    for cells in _table_rows():
        refs = REF.findall(" ".join(cells))
        assert refs, "a capability row names no test: %r" % (cells,)
        for path, name in refs:
            source = ROOT / path
            assert source.is_file(), "%s names a file that is gone" % path
            text = source.read_text(encoding="utf-8")
            assert re.search(r"^def %s\b" % re.escape(name), text, re.M), \
                "%s names a test that is gone: %s" % (path, name)


def test_every_row_has_a_known_status():
    for cells in _table_rows():
        status = cells[1].strip().lower()
        assert status in STATUSES, "unknown status %r in %r" % (cells[1], cells)


def test_every_partial_or_rejected_row_gives_a_reason():
    for cells in _table_rows():
        status = cells[1].strip().lower()
        if status in ("partial", "rejected"):
            assert len(cells) >= 4 and cells[3].strip(), \
                "a %s row has no reason: %r" % (status, cells)
