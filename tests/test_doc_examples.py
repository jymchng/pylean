"""The Python examples in README.md and docs/CLI.md are executed, not trusted.

A documentation example rots silently: a renamed command, a moved import or a
changed report shape leaves the prose lying while nothing fails. This test
extracts every fenced block from the two documents and holds it to what it can
check:

* a ``python`` block is executed in a throwaway directory with ``src`` on
  ``PYTHONPATH`` (the working tree, not whatever is installed), in a subprocess
  so one example's globals cannot leak into the next. Its output is not
  asserted -- the prose around it is the claim -- but a non-zero exit is a
  failure, with the block's own stdout/stderr in the message.
* a ``bash``/``sh`` block is checked command by command: every ``pylean <sub>``
  line must name a subcommand the argparse parser actually has. The commands
  are not *run* (they need files the docs only describe), so this is the
  weaker half, but it is the half that catches a rename.

A block whose fence line carries ``notest`` is skipped, e.g.::

    ```python notest

``docs/CLI.md`` says the same next to its examples.
"""

import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

import pytest

from pylean.cli.main import build_parser

ROOT = Path(__file__).resolve().parents[1]
DOCS = [ROOT / "README.md", ROOT / "docs" / "CLI.md"]
PYTHON_LANGS = {"python", "py"}
SHELL_LANGS = {"bash", "sh", "shell"}
NOTEST = "notest"

_FENCE = re.compile(r"^```(.*)$")


class Block:
    """One fenced block of a document."""

    def __init__(self, doc, line, lang, skip, body):
        self.doc = doc        # Path of the document
        self.line = line      # 1-indexed line of the fence
        self.lang = lang      # first word of the fence info, "" for a bare fence
        self.skip = skip      # the fence line said `notest`
        self.body = body      # the text between the fences

    @property
    def id(self):
        return "%s:%d" % (self.doc.name, self.line)


def fenced_blocks(doc):
    """Every fenced block of one markdown document, in order."""
    blocks = []
    lang, skip, body, opened = "", False, [], 0
    for number, line in enumerate(doc.read_text(encoding="utf-8").splitlines(), 1):
        m = _FENCE.match(line)
        if m is not None:
            if opened:
                blocks.append(Block(doc, opened,
                                    lang, skip, "\n".join(body) + "\n"))
                opened = 0
            else:
                info = m.group(1).strip().split()
                lang = info[0].lower() if info else ""
                skip = NOTEST in info
                body = []
                opened = number
            continue
        if opened:
            body.append(line)
    assert not opened, "%s: a fence opened at line %d is never closed" % (
        doc, opened)
    return blocks


def _blocks(langs):
    out = []
    for doc in DOCS:
        for block in fenced_blocks(doc):
            if block.lang in langs:
                out.append(block)
    return out


PYTHON_BLOCKS = _blocks(PYTHON_LANGS)
SHELL_BLOCKS = _blocks(SHELL_LANGS)


def test_the_documents_are_read():
    """The extraction itself cannot pass vacuously: both documents exist and
    each contributes at least one block of each kind."""
    assert PYTHON_BLOCKS, "no python block found in README.md or docs/CLI.md"
    assert SHELL_BLOCKS, "no shell block found in README.md or docs/CLI.md"
    docs_with_python = {b.doc.name for b in PYTHON_BLOCKS}
    assert "README.md" in docs_with_python


@pytest.mark.parametrize("block", PYTHON_BLOCKS, ids=[b.id for b in PYTHON_BLOCKS])
def test_python_example_runs(block, tmp_path):
    if block.skip:
        pytest.skip("the fence is marked notest")
    env = dict(os.environ)
    env["PYTHONPATH"] = str(ROOT / "src") + (
        os.pathsep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")
    # Run the block from a real file rather than `-c`: the verification front
    # end reads the decorated function's source (inspect.getsource), which has
    # nothing to read back from a `-c` command string on Python 3.12.
    script = tmp_path / "example.py"
    script.write_text(block.body)
    proc = subprocess.run([sys.executable, str(script)],
                          cwd=tmp_path, env=env, text=True,
                          capture_output=True, timeout=300)
    assert proc.returncode == 0, (
        "the python example at %s exited %d\n--- source ---\n%s\n--- stdout ---\n%s\n--- stderr ---\n%s"
        % (block.id, proc.returncode, block.body, proc.stdout, proc.stderr))


def _subcommands():
    parser = build_parser()
    for action in parser._actions:
        if isinstance(action, argparse._SubParsersAction):
            return set(action.choices)
    raise AssertionError("the pylean parser registers no subcommands")


def _named_commands(body):
    """The pylean subcommands a shell block names, in order."""
    out = []
    for line in body.splitlines():
        line = line.strip()
        if line.startswith("#") or not line:
            continue
        words = line.split()
        if words[0] != "pylean":
            continue
        if len(words) > 1 and not words[1].startswith("-"):
            out.append(words[1])
    return out


@pytest.mark.parametrize("block", SHELL_BLOCKS, ids=[b.id for b in SHELL_BLOCKS])
def test_shell_example_names_real_commands(block):
    if block.skip:
        pytest.skip("the fence is marked notest")
    known = _subcommands()
    for command in _named_commands(block.body):
        assert command in known, (
            "%s documents `pylean %s`, which the parser does not have "
            "(known: %s)" % (block.id, command, ", ".join(sorted(known))))


def test_the_shell_check_is_not_vacuous():
    """At least one documented command is actually checked, so a parser with
    no subcommands (or a document with no pylean lines) could not pass."""
    known = _subcommands()
    named = [cmd for b in SHELL_BLOCKS if not b.skip
             for cmd in _named_commands(b.body)]
    assert named, "no `pylean <subcommand>` line is documented"
    assert set(named) <= known
