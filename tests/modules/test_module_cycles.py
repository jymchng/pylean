"""Module import cycles and shared dependencies.

A module body imports another PyLean module by calling
``__pylean_manager__.load(...)``, so the loader can re-enter itself while the
importing file is still executing. These tests pin the three shapes that
distinction is about:

* ``a`` imports ``b`` and ``b`` imports ``a`` - a cycle, reported as a
  :class:`ModuleError` that names both files (and the CLI exits non-zero with
  that message instead of a traceback);
* a module that imports itself - the one-node cycle;
* a diamond, ``a`` imports ``b`` and ``c`` and both import ``d`` - not a cycle:
  ``d`` is executed exactly once.
"""

import os

import pytest

from pylean.modules import ModuleError, ModuleManager
from pylean.stdlib import build_stdlib


@pytest.fixture()
def manager():
    """A module manager over a fresh standard-library environment."""
    return ModuleManager(build_stdlib())


def _import_stmt(path):
    """The source line that imports ``path`` through the running loader."""
    return "__pylean_manager__.load(%r)\n" % path


def _write(tmp_path, name, code):
    path = tmp_path / (name + ".py")
    path.write_text(code, encoding="utf-8")
    return str(path)


def test_mutual_import_is_a_cycle_error(manager, tmp_path):
    """a imports b, b imports a: a clear error naming both files."""
    a = str(tmp_path / "a.py")
    b = str(tmp_path / "b.py")
    _write(tmp_path, "a", _import_stmt(b))
    _write(tmp_path, "b", _import_stmt(a))

    with pytest.raises(ModuleError) as exc:
        manager.load(a)

    message = str(exc.value)
    assert message.startswith("circular import detected:")
    assert a in message
    assert b in message
    # nothing half-loaded is registered, and the stack unwound
    assert manager.modules == {}
    assert manager._stack == []


def test_self_import_is_a_cycle_error(manager, tmp_path):
    """A module importing itself is the one-node cycle."""
    path = tmp_path / "selfy.py"
    path.write_text(_import_stmt(str(path)), encoding="utf-8")

    with pytest.raises(ModuleError) as exc:
        manager.load(str(path))

    message = str(exc.value)
    assert message.startswith("circular import detected:")
    assert str(path) in message
    assert manager._stack == []


def test_cycle_exits_non_zero_without_traceback(tmp_path, capsys):
    """The CLI reports the cycle and exits 1, printing no traceback."""
    from pylean.cli.main import main

    a = str(tmp_path / "a.py")
    b = str(tmp_path / "b.py")
    _write(tmp_path, "a", _import_stmt(b))
    _write(tmp_path, "b", _import_stmt(a))

    status = main(["check", a])

    captured = capsys.readouterr()
    assert status == 1
    assert "ERROR: circular import detected:" in captured.err
    assert os.path.abspath(a) in captured.err
    assert os.path.abspath(b) in captured.err
    assert "Traceback" not in captured.err
    assert "RecursionError" not in captured.err


def test_diamond_loads_shared_dependency_once(manager, tmp_path):
    """a imports b and c, both import d: d's body runs exactly once."""
    log = tmp_path / "d.log"
    d = _write(tmp_path, "d",
                "open(%r, 'a').write('d\\n')\n" % str(log))
    b = _write(tmp_path, "b", _import_stmt(d))
    c = _write(tmp_path, "c", _import_stmt(d))
    a = _write(tmp_path, "a", _import_stmt(b) + _import_stmt(c))

    manager.load(a)

    assert log.read_text(encoding="utf-8").splitlines() == ["d"]
    # one module entry for d, reached twice
    assert list(manager.modules) == ["d", "b", "c", "a"]
    assert manager._stack == []
