"""Tests for the module manager (:mod:`pylean.modules`).

Covers loading Python modules into an environment, ``ModuleInfo``
bookkeeping, dependency queries, incremental-recompilation checks,
circular-import detection and the environment-swap machinery used while a
module body executes.
"""

import hashlib

import pytest

import pylean.api as api
from pylean.kernel import Const
from pylean.modules import (
    ModuleError,
    ModuleInfo,
    ModuleManager,
    _restore_env,
    _swap_env,
)
from pylean.stdlib import build_stdlib
from pylean.version import KERNEL_VERSION

# A module that declares two constants and records one import.
DECLS_SOURCE = '''\
"""A test module declaring two constants."""
__pylean_imports__ = ["std.base"]

from pylean.api import axiom, declare_def
from pylean.kernel import App, Const

declare_def("mmod.one", Const("Nat"),
            App(Const("Nat.succ"), Const("Nat.zero")))
axiom("mmod.assume", Const("Nat"), comment="assumption")
'''


def _write(tmp_path, name, code):
    """Write ``code`` to ``<name>.py`` inside ``tmp_path`` and return it."""
    path = tmp_path / (name + ".py")
    path.write_text(code, encoding="utf-8")
    return str(path)


@pytest.fixture()
def manager():
    """A module manager over a fresh standard-library environment."""
    return ModuleManager(build_stdlib())


# ---------------------------------------------------------------------------
# ModuleInfo
# ---------------------------------------------------------------------------

def test_module_info_defaults():
    """ModuleInfo fills in sensible defaults for optional fields."""
    info = ModuleInfo("m", "m.py")
    assert info.name == "m"
    assert info.path == "m.py"
    assert info.declarations == []
    assert info.imports == []
    assert info.source_hash == ""
    assert info.kernel_version == KERNEL_VERSION


# ---------------------------------------------------------------------------
# load
# ---------------------------------------------------------------------------

def test_load_records_module_info(manager, tmp_path):
    """A loaded module is registered with its declarations and hash."""
    path = _write(tmp_path, "mmod", DECLS_SOURCE)
    info = manager.load(path)

    assert info.name == "mmod"
    assert info.path == path
    assert info.declarations == ["mmod.assume", "mmod.one"]
    assert info.imports == ["std.base"]
    expected_hash = hashlib.sha256(
        (DECLS_SOURCE + KERNEL_VERSION).encode()).hexdigest()
    assert info.source_hash == expected_hash
    assert info.kernel_version == KERNEL_VERSION

    # registered in the manager and in the environment
    assert manager.modules["mmod"] is info
    assert manager.env.has("mmod.one")
    assert manager.env.has("mmod.assume")
    assert manager.env.modules() == {"mmod": ["mmod.assume", "mmod.one"]}


def test_load_does_not_leak_the_swapped_default_env(manager, tmp_path):
    """After load() the process-wide default environment is restored."""
    before = api._DEFAULT_ENV
    path = _write(tmp_path, "mmod", DECLS_SOURCE)
    manager.load(path)
    assert api._DEFAULT_ENV is before
    # the declarations landed in the manager's env, not the default one
    assert manager.env.has("mmod.one")


def test_load_derives_module_name_from_file_stem(manager, tmp_path):
    """Without an explicit name the file stem is used."""
    path = _write(tmp_path, "helper_mod", "# no declarations\n")
    info = manager.load(path)
    assert info.name == "helper_mod"
    assert info.declarations == []
    assert manager.modules["helper_mod"] is info


def test_load_explicit_module_name(manager, tmp_path):
    """An explicit ``module_name`` overrides the file stem."""
    path = _write(tmp_path, "mmod", "# no declarations\n")
    info = manager.load(path, module_name="custom")
    assert info.name == "custom"
    assert manager.modules["custom"] is info


def test_load_duplicate_module_name_raises(manager, tmp_path):
    """Loading a second file under an already-used name fails."""
    p1 = _write(tmp_path, "first", "# one\n")
    p2 = _write(tmp_path, "second", "# two\n")
    manager.load(p1, module_name="dup")
    with pytest.raises(ModuleError, match="already loaded"):
        manager.load(p2, module_name="dup")


def test_load_same_path_twice_raises(manager, tmp_path):
    """The same file cannot be loaded twice into one manager."""
    path = _write(tmp_path, "mmod", DECLS_SOURCE)
    manager.load(path)
    with pytest.raises(ModuleError, match="already loaded"):
        manager.load(path)


def test_load_is_isolated_per_manager(tmp_path):
    """Two managers with separate environments load the same file twice."""
    path = _write(tmp_path, "mmod", DECLS_SOURCE)
    mgr_a = ModuleManager(build_stdlib())
    mgr_b = ModuleManager(build_stdlib())
    info_a = mgr_a.load(path)
    info_b = mgr_b.load(path)
    assert info_a.declarations == info_b.declarations
    assert mgr_a.env.has("mmod.one")
    assert mgr_b.env.has("mmod.one")


def test_load_failure_propagates_and_restores_state(manager, tmp_path):
    """An exception inside the module body propagates; bookkeeping unwinds."""
    path = _write(tmp_path, "badmod", '''\
from pylean.api import declare_def
from pylean.kernel import Const
declare_def("badmod.x", Const("Nat"), Const("Nat.zero"))
raise RuntimeError("boom mid-module")
''')
    before = api._DEFAULT_ENV
    with pytest.raises(RuntimeError, match="boom"):
        manager.load(path)
    # the load stack was popped and the default env restored
    assert ModuleManager._stack == []
    assert api._DEFAULT_ENV is before
    assert manager.modules == {}


def test_load_missing_file_raises_oserror(manager, tmp_path):
    """A non-existent path fails with the underlying OSError."""
    missing = str(tmp_path / "does_not_exist.py")
    with pytest.raises(OSError):
        manager.load(missing)
    assert ModuleManager._stack == []


# ---------------------------------------------------------------------------
# dependencies / source_hash / needs_recompilation
# ---------------------------------------------------------------------------

def test_dependencies_of_loaded_module(manager, tmp_path):
    """Dependencies collect the transitive closure over each declaration."""
    path = _write(tmp_path, "mmod", DECLS_SOURCE)
    manager.load(path)
    # mmod.assume pulls in Nat; mmod.one adds Nat.zero and Nat.succ
    assert manager.dependencies("mmod") == \
        ["Nat", "Nat.zero", "Nat.succ"]


def test_dependencies_unknown_module_raises(manager):
    with pytest.raises(ModuleError, match="unknown module"):
        manager.dependencies("ghost")


def test_source_hash_query(manager, tmp_path):
    path = _write(tmp_path, "mmod", DECLS_SOURCE)
    info = manager.load(path)
    assert manager.source_hash("mmod") == info.source_hash


def test_source_hash_unknown_module_raises(manager):
    with pytest.raises(ModuleError, match="unknown module"):
        manager.source_hash("ghost")


def test_needs_recompilation(manager, tmp_path):
    """Recompilation triggers on unknown modules, hash or kernel changes."""
    path = _write(tmp_path, "mmod", DECLS_SOURCE)
    info = manager.load(path)

    # up to date
    assert not manager.needs_recompilation(
        "mmod", info.source_hash, KERNEL_VERSION)
    # unknown module
    assert manager.needs_recompilation("ghost", "", KERNEL_VERSION)
    # changed source
    assert manager.needs_recompilation("mmod", "stale-hash", KERNEL_VERSION)
    # changed kernel version
    assert manager.needs_recompilation(
        "mmod", info.source_hash, "pylean-kernel-0")


# ---------------------------------------------------------------------------
# circular import detection
# ---------------------------------------------------------------------------

def test_check_circular_acyclic_imports(manager, tmp_path):
    """A acyclic import graph reports no cycle."""
    a = _write(tmp_path, "a_mod", '__pylean_imports__ = ["b_mod"]\n')
    b = _write(tmp_path, "b_mod", '__pylean_imports__ = []\n')
    manager.load(a)
    manager.load(b)
    assert manager.check_circular() == []


def test_check_circular_detects_cycle(manager, tmp_path):
    """A cycle through recorded imports is reported with node names."""
    a = _write(tmp_path, "a_mod", '__pylean_imports__ = ["b_mod"]\n')
    b = _write(tmp_path, "b_mod", '__pylean_imports__ = ["a_mod"]\n')
    manager.load(a)
    manager.load(b)
    assert manager.check_circular() == ["a_mod", "b_mod", "a_mod"]


def test_check_circular_self_loop(manager):
    """A module importing itself is a one-node cycle."""
    manager.modules["selfy"] = ModuleInfo("selfy", "selfy.py", [], ["selfy"])
    assert manager.check_circular() == ["selfy", "selfy"]


def test_check_circular_ignores_unloaded_imports(manager, tmp_path):
    """Imports of modules that were never loaded are skipped."""
    path = _write(tmp_path, "mmod", '__pylean_imports__ = ["ghost_mod"]\n')
    manager.load(path)
    assert manager.check_circular() == []


# ---------------------------------------------------------------------------
# environment swap helpers
# ---------------------------------------------------------------------------

def test_swap_env_and_restore():
    """_swap_env installs the given env and clears the theorem registry."""
    saved_default = api._DEFAULT_ENV
    saved_registry = dict(api._REGISTRY)
    fresh = build_stdlib()
    try:
        api._REGISTRY["pending"] = None
        returned = _swap_env(fresh)
        assert api._DEFAULT_ENV is fresh
        assert returned is saved_default
        assert api._REGISTRY == {}
    finally:
        _restore_env(saved_default)
        api._REGISTRY.clear()
        api._REGISTRY.update(saved_registry)
    assert api._DEFAULT_ENV is saved_default


def test_module_sees_only_the_manager_env(manager, tmp_path):
    """Declarations created during execution go to the manager's env only."""
    code = '''\
from pylean.api import declare_def
from pylean.kernel import Const
declare_def("swapmod.c", Const("Nat"), Const("Nat.zero"))
'''
    path = _write(tmp_path, "swapmod", code)
    manager.load(path)
    assert manager.env.has("swapmod.c")
    # the default environment (whatever it is) never received the decl
    default = api._DEFAULT_ENV
    if default is not None and default is not manager.env:
        assert not default.has("swapmod.c")
