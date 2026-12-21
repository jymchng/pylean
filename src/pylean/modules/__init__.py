"""Module management: namespaces, imports, dependency tracking and
circular-import detection.

PyLean modules are Python files whose top-level ``@theorem`` /
``@prove`` declarations are collected into a named unit of the
environment.  The loader records declaration hashes and dependency
information so that cached results can be invalidated when dependencies
change (incremental checking).
"""

from __future__ import annotations

import hashlib
import importlib.util
import sys
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Set

from pylean.kernel import Environment
from pylean.version import KERNEL_VERSION


@dataclass
class ModuleInfo:
    name: str
    path: str
    declarations: List[str] = field(default_factory=list)
    imports: List[str] = field(default_factory=list)
    source_hash: str = ""
    kernel_version: str = KERNEL_VERSION


class ModuleError(Exception):
    pass


class ModuleManager:
    """Loads PyLean modules and tracks their dependencies."""

    def __init__(self, env: Environment) -> None:
        self.env = env
        self.modules: Dict[str, ModuleInfo] = {}

    # ------------------------------------------------------------------
    def load(self, path: str, module_name: Optional[str] = None) -> ModuleInfo:
        """Execute a Python module and record its declarations."""
        import os
        path = os.path.abspath(path)
        if module_name is None:
            module_name = os.path.splitext(os.path.basename(path))[0]
        if module_name in self.modules:
            raise ModuleError("module already loaded: " + module_name)
        # circular import detection: record the load stack
        self._stack.append(module_name)
        try:
            source = open(path, "r", encoding="utf-8").read()
            source_hash = hashlib.sha256(
                (source + KERNEL_VERSION).encode()).hexdigest()
            before = set(self.env.decl_names())
            spec = importlib.util.spec_from_file_location(
                "pylean_module_" + module_name, path)
            module = importlib.util.module_from_spec(spec)
            sys.modules[spec.name] = module
            saved_env = _swap_env(self.env)
            try:
                spec.loader.exec_module(module)
            finally:
                _restore_env(saved_env)
            after = set(self.env.decl_names())
            new_decls = sorted(after - before)
            # imports made by the module (via pylean_module registry)
            imports = sorted(getattr(module, "__pylean_imports__", []))
            info = ModuleInfo(module_name, path, new_decls, imports,
                              source_hash)
            self.modules[module_name] = info
            self.env.add_module(module_name, new_decls)
            return info
        finally:
            self._stack.pop()

    _stack: List[str] = []

    # ------------------------------------------------------------------
    def check_circular(self) -> List[str]:
        """Return a cycle in the import graph if one exists."""
        graph = {name: info.imports for name, info in self.modules.items()}
        state: Dict[str, int] = {}
        stack: List[str] = []

        def visit(node: str) -> Optional[List[str]]:
            state[node] = 1
            stack.append(node)
            for dep in graph.get(node, []):
                if dep not in graph:
                    continue
                if state.get(dep) == 1:
                    return stack[stack.index(dep):] + [dep]
                if state.get(dep, 0) == 0:
                    cycle = visit(dep)
                    if cycle:
                        return cycle
            stack.pop()
            state[node] = 2
            return None

        for name in graph:
            if state.get(name, 0) == 0:
                cycle = visit(name)
                if cycle:
                    return cycle
        return []

    # ------------------------------------------------------------------
    def dependencies(self, module_name: str) -> List[str]:
        info = self.modules.get(module_name)
        if info is None:
            raise ModuleError("unknown module: " + module_name)
        deps: List[str] = []
        for decl in info.declarations:
            for dep in self.env.transitive_dependencies(decl):
                if dep not in deps:
                    deps.append(dep)
        return deps

    def source_hash(self, module_name: str) -> str:
        info = self.modules.get(module_name)
        if info is None:
            raise ModuleError("unknown module: " + module_name)
        return info.source_hash

    def needs_recompilation(self, module_name: str,
                            recorded_hash: str,
                            recorded_kernel: str) -> bool:
        info = self.modules.get(module_name)
        if info is None:
            return True
        if recorded_kernel != KERNEL_VERSION:
            return True
        return info.source_hash != recorded_hash


# ---------------------------------------------------------------------------
# environment swap for module execution
# ---------------------------------------------------------------------------

_SAVED_ENV = None


def _swap_env(env: Environment):
    global _SAVED_ENV
    from pylean import api
    _SAVED_ENV = api._DEFAULT_ENV
    api._DEFAULT_ENV = env
    api._REGISTRY.clear()
    return _SAVED_ENV


def _restore_env(saved):
    from pylean import api
    api._DEFAULT_ENV = saved
