"""Shared fixtures: a base environment with the standard library loaded."""
import sys
import os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))
# tests/helpers is shared by tests in several directories (kernel, cli), so the
# repository root goes on the path too and they import it as `tests.helpers`.
sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))

import pytest
from pylean.stdlib import build_stdlib
from pylean.kernel import Const, Pi, App, Var, level_one


@pytest.fixture()
def stdlib_env():
    return build_stdlib()


@pytest.fixture()
def fresh_env():
    return build_stdlib()


def make_nat():
    return Const("Nat")


def make_num(n: int):
    result = Const("Nat.zero")
    for _ in range(n):
        result = App(Const("Nat.succ"), result)
    return result


def eq_nat(a, b):
    return App(App(App(Const("Eq", (level_one(),)), Const("Nat")), a), b)


def forall_nat(name, body):
    return Pi(name, Const("Nat"), body)
