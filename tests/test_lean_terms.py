"""The Lean rendering of conditions, indices and groups (`atlas.lean_terms`, SPEC §15.4, §15.5).

The contracts on the functions (balanced parentheses, closed arguments, no Python in the Lean, no duplicates among the
hypotheses) are fed random typed expressions here; and the rendering is read back by an evaluator that shares no code with
it: a condition has the truth value in Lean that it has in Python, a group is the group that `orders` of test_contracts
computes.
"""

from __future__ import annotations

import math
import re
from typing import Any

import pytest
from atlas import lean_terms as LT
from atlas import terms as T
from atlas.expr import compile_expr
from hypothesis import HealthCheck, given, settings
from hypothesis import strategies as st
from test_contracts import isomorphic, orders
from test_lean_render import ctx

RUN = settings(
    max_examples=200,
    deadline=None,
    suppress_health_check=[HealthCheck.too_slow, HealthCheck.filter_too_much],
)
NAMES = ["n", "i", "s"]
LEAN_NAMES = {n: n for n in NAMES}


# ---- typed expressions: integers and conditions (Lean does not take `¬ 3`) ------------------------------------------


def integers(depth: int, calls: bool) -> st.SearchStrategy[str]:
    leaf = st.one_of(
        st.sampled_from(NAMES), st.integers(-5, 12).map(lambda v: f"({v})")
    )
    if depth == 0:
        return leaf
    sub = st.deferred(lambda: integers(depth - 1, calls))
    parts = [
        leaf,
        st.tuples(sub, st.sampled_from(["+", "-", "*"]), sub).map(
            lambda x: f"({x[0]} {x[1]} {x[2]})"
        ),
        # by a positive constant only: `//` is Lean's `/` there, `%` is Lean's `%` for a positive modulus (expr.py)
        st.tuples(sub, st.sampled_from(["//", "%"]), st.integers(1, 5)).map(
            lambda x: f"({x[0]} {x[1]} {x[2]})"
        ),
        sub.map(lambda x: f"(-{x})"),
    ]
    if calls:
        parts.append(
            st.tuples(
                st.sampled_from(["adams_m", "two_part", "factorial", "gcd24"]),
                sub,
            ).map(lambda x: f"{x[0]}({x[1]})")
        )
    return st.one_of(*parts)


def conditions(depth: int) -> st.SearchStrategy[str]:
    ints = integers(2, False)
    cmp_ = st.one_of(
        st.tuples(
            ints, st.sampled_from(["<", "<=", "==", "!=", ">", ">="]), ints
        ).map(lambda x: f"({x[0]} {x[1]} {x[2]})"),
        st.tuples(ints, ints, ints).map(
            lambda x: f"({x[0]} < {x[1]} <= {x[2]})"
        ),
    )
    if depth == 0:
        return cmp_
    sub = st.deferred(lambda: conditions(depth - 1))
    return st.one_of(
        cmp_,
        st.tuples(sub, st.sampled_from(["and", "or"]), sub).map(
            lambda x: f"({x[0]} {x[1]} {x[2]})"
        ),
        sub.map(lambda x: f"(not {x})"),
    )


def lean_value(lean: str, env: dict[str, int]) -> Any:
    """Evaluate Lean text over ℤ: `/` and `%` by a positive constant are floor division and modulo, as in Python."""
    py = lean
    for a, b in (
        ("∧", " and "),
        ("∨", " or "),
        ("¬", " not "),
        ("≤", "<="),
        ("≥", ">="),
        ("≠", "!="),
    ):
        py = py.replace(a, b)
    py = re.sub(r"(?<![<>!=])=(?!=)", "==", py).replace("/", "//")
    return eval(py, {"__builtins__": {}}, env)


@RUN
@given(
    conditions(2),
    st.fixed_dictionaries(dict.fromkeys(NAMES, st.integers(-9, 20))),
)
def test_a_condition_is_true_in_lean_when_it_is_true_in_python(
    src: str, env: dict[str, int]
) -> None:
    lean = LT.lean_expr(
        src, LEAN_NAMES
    )  # its contracts: balanced, nothing of Python left
    assert bool(lean_value(lean, env)) == bool(
        compile_expr(src, frozenset(NAMES))(env)
    )


@RUN
@given(
    integers(3, False),
    st.fixed_dictionaries(dict.fromkeys(NAMES, st.integers(-9, 20))),
)
def test_an_integer_expression_has_the_same_value_in_lean(
    src: str, env: dict[str, int]
) -> None:
    lean = LT.lean_expr(src, LEAN_NAMES)
    assert lean_value(lean, env) == compile_expr(src, frozenset(NAMES))(env)


@RUN
@given(integers(3, True), st.booleans())
def test_indices_with_functions_are_closed_terms(src: str, nat: bool) -> None:
    """The contracts of `lean_expr`, `zexpr`, `nexpr`, `paren_arg` and `Ctx.hyp` on the shapes the data can have."""
    c = ctx()
    c.env = dict(LEAN_NAMES)
    ix = LT.ix_of(src, c)
    assert LT._closed(LT.zexpr(ix))
    if nat:
        LT.nexpr(ix, c)
        LT.nexpr(ix, c)  # a second time: no hypothesis twice
        assert len(set(c.hyps)) == len(c.hyps)


def test_the_arguments_of_a_function_are_one_term_each() -> None:
    """Found by the property above: `f (a) + (b)` is `(f a) + b`."""
    for s in ("(a) + (b)", "(a)(b)", "a + b", "(a + b)", "x", "-3", "(-3)"):
        r = LT.paren_arg(s)
        assert LT._closed(r), r


# ---- groups ---------------------------------------------------------------------------------------------------------

few = st.sampled_from([1, 2, 3, 4, 6, 8, 12, 24])
cyclic = st.one_of(
    st.just(T.Zero()),
    st.just(T.Int()),
    few.map(lambda n: T.Quot(T.Int(), n)),
)


def grow(child: st.SearchStrategy[T.Term]) -> st.SearchStrategy[T.Term]:
    return st.one_of(
        st.lists(child, min_size=2, max_size=3).map(
            lambda ps: T.Sum(tuple(ps))
        ),
        st.builds(T.Quot, child, few),
        st.builds(T.Pow, child, st.integers(min_value=0, max_value=2)),
    )


plain_groups = st.recursive(cyclic, grow, max_leaves=4)


def atoms(lean: str) -> list[int]:
    """The cyclic factors of the Lean type `group` writes: `Unit`, `ℤ`, `ZMod n`, `ModN (A) n`, products with ×."""
    pos = 0

    def factor() -> list[int]:
        nonlocal pos
        for lit, val in (("Unit", []), ("ℤ", [0])):
            if lean.startswith(lit, pos):
                pos += len(lit)
                return list(val)
        if m := re.compile(r"ZMod (\d+)").match(lean, pos):
            pos = m.end()
            return [int(m[1])]
        if lean.startswith("ModN (", pos):
            pos += len("ModN (")
            inner = product()
            assert lean[pos] == ")"
            m = re.compile(r"\) (\d+)").match(lean, pos)
            assert m, lean
            pos = m.end()
            return [math.gcd(x, int(m[1])) for x in inner]
        assert lean[pos] == "(", lean[pos:]
        pos += 1
        inner = product()
        assert lean[pos] == ")"
        pos += 1
        return inner

    def product() -> list[int]:
        nonlocal pos
        out = factor()
        while lean.startswith(" × ", pos):
            pos += 3
            out += factor()
        return out

    out = product()
    assert pos == len(lean), lean
    return out


@RUN
@given(plain_groups)
def test_the_lean_type_of_a_group_is_that_group(t: T.Term) -> None:
    lean = LT.group(t, ctx(None))  # its contract: balanced
    want = orders(t)[0]
    assert isomorphic(
        [x for x in atoms(lean) if x != 1], [x for x in want if x != 1]
    ), (lean, want)


def test_the_reader_of_lean_types_reads() -> None:
    assert atoms("ℤ × ZMod 4") == [0, 4]
    assert atoms("ModN (ℤ × ZMod 4) 2") == [2, 2]
    assert atoms("Unit") == []
    with pytest.raises(AssertionError):
        atoms("ZMod 2 ×")


def test_nested_extensions_have_different_names() -> None:
    """An extension whose end is an extension, inside a sum: each has a variable of its own, the inner one first."""
    z2 = T.Quot(T.Int(), 2)
    c = ctx()
    LT.group(T.Sum((T.Ext(z2, T.Ext(z2, T.Int())), T.Ext(z2, z2))), c)
    assert [x for x, _, _ in c.exts] == ["X1", "X2", "X3"]
    assert c.exts[1][2] == "X1"
