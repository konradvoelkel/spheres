"""A tiny, closed expression language for families and rules.

Grammar: integer constants, names from an allowlist, + - * %, unary -, comparisons (chained),
and / or / not. Interpreted node by node; nothing is ever passed to eval().
"""

from __future__ import annotations

import ast
import operator
from collections.abc import Callable, Mapping
from typing import Any

import deal

_BIN = {
    ast.Add: operator.add,
    ast.Sub: operator.sub,
    ast.Mult: operator.mul,
    ast.Mod: operator.mod,
}
_CMP = {
    ast.Eq: operator.eq,
    ast.NotEq: operator.ne,
    ast.Lt: operator.lt,
    ast.LtE: operator.le,
    ast.Gt: operator.gt,
    ast.GtE: operator.ge,
}


class ExprError(ValueError):
    pass


def names_read(src: object) -> set[str]:
    """The names an expression mentions (empty for a constant or unparseable text)."""
    if not isinstance(src, str):
        return set()
    try:
        tree = ast.parse(src.strip(), mode="eval")
    except SyntaxError:
        return set()
    return {n.id for n in ast.walk(tree) if isinstance(n, ast.Name)}


@deal.raises(ExprError)
@deal.ensure(lambda src, names, result: names_read(src) <= set(names))
def compile_expr(
    src: object, names: frozenset[str] | set[str]
) -> Callable[[Mapping[str, int]], int | bool]:
    if isinstance(src, bool):
        raise ExprError("booleans are not expressions")
    if isinstance(src, int):
        const = src
        return lambda env: const
    if not isinstance(src, str) or not src.strip():
        raise ExprError("empty expression")
    try:
        tree = ast.parse(src.strip(), mode="eval").body
    except SyntaxError as e:
        raise ExprError(f"syntax error in {src!r}: {e.msg}") from None
    _check(tree, frozenset(names), src)
    return _closure(tree)


def _check(n: ast.AST, names: frozenset[str], src: str) -> None:
    if isinstance(n, ast.Constant):
        if type(n.value) is not int:
            raise ExprError(f"only integer constants allowed in {src!r}")
    elif isinstance(n, ast.Name):
        if n.id not in names:
            raise ExprError(
                f"unknown name {n.id!r} in {src!r} (allowed: {', '.join(sorted(names))})"
            )
    elif isinstance(n, ast.BinOp) and type(n.op) in _BIN:
        _check(n.left, names, src)
        _check(n.right, names, src)
    elif isinstance(n, ast.UnaryOp) and isinstance(n.op, (ast.USub, ast.Not)):
        _check(n.operand, names, src)
    elif isinstance(n, ast.BoolOp) and isinstance(n.op, (ast.And, ast.Or)):
        for v in n.values:
            _check(v, names, src)
    elif isinstance(n, ast.Compare) and all(type(o) in _CMP for o in n.ops):
        _check(n.left, names, src)
        for c in n.comparators:
            _check(c, names, src)
    else:
        raise ExprError(f"forbidden syntax {type(n).__name__} in {src!r}")


def _closure(n: ast.AST) -> Callable[[Mapping[str, int]], int | bool]:
    """Turn a checked tree into nested closures once, so evaluation does no tree walking."""
    if isinstance(n, ast.Constant):
        v = n.value
        assert type(v) is int, "_check admits integer constants only"
        return lambda env: v
    if isinstance(n, ast.Name):
        name = n.id
        return lambda env: env[name]
    if isinstance(n, ast.BinOp):
        f, lhs, rhs = _BIN[type(n.op)], _closure(n.left), _closure(n.right)
        return lambda env: f(lhs(env), rhs(env))
    if isinstance(n, ast.UnaryOp):
        o = _closure(n.operand)
        if isinstance(n.op, ast.USub):
            return lambda env: -o(env)
        return lambda env: not o(env)
    if isinstance(n, ast.BoolOp):
        parts = [_closure(v) for v in n.values]
        if isinstance(n.op, ast.And):
            return lambda env: all(f(env) for f in parts)
        return lambda env: any(f(env) for f in parts)
    if isinstance(n, ast.Compare):
        first = _closure(n.left)
        rest = [
            (_CMP[type(op)], _closure(c))
            for op, c in zip(n.ops, n.comparators, strict=True)
        ]

        def cmp(env: Mapping[str, int]) -> bool:
            left = first(env)
            for op, c in rest:
                right = c(env)
                if not op(left, right):
                    return False
                left = right
            return True

        return cmp
    raise ExprError(f"cannot evaluate {type(n).__name__}")


def _eval(n: ast.AST, env: Mapping[str, int]) -> Any:
    if isinstance(n, ast.Constant):
        return n.value
    if isinstance(n, ast.Name):
        return env[n.id]
    if isinstance(n, ast.BinOp):
        return _BIN[type(n.op)](_eval(n.left, env), _eval(n.right, env))
    if isinstance(n, ast.UnaryOp):
        v = _eval(n.operand, env)
        return -v if isinstance(n.op, ast.USub) else (not v)
    if isinstance(n, ast.BoolOp):
        if isinstance(n.op, ast.And):
            return all(_eval(v, env) for v in n.values)
        return any(_eval(v, env) for v in n.values)
    if isinstance(n, ast.Compare):
        left = _eval(n.left, env)
        for op, c in zip(n.ops, n.comparators, strict=True):
            right = _eval(c, env)
            if not _CMP[type(op)](left, right):
                return False
            left = right
        return True
    raise ExprError(f"cannot evaluate {type(n).__name__}")


def coords(p: int, q: int, a: int, b: int) -> dict[str, int]:
    """All coordinate names of SPEC §1.3 for pi_{a,b}(S^{p,q})."""
    s, k, t = p - q, a - p, b - q
    return {
        "p": p,
        "q": q,
        "a": a,
        "b": b,
        "s": s,
        "w": q,
        "k": k,
        "t": t,
        "m": k - t,
    }


CELL_NAMES = frozenset({"p", "q", "a", "b", "s", "w", "k", "t", "m"})
