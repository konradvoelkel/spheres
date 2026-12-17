"""A tiny, closed expression language for families and rules.

Grammar: integer constants, names from an allowlist, + - * %, integer division `//` by a positive
constant, unary -, comparisons (chained), and / or / not, and calls of the functions in FUNCS
(`adams_m(k)`, `landweber_b(n)`, `two_part(n)`, `factorial(n)`, `gcd24(n)`, `is_prime(n)`) on one argument. Interpreted
node by node; nothing is ever passed to eval().
"""

from __future__ import annotations

import ast
import operator
from collections.abc import Callable, Mapping
from fractions import Fraction
from functools import cache, lru_cache
from math import comb, gcd, isqrt
from math import factorial as _factorial
from typing import Any

import deal

_BIN = {
    ast.Add: operator.add,
    ast.Sub: operator.sub,
    ast.Mult: operator.mul,
    ast.Mod: operator.mod,
    ast.FloorDiv: operator.floordiv,  # by a positive constant only (_check)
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


# ---- functions -----------------------------------------------------------------------------


@cache
def bernoulli(n: int) -> Fraction:
    """The Bernoulli number B_n (B_1 = -1/2), exactly."""
    if n < 0:
        raise ExprError(f"B_{n} is not defined")
    if n == 0:
        return Fraction(1)
    if n > 1 and n % 2:
        return Fraction(0)
    return -sum(
        (comb(n + 1, j) * bernoulli(j) for j in range(n)), Fraction(0)
    ) / (n + 1)


def adams_m(k: int) -> int:
    """Adams' m(2s) for the stem k = 4s - 1: the denominator of B_{2s}/4s (J(X) IV, §2).

    The order of the image of J in the stable stem k, e.g. 24, 240, 504, 480 for k = 3, 7, 11, 15."""
    if k < 3 or k % 4 != 3:
        raise ExprError(f"adams_m({k}): the stem must be 4s - 1 with s >= 1")
    s = (k + 1) // 4
    return (bernoulli(2 * s) / (4 * s)).denominator


def landweber_b(n: int) -> int:
    """Landweber's b_n (Ann. of Math. 89, 1969, §2): a_n = 2^theta(n), theta(n) the number of
    0 < k < n with k = 0, 1, 2, 4 mod 8; b_n = 2 a_n for n not divisible by 4, else 4 a_n."""
    if n < 1:
        raise ExprError(f"landweber_b({n}): n must be positive")
    theta = sum(1 for k in range(1, n) if k % 8 in (0, 1, 2, 4))
    return int(2**theta * (4 if n % 4 == 0 else 2))


def two_part(n: int) -> int:
    """The largest power of 2 dividing n, 2^nu_2(n): two_part(24) = 8 (Bachmann–Hopkins' 8n, SPEC §13.16)."""
    if n < 1:
        raise ExprError(f"two_part({n}): n must be positive")
    return n & -n


def factorial(n: int) -> int:
    """n!, the order of pi_2n(SU(n)) (Bott 1958)."""
    if not 0 <= n <= 1000:
        raise ExprError(f"factorial({n}): n must be between 0 and 1000")
    return _factorial(n)


def gcd24(n: int) -> int:
    """gcd(n, 24), the order of pi_2n+3(SU(n)) for even n >= 4 (SPEC §13.34)."""
    if n < 1:
        raise ExprError(f"gcd24({n}): n must be positive")
    return gcd(n, 24)


def is_prime(n: int) -> bool:
    """Whether n is a prime number; False for every n < 2, negative n included, so a family may
    say `is_prime(p) and p >= 5` while its parameters run over negative values too."""
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


FUNCS: dict[str, Callable[[int], int]] = {
    "adams_m": adams_m,
    "landweber_b": landweber_b,
    "two_part": two_part,
    "factorial": factorial,
    "gcd24": gcd24,
    "is_prime": is_prime,
}


def names_read(src: object) -> set[str]:
    """The names an expression mentions, without the functions it calls (empty for a constant or
    unparseable text)."""
    if not isinstance(src, str):
        return set()
    try:
        tree = ast.parse(src.strip(), mode="eval")
    except SyntaxError:
        return set()
    called = {
        id(n.func)
        for n in ast.walk(tree)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)
    }
    return {
        n.id
        for n in ast.walk(tree)
        if isinstance(n, ast.Name) and id(n) not in called
    }


def compile_expr(
    src: object, names: frozenset[str] | set[str]
) -> Callable[[Mapping[str, int]], int | bool]:
    """The expression as a function of its names. A build asks for a few hundred expressions several
    hundred thousand times, so each is compiled (and its contract checked) once; the result holds no
    state. Raises ExprError."""
    if isinstance(src, (str, int)):
        return _compiled(src, frozenset(names))
    raise ExprError("empty expression")


@lru_cache(maxsize=None, typed=True)  # typed: True is not the constant 1
@deal.raises(ExprError)
@deal.ensure(lambda src, names, result: names_read(src) <= names)
def _compiled(
    src: str | int, names: frozenset[str]
) -> Callable[[Mapping[str, int]], int | bool]:
    if isinstance(src, bool):
        raise ExprError("booleans are not expressions")
    if isinstance(src, int):
        const = src
        return lambda env: const
    if not src.strip():
        raise ExprError("empty expression")
    try:
        tree = ast.parse(src.strip(), mode="eval").body
    except SyntaxError as e:
        raise ExprError(f"syntax error in {src!r}: {e.msg}") from None
    _check(tree, names, src)
    return _closure(tree)


def _parts(n: ast.AST) -> list[ast.AST]:
    """Conditions that all hold where `n` does: the members of an `and`, the links of a chain `0 <= a <= b`."""
    if isinstance(n, ast.BoolOp) and isinstance(n.op, ast.And):
        return [p for v in n.values for p in _parts(v)]
    if isinstance(n, ast.Compare):
        terms = [n.left, *n.comparators]
        return [
            ast.Compare(left=terms[i], ops=[op], comparators=[terms[i + 1]])
            for i, op in enumerate(n.ops)
        ]
    return [n]


def early_tests(
    src: str, params: list[str]
) -> list[list[Callable[[Mapping[str, int]], int | bool]]]:
    """For each parameter, in their order, the parts of a condition that can be decided once it is set: where one is
    false the whole condition is, whatever the later parameters are. A search over the parameters skips those
    (31 million combinations of the families, 2026-12-17). A part may raise where the whole, read from left to
    right, would have stopped before it: then it decides nothing."""
    compile_expr(src, set(params))  # checked as a whole
    out: list[list[Callable[[Mapping[str, int]], int | bool]]] = [
        [] for _ in params
    ]
    for part in _parts(ast.parse(src.strip(), mode="eval").body):
        read = {x.id for x in ast.walk(part) if isinstance(x, ast.Name)}
        at = max((params.index(x) for x in read if x in params), default=None)
        if at is not None:
            out[at].append(_closure(part))
    return out


def possible(
    tests: list[Callable[[Mapping[str, int]], int | bool]],
    env: Mapping[str, int],
) -> bool:
    """False where one of the early tests fails."""
    try:
        return all(test(env) for test in tests)
    except (ArithmeticError, ExprError, ValueError):
        return True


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
        if isinstance(n.op, ast.FloorDiv) and not (
            isinstance(n.right, ast.Constant)
            and type(n.right.value) is int
            and n.right.value > 0
        ):
            raise ExprError(f"`//` only by a positive constant in {src!r}")
        _check(n.left, names, src)
        _check(n.right, names, src)
    elif isinstance(n, ast.Call):
        if not (
            isinstance(n.func, ast.Name)
            and n.func.id in FUNCS
            and len(n.args) == 1
            and not n.keywords
        ):
            raise ExprError(
                f"only {', '.join(sorted(FUNCS))} of one argument may be called in {src!r}"
            )
        _check(n.args[0], names, src)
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
    if isinstance(n, ast.Call):
        assert isinstance(n.func, ast.Name), (
            "_check admits named functions only"
        )
        fn, arg = FUNCS[n.func.id], _closure(n.args[0])
        return lambda env: fn(int(arg(env)))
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
    if isinstance(n, ast.Call):
        assert isinstance(n.func, ast.Name), (
            "_check admits named functions only"
        )
        return FUNCS[n.func.id](int(_eval(n.args[0], env)))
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
