"""A tiny, closed expression language for families and rules.

Grammar: integer constants, names from an allowlist, + - * %, integer division `//` by a positive
constant, unary -, comparisons (chained), and / or / not, and calls of the functions in FUNCS
(`adams_m(k)`, `landweber_b(n)`, `two_part(n)`, `factorial(n)`, `gcd24(n)`, `is_prime(n)`) on one argument, `prime_part(p, n)` on two. Interpreted
node by node; nothing is ever passed to eval().
"""

from __future__ import annotations

import ast
import operator
from collections.abc import Callable, Mapping
from fractions import Fraction
from functools import cache, lru_cache
from math import comb, gcd
from math import factorial as _factorial

import deal


class ExprError(ValueError):
    pass


def _mod(a: int, b: int) -> int:
    if b == 0:
        raise ExprError(f"{a} % 0 is not defined")
    return a % b


_BIN: dict[type[ast.operator], Callable[[int, int], int]] = {
    ast.Add: operator.add,
    ast.Sub: operator.sub,
    ast.Mult: operator.mul,
    ast.Mod: _mod,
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

# Far above what the atlas has (610 characters, 9 levels): no expression may exhaust the interpreter's stack.
MAX_LENGTH = 4000
MAX_DEPTH = 60
# Combinations of the parameters that one family or sequence may try (at most 292365 do); 5 seconds or so.
MAX_TRIES = 3_000_000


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
    if not 3 <= k <= 2003 or k % 4 != 3:
        raise ExprError(
            f"adams_m({k}): the stem must be 4s - 1 with s >= 1, and at most 2003"
        )
    s = (k + 1) // 4
    return (bernoulli(2 * s) / (4 * s)).denominator


def landweber_b(n: int) -> int:
    """Landweber's b_n (Ann. of Math. 89, 1969, §2): a_n = 2^theta(n), theta(n) the number of
    0 < k < n with k = 0, 1, 2, 4 mod 8; b_n = 2 a_n for n not divisible by 4, else 4 a_n."""
    if not 1 <= n <= 2000:
        raise ExprError(f"landweber_b({n}): n must be between 1 and 2000")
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


def prime_part(p: int, n: int) -> int:
    """The largest power of the prime p dividing n, for n of either sign: prime_part(3, -18) = 9 (the K(1)-local
    sphere, SPEC §13.40)."""
    if not is_prime(p) or n == 0:
        raise ExprError(f"prime_part({p}, {n}): a prime and a number not 0")
    q = 1
    while n % (q * p) == 0:
        q *= p
    return q


BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
DECIDED = 3_317_044_064_679_887_385_961_981


def is_prime(n: int) -> bool:
    """Whether n is a prime number; False for every n < 2, negative n included, so a family may
    say `is_prime(p) and p >= 5` while its parameters run over negative values too.

    The test of Miller and Rabin with the first 13 primes as bases, which is exact below `DECIDED` (Sorenson and Webster,
    Math. Comp. 86, 2017). A larger number that passes it is not decided, and counts as no prime."""
    if n < 2:
        return False
    for p in BASES:
        if n % p == 0:
            return n == p
    odd = (n - 1) // two_part(n - 1)
    for a in BASES:
        x, d = pow(a, odd, n), odd
        while d != n - 1 and x not in (1, n - 1):
            x, d = x * x % n, 2 * d
        if x != n - 1 and d % 2 == 0:
            return False
    return n < DECIDED


# the number of arguments is 1 but for those in ARITY
ARITY = {"prime_part": 2}
FUNCS: dict[str, Callable[..., int]] = {
    "adams_m": adams_m,
    "landweber_b": landweber_b,
    "two_part": two_part,
    "factorial": factorial,
    "gcd24": gcd24,
    "is_prime": is_prime,
    "prime_part": prime_part,
}


def names_read(src: object) -> set[str]:
    """The names an expression mentions, without the functions it calls (empty for a constant or
    unparseable text)."""
    if not isinstance(src, str):
        return set()
    try:
        tree = ast.parse(src.strip(), mode="eval")
    except (SyntaxError, RecursionError, MemoryError):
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
    if len(src) > MAX_LENGTH:
        raise ExprError(f"an expression of {len(src)} characters")
    try:
        tree = ast.parse(src.strip(), mode="eval").body
    except SyntaxError as e:
        raise ExprError(f"syntax error in {src!r}: {e.msg}") from None
    except (RecursionError, MemoryError):
        raise ExprError("an expression nested too deeply") from None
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


def _check(n: ast.AST, names: frozenset[str], src: str, depth: int = 0) -> None:
    if depth > MAX_DEPTH:
        raise ExprError("an expression nested too deeply")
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
        _check(n.left, names, src, depth + 1)
        _check(n.right, names, src, depth + 1)
    elif isinstance(n, ast.Call):
        if not (
            isinstance(n.func, ast.Name)
            and n.func.id in FUNCS
            and len(n.args) == ARITY.get(n.func.id, 1)
            and not n.keywords
        ):
            raise ExprError(
                f"only {', '.join(sorted(FUNCS))} may be called, each with its number of arguments, in {src!r}"
            )
        for arg in n.args:
            _check(arg, names, src, depth + 1)
    elif isinstance(n, ast.UnaryOp) and isinstance(n.op, (ast.USub, ast.Not)):
        _check(n.operand, names, src, depth + 1)
    elif isinstance(n, ast.BoolOp) and isinstance(n.op, (ast.And, ast.Or)):
        for v in n.values:
            _check(v, names, src, depth + 1)
    elif isinstance(n, ast.Compare) and all(type(o) in _CMP for o in n.ops):
        _check(n.left, names, src, depth + 1)
        for c in n.comparators:
            _check(c, names, src, depth + 1)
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
        fn, args = FUNCS[n.func.id], [_closure(a) for a in n.args]
        if len(args) == 1:
            arg = args[0]
            return lambda env: fn(int(arg(env)))
        return lambda env: fn(*(int(a(env)) for a in args))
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
