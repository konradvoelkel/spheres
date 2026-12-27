"""The expression language of families and rules (`atlas.expr`, SPEC §2.4): what it computes, what it refuses."""

from __future__ import annotations

from math import isqrt
from math import prod as product

import pytest
from atlas import expr, terms
from atlas.expr import ExprError, compile_expr, early_tests, possible


def value(src: str | int, **env: int) -> int | bool:
    return compile_expr(src, set(env))(env)


@pytest.mark.parametrize(
    ("src", "want"),
    [
        ("2*n - 3", 7),
        ("-n + 1", -4),
        ("-7 % 4", 1),
        ("n // 2", 2),
        ("-n // 2", -3),
        ("1 < n <= 5", True),
        ("1 < n < 5", False),
        ("5 < n < 9", False),
        ("n == 5 and k != 5", True),
        ("n > 5 or k >= 2", True),
        ("n > 5 or k > 2", False),
        ("not n > 5", True),
        ("prime_part(2, 8*k) + gcd24(n)", 17),
    ],
)
def test_what_it_computes(src: str, want: int | bool) -> None:
    assert value(src, n=5, k=2) == want


def test_a_constant() -> None:
    assert value(7) == 7 and value(" 7 ") == 7


@pytest.mark.parametrize(
    ("src", "why"),
    [
        ("", "empty"),
        ("  ", "empty"),
        (None, "empty"),
        (1.5, "empty"),
        (True, "booleans"),
        ("n +", "syntax"),
        ("m", "unknown name"),
        ("n + m", "unknown name"),
        ("m + n", "unknown name"),
        ("n < m", "unknown name"),
        ("m < n", "unknown name"),
        ("n and m", "unknown name"),
        ("-m", "unknown name"),
        ("gcd24(m)", "unknown name"),
        ("1.5", "integer constants"),
        ("'a'", "integer constants"),
        ("True", "integer constants"),
        ("n // 0", "positive constant"),
        ("n // -2", "positive constant"),
        ("4 // n", "positive constant"),
        ("n ** 2", "forbidden"),
        ("n / 2", "forbidden"),
        ("+n", "forbidden"),
        ("n in n", "forbidden"),
        ("n if n else 1", "forbidden"),
        ("lambda: 1", "forbidden"),
        ("n.real", "forbidden"),
        ("abs(n)", "may be called"),
        ("gcd24()", "may be called"),
        ("gcd24(n, n)", "may be called"),
        ("prime_part(2)", "may be called"),
        ("n.gcd24(1)", "may be called"),
        ("gcd24(n=1)", "may be called"),
        ("(" * 300 + "n" + ")" * 300, "syntax|nested"),
        ("-" * 1000 + "1", "nested"),
        ("n + " * 200 + "n", "nested"),
        ("n + " * 2000 + "n", "characters"),
    ],
)
def test_what_it_refuses(src: object, why: str) -> None:
    with pytest.raises(ExprError, match=why):
        compile_expr(src, {"n"})


@pytest.mark.parametrize(
    "src",
    [
        "n % 0",
        "adams_m(1)",
        "adams_m(4)",
        "adams_m(4003)",
        "landweber_b(0)",
        "landweber_b(1000000000)",
        "two_part(0)",
        "factorial(-1)",
        "factorial(1001)",
        "gcd24(0)",
        "prime_part(4, 2)",
        "prime_part(2, 0)",
    ],
)
def test_an_undefined_value_is_an_error_of_its_own(src: str) -> None:
    f = compile_expr(src, {"n"})
    with pytest.raises(ExprError):
        f({"n": 1})


def test_the_functions() -> None:
    # Adams, J(X) IV: the orders of the image of J in the stems 3, 7, 11, ...
    orders = [24, 240, 504, 480, 264, 65520, 24]
    assert [expr.adams_m(4 * s - 1) for s in range(1, 8)] == orders
    assert [expr.bernoulli(n) * 30 for n in range(6)] == [30, -15, 5, 0, -1, 0]
    with pytest.raises(ExprError):
        expr.bernoulli(-1)
    # b_n = 2 a_n, or 4 a_n where 4 divides n; a_n = 1, 2, 4, 4, 8, 8, 8, 8, 16
    assert [expr.landweber_b(n) for n in range(1, 10)] == [
        *(2, 4, 8, 16, 16, 16, 16, 32, 32),
    ]
    assert [expr.two_part(n) for n in (1, 2, 24, 48)] == [1, 2, 8, 16]
    assert [expr.factorial(n) for n in (0, 1, 5)] == [1, 1, 120]
    assert [expr.gcd24(n) for n in (1, 16, 48)] == [1, 8, 24]
    assert expr.prime_part(3, -18) == 9 and expr.prime_part(5, 18) == 1


def test_is_prime() -> None:
    def slowly(n: int) -> bool:
        return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

    for n in range(-5, 5000):
        assert expr.is_prime(n) == slowly(n), n
    # strong pseudoprimes to the first bases, and the least one to the first twelve
    for n in (2047, 3215031751, 318665857834031151167461):
        assert not expr.is_prime(n), n
    assert expr.is_prime(2**61 - 1) and not expr.is_prime(2**67 - 1)
    assert not expr.is_prime(2**89 - 1)  # a prime, but beyond what is decided


def test_early_tests_never_lose_a_value() -> None:
    """A part of the condition decides once its last parameter is set, and only what makes the whole false."""
    src = "2 <= a <= b and not a % 2 == 1 and (b < 5 or a == 2)"
    tests = early_tests(src, ["a", "b"])
    assert [len(t) for t in tests] == [2, 2]
    whole = compile_expr(src, {"a", "b"})
    for a in range(8):
        for b in range(8):
            env = {"a": a, "b": b}
            if whole(env):
                assert possible(tests[0], {"a": a}), env
            assert bool(whole(env)) == (
                possible(tests[0], env) and possible(tests[1], env)
            )
    with pytest.raises(ExprError):
        early_tests("a < c", ["a", "b"])
    # a part that raises decides nothing: the whole would have stopped before it
    assert possible(early_tests("a > 0 and 4 % a == 0", ["a"])[0][1:], {"a": 0})


def test_orders_that_can_be_factored() -> None:
    for n in (1, 12, 4446092851200, 2**200, 999983 * 7, 999999000001):
        assert product(terms.prime_powers(n)) == n
    for n in (int("9" * 40), 1000003 * 1000033):
        with pytest.raises(terms.TermError, match="factor"):
            terms.prime_powers(n)
