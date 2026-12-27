"""Property tests of the core's contracts (SPEC §15.4), on generated input.

The contracts themselves sit on the functions (`deal`); these tests feed them terms, normal forms
and expressions that Hypothesis generates over the atlas's own vocabulary.
"""

from __future__ import annotations

import contextlib
import itertools
import math
import random
from pathlib import Path

import deal
import pytest
from atlas import terms as T
from atlas.candidates import STATUS_ORDER, VERIF_ORDER, weaker
from atlas.expr import ExprError, compile_expr, early_tests, possible
from atlas.kinds import (
    INFTY,
    KINDS,
    MAPS,
    SINGLE_GROUPS,
    WITH_STABLE_ROW,
    transform,
)
from conftest import real_atlas
from hypothesis import HealthCheck, event, example, given, settings
from hypothesis import strategies as st

ROOT = Path(__file__).resolve().parents[1]
ATLAS = real_atlas()
VOC = ATLAS.voc
FAST = settings(
    max_examples=150,
    deadline=None,
    # filter_too_much: `cells` keeps only valid cells, and for motivic_unstable most random tuples are invalid;
    # the health check failed one pre-push run in about ten (2026-12-06), the property itself never did
    suppress_health_check=[HealthCheck.too_slow, HealthCheck.filter_too_much],
)


def test_contracts_are_on() -> None:
    with pytest.raises(deal.PreContractError):
        T.render_plain(T.Sum((T.Int(),)), VOC)


# ---- terms ---------------------------------------------------------------------------------

small = st.integers(min_value=-12, max_value=40)
modulus = st.integers(min_value=1, max_value=60)


def sym(s: T.Symbol) -> st.SearchStrategy[T.Term]:
    return st.tuples(*[small] * s.arity).map(lambda idx: T.Sym(s.id, idx))


ATOMS: st.SearchStrategy[T.Term] = st.one_of(
    st.just(T.Zero()),
    st.just(T.Int()),
    st.just(T.Unknown()),
    *[sym(s) for s in VOC.symbols.values()],
)


def grow(child: st.SearchStrategy[T.Term]) -> st.SearchStrategy[T.Term]:
    return st.one_of(
        st.lists(child, min_size=2, max_size=4).map(
            lambda ps: T.Sum(tuple(ps))
        ),
        st.builds(T.Ext, child, child),
        st.builds(T.Quot, child, modulus),
        st.builds(T.Pow, child, st.integers(min_value=0, max_value=3)),
        st.builds(T.Compl, child),
    )


terms = st.recursive(ATOMS, grow, max_leaves=8)


def grow_split(child: st.SearchStrategy[T.Term]) -> st.SearchStrategy[T.Term]:
    """Sums, quotients, powers and completions: no extensions (`Z . Z/2` is Z or Z + Z/2)."""
    return st.one_of(
        st.lists(child, min_size=2, max_size=4).map(
            lambda ps: T.Sum(tuple(ps))
        ),
        st.builds(T.Quot, child, modulus),
        st.builds(T.Pow, child, st.integers(min_value=0, max_value=3)),
        st.builds(T.Compl, child),
    )


known = st.recursive(
    st.one_of(st.just(T.Zero()), st.just(T.Int())), grow_split, max_leaves=8
)


# The groups the known terms stand for, worked out without atlas.terms: the orders of cyclic summands (0 for Z), the
# integral ones and the l-adically completed ones. Two finite lists give isomorphic groups exactly when every Z/m
# receives equally many homomorphisms from them.
Orders = tuple[list[int], list[int]]
few = st.sampled_from([1, 2, 3, 4, 6, 8, 12, 24])


def grow_few(child: st.SearchStrategy[T.Term]) -> st.SearchStrategy[T.Term]:
    """Few orders, so that two drawn groups are often isomorphic."""
    return st.one_of(
        st.lists(child, min_size=2, max_size=3).map(
            lambda ps: T.Sum(tuple(ps))
        ),
        st.builds(T.Quot, child, few),
        st.builds(T.Pow, child, st.integers(min_value=0, max_value=2)),
        st.builds(T.Compl, child),
    )


cyclic = st.one_of(
    st.just(T.Zero()),
    st.just(T.Int()),
    few.map(lambda n: T.Quot(T.Int(), n)),
)
groups = st.recursive(cyclic, grow_few, max_leaves=4)


def orders(t: T.Term) -> Orders:
    match t:
        case T.Zero():
            return [], []
        case T.Int():
            return [0], []
        case T.Quot(base, int(n)):
            a, c = orders(base)
            return [math.gcd(x, n) for x in a], [math.gcd(x, n) for x in c]
        case T.Compl(base):
            a, c = orders(base)
            return [], a + c
        case T.Pow(base, k):
            a, c = orders(base)
            return a * k, c * k
        case T.Sum(parts):
            each = [orders(p) for p in parts]
            return [x for a, _ in each for x in a], [
                x for _, c in each for x in c
            ]
    raise AssertionError(t)


def isomorphic(a: list[int], b: list[int]) -> bool:
    def homs(to: int, xs: list[int]) -> int:
        return math.prod(math.gcd(x, to) for x in xs)

    # every prime power that can occur, and 5 for the rank: it divides no order
    return all(homs(m, a) == homs(m, b) for m in (2, 4, 8, 3, 5))


@settings(FAST, max_examples=600)
@given(groups, groups)
def test_compare_decides_isomorphism(a: T.Term, b: T.Term) -> None:
    (a0, a1), (b0, b1) = orders(a), orders(b)
    same = isomorphic(a0, b0) and isomorphic(a1, b1)
    event("isomorphic" if same else "not isomorphic")
    how = T.compare(T.normalize(a, VOC), T.normalize(b, VOC))
    assert how == ("equal" if same else "different")


@FAST
@given(groups)
def test_the_forms_shown_in_a_cell_are_the_same_group(t: T.Term) -> None:
    want = orders(t)
    tidy = T.tidy(t)
    assert all(
        isomorphic(x, y) for x, y in zip(orders(tidy), want, strict=True)
    )
    assert T.tidy(tidy) == tidy
    short = T.invariant_factors(t)
    if short is not None:
        # each order divides the one before, and that is shorter than what it replaces
        integral, completed = orders(short)
        assert isomorphic(integral, want[0]) and not completed
        finite = [x for x in integral if x]
        assert all(x % y == 0 for x, y in itertools.pairwise(finite))
        assert len(T.render_plain(short, VOC)) < len(T.render_plain(tidy, VOC))


@FAST
@given(terms)
def test_render_then_parse_gives_the_term_back(t: T.Term) -> None:
    text = T.render_plain(t, VOC)  # the contract checks parse(text) == canon(t)
    assert T.parse(text, VOC) == T.canon(t)
    T.render_latex(t, VOC)  # total


@FAST
@given(terms)
def test_normal_form_is_idempotent_and_well_formed(t: T.Term) -> None:
    nf = T.normalize(t, VOC)  # the contracts check nf_ok and idempotence
    assert T.nf_ok(nf)
    if not nf.unknown:
        assert T.normalize(T.parse(T.nf_plain(nf), VOC), VOC) == nf


@FAST
@given(st.lists(terms, min_size=2, max_size=4), st.randoms())
def test_normal_form_ignores_the_order_of_summands(
    parts: list[T.Term], rnd: random.Random
) -> None:
    shuffled = list(parts)
    rnd.shuffle(shuffled)
    a = T.normalize(T.Sum(tuple(parts)), VOC)
    b = T.normalize(T.Sum(tuple(shuffled)), VOC)
    assert a == b


@FAST
@given(terms, terms)
def test_compare_is_reflexive_and_symmetric(a: T.Term, b: T.Term) -> None:
    na, nb = T.normalize(a, VOC), T.normalize(b, VOC)
    assert T.compare(na, na) == ("open" if na.unknown else "equal")
    assert T.compare(na, nb) == T.compare(nb, na)


@FAST
@given(known)
def test_fully_known_terms_are_concrete(t: T.Term) -> None:
    assert T.normalize(t, VOC).concrete


@FAST
@given(terms)
def test_completing_a_cell_value_is_completing_the_group(t: T.Term) -> None:
    done = T.complete(t)  # the contract checks that sums keep two parts
    assert T.normalize(done, VOC) == T.normalize(T.Compl(t), VOC)
    assert T.complete(done) == done  # completing twice changes nothing
    assert T.parse(T.render_plain(done, VOC), VOC) == T.canon(done)


@FAST
@given(known)
def test_completion_keeps_the_prime_powers(t: T.Term) -> None:
    a, c = T.normalize(t, VOC), T.normalize(T.Compl(t), VOC)
    assert c.concrete and c.zero == a.zero
    assert c.rank == 0 and not c.torsion  # nothing integral is left
    assert c.lrank == a.rank + a.lrank
    assert c.ltorsion == tuple(sorted(a.torsion + a.ltorsion))


@pytest.mark.parametrize(
    ("a", "b", "how"),
    [
        ("Z/3 . Z/8", "Z/24", "equal"),  # coprime orders: splits
        ("Z/2 . Z", "Z/2 + Z", "equal"),  # free quotient: splits
        ("Z . Z/2", "Z", "incomparable"),  # Z or Z + Z/2
        ("Z/2 . Z/2", "Z/4", "incomparable"),  # Z/4 or (Z/2)^2
        ("GW/1", "0", "equal"),
    ],
)
def test_extensions_split_only_when_they_must(a: str, b: str, how: str) -> None:
    na = T.normalize(T.parse(a, VOC), VOC)
    nb = T.normalize(T.parse(b, VOC), VOC)
    assert T.compare(na, nb) == how


@FAST
@given(st.integers(min_value=-5000, max_value=5000).filter(bool))
def test_prime_powers(n: int) -> None:
    T.prime_powers(n)  # the contracts check product, prime powers, coprimality


# ---- expressions ---------------------------------------------------------------------------

NAMES = sorted(KINDS["motivic_unstable"].vanishing_names)
leaf = st.one_of(st.sampled_from(NAMES), small.map(str))
exprs = st.recursive(
    leaf,
    lambda c: st.one_of(
        st.tuples(c, st.sampled_from(["+", "-", "*", "%"]), c).map(
            lambda x: f"({x[0]} {x[1]} {x[2]})"
        ),
        st.tuples(
            c, st.sampled_from(["<", "<=", "==", "!=", ">", ">="]), c
        ).map(lambda x: f"({x[0]} {x[1]} {x[2]})"),
        # a chain, the connectives, division by a constant
        st.tuples(c, c, c).map(lambda x: f"({x[0]} < {x[1]} <= {x[2]})"),
        # between conditions: `3 and 4` is 4 in Python, true here
        st.tuples(c, st.sampled_from(["and", "or"]), c).map(
            lambda x: f"({x[0]} != 0 {x[1]} {x[2]} != 0)"
        ),
        c.map(lambda x: f"(not {x})"),
        st.tuples(c, st.integers(1, 3)).map(lambda x: f"({x[0]} // {x[1]})"),
    ),
    max_leaves=6,
)


@FAST
@given(exprs, st.dictionaries(st.sampled_from(NAMES), small))
def test_compiled_expressions_mean_what_python_means(
    src: str, env: dict[str, int]
) -> None:
    f = compile_expr(src, frozenset(NAMES))  # the contract checks the names
    full = {n: env.get(n, 1) for n in NAMES}
    try:
        want = eval(src, {"__builtins__": {}}, full)
    except ZeroDivisionError:
        with pytest.raises(ExprError):
            f(full)
    else:
        assert f(full) == want


conditions = st.recursive(
    exprs,
    lambda c: st.one_of(
        st.tuples(c, st.sampled_from(["and", "or"]), c).map(
            lambda x: f"({x[0]} {x[1]} {x[2]})"
        ),
        c.map(lambda x: f"(not {x})"),
        st.tuples(exprs, exprs, exprs).map(
            lambda x: f"({x[0]} <= {x[1]} < {x[2]})"
        ),
    ),
    max_leaves=6,
)


@FAST
@given(
    conditions,
    st.permutations(NAMES),
    st.fixed_dictionaries(dict.fromkeys(NAMES, small)),
)
@example(
    "(((a % a) // 1) and (not m))", NAMES, dict.fromkeys(NAMES, 0) | {"m": 1}
)
def test_early_tests_never_drop_a_solution(
    src: str, params: list[str], env: dict[str, int]
) -> None:
    """The search over a family's parameters stops early only where the condition fails, in every order."""
    early = early_tests(src, params)
    stopped = any(
        not possible(early[i], {p: env[p] for p in params[: i + 1]})
        for i in range(len(params))
    )
    if stopped:
        with contextlib.suppress(ExprError):  # undefined, as 0 % 0: no solution
            assert not compile_expr(src, set(NAMES))(env)


def test_early_tests_decide_as_soon_as_they_can() -> None:
    early = early_tests("0 <= a <= b and c > 0", ["a", "b", "c"])
    assert [len(x) for x in early] == [1, 1, 1]


@given(st.sampled_from(["__import__('os')", "x.y", "f(1)", "[1]", "1.5"]))
def test_forbidden_syntax_is_refused(src: str) -> None:
    with pytest.raises(ExprError):
        compile_expr(src, frozenset(NAMES))


# ---- maps between kinds --------------------------------------------------------------------


def cells(
    kind: str,
) -> st.SearchStrategy[tuple[dict[str, int], dict[str, int]]]:
    k = KINDS[kind]
    size = small | st.just(INFTY) if kind in WITH_STABLE_ROW else small
    return st.tuples(
        st.fixed_dictionaries(dict.fromkeys(k.target, size)),
        st.fixed_dictionaries(dict.fromkeys(k.source, small)),
    ).filter(lambda ts: k.valid(*ts))


@pytest.mark.parametrize(("map_kind", "from_kind"), sorted(MAPS))
def test_transform_lands_in_the_target_kind(
    map_kind: str, from_kind: str
) -> None:
    to_kind = MAPS[(map_kind, from_kind)][0]

    @FAST
    @given(cells(from_kind))
    def run(ts: tuple[dict[str, int], dict[str, int]]) -> None:
        out = transform(map_kind, from_kind, to_kind, *ts)  # contracts check
        if (map_kind, from_kind) in SINGLE_GROUPS:
            return
        # between the groups of matrices: every map but the stable J starts at a finite size, the stable J at n = ∞
        stable = ts[0].get("n") == INFTY
        # one theory to another: the stable group goes to the stable group
        if map_kind in (
            "complex_betti",
            "c2_betti",
            "underlying",
            "fixed_points",
        ):
            stable = False
        # the fixed points of Sp(n) are U(n): no map to SU(n) in degree 1
        if (map_kind, from_kind) == ("fixed_points", "c2_sp"):
            stable = ts[1]["a"] - ts[1]["b"] == 1
        assert (out is not None) == (
            stable == (map_kind == "stable_j_homomorphism")
        )

    run()


# ---- the order of status and verification --------------------------------------------------


@given(
    st.sampled_from([STATUS_ORDER, VERIF_ORDER]).flatmap(
        lambda o: st.tuples(
            st.just(o), st.lists(st.sampled_from(o), min_size=1, max_size=5)
        )
    )
)
def test_weaker_is_never_stronger_than_a_premise(
    ov: tuple[list[str], list[str]],
) -> None:
    order, vals = ov
    w = weaker(order, *vals)  # the contract checks it
    assert w in vals
