"""Exact sequences (SPEC §13.33) against sequences that are exact by construction.

Draw the images K_1 … K_{L-1} of a long exact sequence 0 → G_1 → … → G_L → 0 of finitely generated abelian groups
(K_0 = K_L = 0) and let G_j be an extension of K_j by K_{j-1}: split, or, where it exists, the cyclic one (ℤ/p^(a+b)
with sub ℤ/p^a and quotient ℤ/p^b, or ℤ with sub ℤ and quotient ℤ/n). Then every place of the sequence is exact. The
groups go into the cells of James's sequence of the test fixture; the atlas is asked what it derives, says and objects to,
and the answers are compared with the groups that were drawn. Groups are lists of cyclic factors (0 is ℤ, q is ℤ/q)
and isomorphism is decided by `isomorphic` of test_contracts, not by the code under test.
"""

from __future__ import annotations

import math
import re
from typing import Any

import pytest
from atlas import terms as T
from atlas.kinds import cell_key
from atlas.model import Atlas
from atlas.sequences import impossible
from hypothesis import HealthCheck, event, given, settings
from hypothesis import strategies as st
from test_contracts import isomorphic, orders
from test_sequences import AT2, group, with_sequence

EMPTY = T.Vocabulary({}, {})
PRIMARY = [2, 4, 8, 3]  # the factors `isomorphic` can tell apart
RUN = settings(
    max_examples=80,
    deadline=None,
    suppress_health_check=[HealthCheck.too_slow, HealthCheck.filter_too_much],
)

Atoms = list[int]


def plain(atoms: Atoms) -> str:
    return " + ".join("Z" if q == 0 else f"Z/{q}" for q in atoms) or "0"


def atoms_of(text: str) -> Atoms:
    """The factors of a plain value the atlas printed (the same groups, whatever the form)."""
    return orders(T.parse(text, EMPTY))[0]


def rank(a: Atoms) -> int:
    return a.count(0)


def order(a: Atoms) -> int | None:
    return None if rank(a) else math.prod(a)


def two_part(a: Atoms) -> Atoms:
    return [q for q in a if q and q % 2 == 0]


def cyclic(sub: Atoms, quot: Atoms, merge: bool) -> Atoms:
    """An extension of `quot` by `sub`: split, or the cyclic one on the first factors where there is one."""
    if merge and sub and quot:
        x, y = sub[0], quot[0]
        if x and y and x * y in (4, 8) and x % 2 == 0 and y % 2 == 0:
            return [x * y, *sub[1:], *quot[1:]]
        if x == 0 and y:
            return [0, *sub[1:], *quot[1:]]
    return [*sub, *quot]


factors = st.sampled_from([0, 2, 2, 4, 8, 3])
images = st.lists(factors, max_size=2).map(sorted)


@st.composite
def chains(draw: Any, torsion: bool = False) -> dict[str, Any]:
    """The groups G_0 … G_{3T-1} of T triples as lists of factors, and whether the zero before them is a vanishing rule."""
    triples = draw(st.integers(1, 4))
    size = 3 * triples
    imgs: list[Atoms] = [[]]
    for _ in range(size - 1):
        k = draw(images)
        imgs.append([q for q in k if q] if torsion else k)
    imgs.append([])
    merge = [draw(st.booleans()) for _ in range(size)]
    return {
        "triples": triples,
        "groups": [cyclic(imgs[k], imgs[k + 1], merge[k]) for k in range(size)],
        "rule": draw(
            st.booleans()
        ),  # the zero before the first group is a vanishing rule, outside the window
    }


def cells(k: int) -> tuple[int, int]:
    """(n, i) of the k-th group: the triples j = k // 3 are π_{j+2}(S^2) → π_{j+3}(S^3) → π_{j+4}(S^4), each cell its
    own, so that the sequence is nothing but the chain; j runs through the window of k = i - n."""
    j = k // 3
    return [(2, j + 2), (3, j + 3), (4, j + 4)][k % 3]


def atlas_of(
    ch: dict[str, Any], hide: int | None, loc: dict[str, Any] | None = None
) -> dict[str, Any]:
    """The fixture holding the chain, flanked by the zeros of 0 → … → 0, except the hidden group."""
    size = len(ch["groups"])
    vals: dict[tuple[int, int], str] = {}
    for k in range(-1 if not ch["rule"] else 0, size + 1):
        if k != hide:
            vals[cells(k)] = plain(ch["groups"][k] if 0 <= k < size else [])
    d = with_sequence({}, **({"localization": loc} if loc else {}))
    d["tables"][0]["cells"] = [
        {
            "target": {"n": n},
            "source": {"i": i},
            "value": {"latex": v.replace("Z", "\\mathbb{Z}"), "plain": v},
        }
        for (n, i), v in vals.items()
    ]
    seq = d["sequences"][0]
    seq["params"] = ["j"]
    seq["where"] = f"j >= -1 and j <= {ch['triples']}"
    seq["shift"] = {"j": 1}
    for t, (n, off) in zip(seq["terms"], ((2, 2), (3, 3), (4, 4)), strict=True):
        t["target"], t["source"] = {"n": str(n)}, {"i": f"j + {off}"}
    if ch["rule"]:
        d["atlases"][1]["display"]["k_min"] = 0
        rule = dict(d["rules"][0], id="vanish-cl", atlas="cl", where="k < 0")
        rule["base"] = {"id": "integral"}
        d["rules"] = [*d.get("rules", []), rule]
    return d


def flanked(ch: dict[str, Any], k: int, f: Any = lambda a: a) -> Atoms:
    """The k-th group, a zero beyond the ends."""
    return f(ch["groups"][k]) if 0 <= k < len(ch["groups"]) else []


def forced(ch: dict[str, Any], h: int, f: Any = lambda a: a) -> bool:
    """Whether `Sequences.derived` has to give the hidden group h: the neighbours that §13.33 reads are the zeros
    (0 between two zeros; an isomorphism between two zeros)."""

    def z(k: int) -> bool:
        return flanked(ch, k, f) == []

    return (
        (z(h - 1) and z(h + 1))
        or (z(h - 1) and z(h + 2))
        or (z(h - 2) and z(h + 1))
    )


def pick(d: dict[str, Any], n: int, i: int) -> Any:
    A = Atlas(d)
    slot = A.resolve(A.candidates()).get(
        ("cl", cell_key({"n": n}, {"i": i}), "sections")
    )
    return slot["cands"][slot["pick"]["integral"]] if slot else None


def says(d: dict[str, Any], n: int, i: int) -> list[str]:
    A = Atlas(d)
    table = A.resolve(A.candidates())
    key = cell_key({"n": n}, {"i": i})
    return [
        x["text"] for _, k, x in A.exact_sequences().says(table) if k == key
    ]


def hideable(ch: dict[str, Any]) -> st.SearchStrategy[int]:
    return st.integers(0, len(ch["groups"]) - 1)


@RUN
@given(st.data(), st.booleans())
def test_what_is_forced_is_the_hidden_group(data: Any, localized: bool) -> None:
    ch = data.draw(chains(torsion=localized))
    h = data.draw(hideable(ch))
    f = two_part if localized else (lambda a: a)
    d = atlas_of(ch, h, AT2 if localized else None)
    got = pick(d, *cells(h))
    want = forced(ch, h, f)
    event(f"forced={want}")
    assert (got is not None) == want
    if got is not None:
        assert isomorphic(atoms_of(got.plain), f(ch["groups"][h]))
        assert got.via == "ehp"


def holds(text: str, hidden: Atoms) -> None:
    """The statement `says` made is true of the hidden group."""
    if m := re.fullmatch(r"the (?:2-primary )?order is (\d+)", text):
        assert order(hidden) == int(m[1])
    elif m := re.fullmatch(r"the (?:2-primary )?order divides (\d+)", text):
        assert (o := order(hidden)) is not None and int(m[1]) % o == 0
    elif m := re.fullmatch(r"the rank is at most (\d+)", text):
        assert rank(hidden) <= int(m[1])
    elif m := re.fullmatch(r"a subgroup of (.+)", text):
        big = atoms_of(m[1])
        assert rank(hidden) <= rank(big)
        for q in (
            PRIMARY
        ):  # the torsion of a subgroup sits in the torsion of the group
            assert sum(x % q == 0 for x in hidden if x) <= sum(
                x % q == 0 for x in big if x
            )
    elif m := re.fullmatch(r"a quotient of (.+)", text):
        big = atoms_of(m[1])
        assert rank(hidden) <= rank(big)
        for p in (2, 3):  # dim A/p does not grow in a quotient
            assert sum(x % p == 0 for x in hidden) <= sum(
                x % p == 0 for x in big
            )
    else:
        pytest.fail(text)


def run(ch: dict[str, Any], h: int, step: int) -> list[Atoms]:
    """The groups from h (not itself) to the next zero, in a direction."""
    out, k = [], h + step
    while flanked(ch, k):
        out.append(flanked(ch, k))
        k += step
    return out


@RUN
@given(st.data())
def test_what_a_place_says_of_the_hidden_group_is_true(data: Any) -> None:
    ch = data.draw(chains())
    h = data.draw(hideable(ch))
    d = atlas_of(ch, h)
    n, i = cells(h)
    got = says(d, n, i)
    if forced(ch, h):
        assert got == []  # it has a value
        return
    assert len(got) <= 1
    for text in got:
        holds(text, ch["groups"][h])
    # all the groups between the hidden one and the zeros on both sides are finite: the order is known
    if all(order(g) is not None for g in run(ch, h, -1) + run(ch, h, 1)):
        assert got == [f"the order is {order(ch['groups'][h])}"]


@RUN
@given(st.data(), st.booleans())
def test_an_exact_sequence_is_never_objected_to(
    data: Any, localized: bool
) -> None:
    ch = data.draw(chains(torsion=localized))
    d = atlas_of(ch, None, AT2 if localized else None)
    A = Atlas(d)
    table = A.resolve(A.candidates())
    assert [m for _, m in A.exact_sequences().violations(table)] == []
    g = ch["groups"]
    for k in range(len(g)):
        a, b, c = (group(plain(flanked(ch, j))) for j in (k - 1, k, k + 1))
        assert impossible(a, b, c) is None


@RUN
@given(st.data(), st.sampled_from([2, 3, 0]))
def test_a_group_too_big_for_its_run_is_an_error(data: Any, extra: int) -> None:
    """Add a summand to one group of an exact run: the ranks (extra = 0: ℤ) or, in a run of finite groups, the orders
    no longer cancel."""
    ch = data.draw(chains(torsion=extra != 0))
    j = data.draw(hideable(ch))
    ch["groups"][j] = sorted([*ch["groups"][j], extra])
    d = atlas_of(ch, None)
    A = Atlas(d)
    table = A.resolve(A.candidates())
    msgs = [m for _, m in A.exact_sequences().violations(table)]
    want = "ranks" if extra == 0 else "orders"
    assert any(f"the {want} do not cancel" in m for m in msgs), msgs


def gens(a: Atoms, p: int) -> int:
    """dim A/pA."""
    return sum(q == 0 or q % p == 0 for q in a)


@RUN
@given(
    st.lists(factors, max_size=3),
    st.lists(factors, max_size=3),
    st.sampled_from([0, 2, 3]),
)
def test_more_generators_than_the_neighbours_have_is_impossible(
    a: Atoms, c: Atoms, extra: int
) -> None:
    """B with a factor more than A and C together have of ℤ (the rank) or of dim ·/p: no exact sequence A → B → C."""
    more = (
        rank(a) + rank(c) + 1
        if extra == 0
        else gens(a, extra) + gens(c, extra) + 1
    )
    assert (
        impossible(
            group(plain(a)), group(plain([extra] * more)), group(plain(c))
        )
        is not None
    )
