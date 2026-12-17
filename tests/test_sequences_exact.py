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
from hypothesis import HealthCheck, event, example, given, settings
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
images = st.one_of(st.just([]), st.lists(factors, max_size=2).map(sorted))
LOC = {"2": AT2, "Q": {"kind": "rationalization"}}


def local(a: Atoms, mode: str | None) -> Atoms:
    """The group as the sequence reads it at its localization: at 2 its 2-part, rationalized one Q for every Z."""
    if mode == "2":
        return two_part(a)
    return [0] * rank(a) if mode == "Q" else a


def atoms_of(text: str, mode: str | None) -> Atoms:
    """The factors of a plain value the atlas printed (the same groups, whatever the form); a Q counts as a 0."""
    if mode == "Q":
        return [0] * T.normalize(T.parse(text, EMPTY), EMPTY).qrank
    return orders(T.parse(text, EMPTY))[0]


@st.composite
def chains(
    draw: Any,
    mode: str | None = None,
    rough: bool = True,
    torsion: bool = False,
) -> dict[str, Any]:
    """T triples' worth of groups G_0 … G_{3T-1} that make 0 → … → 0 exact, and what the atlas is given of them.

    The sequence is exact only for the triples j = jlo … jhi (`where`); the groups outside the places that exactness
    reads are junk, some values are free text (unknown to the sequence), and the zero beyond an end is a vanishing rule,
    outside the window, or a value."""
    triples = draw(st.integers(1, 4))
    size = 3 * triples
    imgs: list[Atoms] = [[]]
    for _ in range(size - 1):
        k = draw(images)
        imgs.append([q for q in k if q] if torsion or mode == "2" else k)
    imgs.append([])
    groups = [
        cyclic(imgs[k], imgs[k + 1], draw(st.booleans())) for k in range(size)
    ]
    jlo, jhi = -1, triples
    free: set[int] = set()
    rule = ""
    if rough:
        jlo = draw(st.integers(-1, triples - 1))
        jhi = draw(st.integers(jlo, triples))
        free = set(draw(st.lists(st.integers(0, size - 1), max_size=2)))
        rule = draw(st.sampled_from(["", "lo", "hi", "lo hi"]))
    given: dict[int, Atoms | None] = {}
    for k in range(-1, size + 1):
        genuine = groups[k] if 0 <= k < size else []
        inside = 3 * jlo <= k <= 3 * jhi + 4
        given[k] = genuine if inside else draw(images)
    return {
        "h": hide_index(draw, size),
        "triples": triples,
        "groups": groups,
        "jlo": jlo,
        "jhi": jhi,
        "free": free,
        "rule": rule.split(),
        "given": given,
        "mode": mode,
    }


def hide_index(draw: Any, size: int) -> int:
    """The hidden group, often one at an end of the chain."""
    return draw(
        st.one_of(
            st.integers(0, size - 1),
            st.sampled_from([0, 1, size - 2, size - 1]).map(
                lambda k: min(max(k, 0), size - 1)
            ),
        )
    )


def cells(k: int) -> tuple[int, int]:
    """(n, i) of the k-th group: the triples j = k // 3 are π_{j+2}(S^2) → π_{j+3}(S^3) → π_{j+4}(S^4), each cell its
    own, so that the sequence is nothing but the chain; the window is k = i - n in [-1, 4]."""
    j = k // 3
    return [(2, j + 2), (3, j + 3), (4, j + 4)][k % 3]


def known(ch: dict[str, Any], k: int) -> Atoms | None:
    """What the atlas knows of the k-th group (before localizing): None, a value, or a zero by a vanishing rule."""
    size = len(ch["groups"])
    if k in ch["free"]:
        return None
    if (k < 0 and "lo" in ch["rule"]) or (k >= size and "hi" in ch["rule"]):
        return []
    return ch["given"].get(k)


def exact(ch: dict[str, Any], k: int) -> bool:
    """Whether the place k is exact for the sequence: the places of the triples jlo … jhi."""
    return 3 * ch["jlo"] + 1 <= k <= 3 * ch["jhi"] + 3


def atlas_of(ch: dict[str, Any], hide: int | None) -> dict[str, Any]:
    """The fixture holding the sequence and the values, without the hidden group."""
    size = len(ch["groups"])
    d = with_sequence(
        {}, **({"localization": LOC[ch["mode"]]} if ch["mode"] else {})
    )
    vals = {}
    for k in range(-1, size + 1):
        g = known(ch, k) if k not in ch["free"] else None
        outside = (k < 0 and "lo" in ch["rule"]) or (
            k >= size and "hi" in ch["rule"]
        )
        if k == hide or outside:
            continue
        vals[cells(k)] = (
            "no group of ours" if k in ch["free"] else plain(g or [])
        )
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
    seq["where"] = f"j >= {ch['jlo']} and j <= {ch['jhi']}"
    seq["shift"] = {"j": 1}
    for t, (n, off) in zip(seq["terms"], ((2, 2), (3, 3), (4, 4)), strict=True):
        t["target"], t["source"] = {"n": str(n)}, {"i": f"j + {off}"}
    if ch["rule"]:
        disp = d["atlases"][1]["display"]
        rules = [d["rules"][0]]
        if "lo" in ch["rule"]:
            disp["k_min"] = 0
            rules.append(
                dict(rules[0], id="vanish-lo", atlas="cl", where="k < 0")
            )
        if "hi" in ch["rule"]:
            disp["k_max"] = ch["triples"] - 1
            rules.append(
                dict(
                    rules[0],
                    id="vanish-hi",
                    atlas="cl",
                    where=f"k > {ch['triples'] - 1}",
                )
            )
        for r in rules[1:]:
            r["base"] = {"id": "integral"}
        d["rules"] = rules
    return d


def zero(ch: dict[str, Any], k: int) -> bool:
    g = known(ch, k)
    return g is not None and local(g, ch["mode"]) == []


def forced(ch: dict[str, Any], h: int) -> bool:
    """Whether `Sequences.derived` has to give the hidden group h (§13.33): 0 between two zeros at an exact place; an
    isomorphism between two exact places that have a zero before and a zero after."""
    return (
        (exact(ch, h) and zero(ch, h - 1) and zero(ch, h + 1))
        or (
            exact(ch, h)
            and exact(ch, h + 1)
            and known(ch, h + 1) is not None
            and zero(ch, h - 1)
            and zero(ch, h + 2)
        )
        or (
            exact(ch, h - 1)
            and exact(ch, h)
            and known(ch, h - 1) is not None
            and zero(ch, h - 2)
            and zero(ch, h + 1)
        )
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


modes = st.sampled_from([None, None, "2", "Q"])
EXAMPLE: dict[str, Any] = {
    "h": 0,
    "triples": 2,
    "groups": [[], [], [2], [2], [], []],
    "jlo": -1,
    "jhi": 2,
    "free": set(),
    "rule": [],
    "given": {-1: [], 0: [], 1: [], 2: [2], 3: [2], 4: [], 5: [], 6: []},
    "mode": None,
}


@RUN
@example(
    # 0 → 0 → ℤ/2 → ℤ/2 → 0 → ? with the zero after the sixth group by a vanishing rule: the zero before it gives its value
    ch=dict(EXAMPLE, h=5, rule=["hi"])
)
@given(modes.flatmap(chains))
def test_what_is_forced_is_the_hidden_group(ch: dict[str, Any]) -> None:
    mode, h = ch["mode"], ch["h"]
    ch["free"].discard(h)
    got = pick(atlas_of(ch, h), *cells(h))
    want = forced(ch, h)
    event(f"forced={want}")
    assert (got is not None) == want
    if got is not None:
        assert isomorphic(
            atoms_of(got.plain, mode), local(ch["groups"][h], mode)
        )
        assert got.via == "ehp"


def holds(text: str, hidden: Atoms, mode: str | None) -> None:
    """The statement `says` made is true of the hidden group."""
    part = "2-primary " if mode == "2" else ""
    if m := re.fullmatch(rf"the {part}order is (\d+)", text):
        assert order(hidden) == int(m[1])
    elif m := re.fullmatch(rf"the {part}order divides (\d+)", text):
        assert (o := order(hidden)) is not None and int(m[1]) % o == 0
    elif m := re.fullmatch(r"the rank is at most (\d+)", text):
        assert rank(hidden) <= int(m[1])
    elif m := re.fullmatch(r"a subgroup of (.+)", text):
        big = atoms_of(m[1], mode)
        assert rank(hidden) <= rank(big)
        for q in (
            PRIMARY
        ):  # the torsion of a subgroup sits in the torsion of the group
            assert sum(x % q == 0 for x in hidden if x) <= sum(
                x % q == 0 for x in big if x
            )
    elif m := re.fullmatch(r"a quotient of (.+)", text):
        big = atoms_of(m[1], mode)
        assert rank(hidden) <= rank(big)
        for p in (2, 3):  # dim A/p does not grow in a quotient
            assert gens(hidden, p) <= gens(big, p)
    else:
        pytest.fail(text)


def run_is_finite(ch: dict[str, Any], h: int, step: int) -> bool:
    """§13.33: the order of the group at h is known when, on both sides, finite groups follow up to a zero, at exact places."""
    k = h + step
    while True:
        g = known(ch, k)
        if g is None or order(local(g, ch["mode"])) is None:
            return False
        if local(g, ch["mode"]) == []:
            return True
        if not exact(ch, k):
            return False
        k += step


@RUN
@given(modes.flatmap(chains))
def test_what_a_place_says_of_the_hidden_group_is_true(
    ch: dict[str, Any],
) -> None:
    mode, h = ch["mode"], ch["h"]
    ch[
        "free"
    ].clear()  # a cell of free text may be derived, and then it is known
    got = says(atlas_of(ch, h), *cells(h))
    hidden = local(ch["groups"][h], mode)
    if forced(ch, h) or not exact(ch, h):
        assert (
            got == []
        )  # it has a value, or the place is not one of the sequence's
        return
    assert len(got) <= 1
    for text in got:
        holds(text, hidden, mode)
    if (
        run_is_finite(ch, h, -1)
        and run_is_finite(ch, h, 1)
        and (known(ch, h - 1) is not None or known(ch, h + 1) is not None)
    ):
        part = "2-primary " if mode == "2" else ""
        assert got == [f"the {part}order is {order(hidden)}"]


@RUN
@example(
    # the run ℤ/2 → (ℤ/2)² has no zero in sight where the sequence is exact: it says nothing
    ch=dict(
        EXAMPLE,
        triples=2,
        groups=[[], [], [2], [2], [2, 2], [2]],
        jhi=0,
        given={-1: [], 0: [], 1: [], 2: [], 3: [2], 4: [2, 2], 5: [], 6: []},
    )
)
@given(modes.flatmap(chains))
def test_an_exact_sequence_is_never_objected_to(ch: dict[str, Any]) -> None:
    A = Atlas(atlas_of(ch, None))
    table = A.resolve(A.candidates())
    assert [m for _, m in A.exact_sequences().violations(table)] == []
    for k in range(len(ch["groups"])):
        a, b, c = (group(plain(ch["given"][j])) for j in (k - 1, k, k + 1))
        if all(exact(ch, x) or x < 0 or x > len(ch["groups"]) for x in (k,)):
            assert impossible(a, b, c) is None or not exact(ch, k)


@RUN
@given(st.data(), st.sampled_from([2, 3, 0]))
def test_a_group_too_big_for_its_run_is_an_error(data: Any, extra: int) -> None:
    """Add a summand to one group of an exact run: the ranks (extra = 0: ℤ) or, in a run of finite groups, the orders
    no longer cancel."""
    ch = data.draw(chains(rough=False, torsion=extra != 0))
    j = data.draw(st.integers(0, len(ch["groups"]) - 1))
    ch["groups"][j] = sorted([*ch["groups"][j], extra])
    ch["given"][j] = ch["groups"][j]
    A = Atlas(atlas_of(ch, None))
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
