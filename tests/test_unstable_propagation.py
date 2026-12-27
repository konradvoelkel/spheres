"""The groups of `unstable_groups_stems_33_50` that follow from Baer's last
pages by the rules of scripts/stems/unstable_propagation.py.

The fixture has the pages, the matrices and the steps that the program needed.
The steps are done again in their order, from the pages and the groups of the
atlas alone; so none can rest on itself. Not in the certificates, and only
named here: that the pages are Baer's, that they are the last ones (the program
excludes longer differentials, see there), and the groups in OTHERWISE.
"""

import json
import random
import re
from collections.abc import Iterable, Iterator
from functools import cache
from itertools import groupby, pairwise, product
from pathlib import Path
from typing import Any

import unstable_propagation as up
from atlas.loader import load_plain
from unstable_groups import Group

ROOT = Path(__file__).resolve().parent
FIXTURE = ROOT / "fixtures" / "unstable_propagation.json"
TABLE = "unstable_groups_stems_33_50"
# The cells of the table without a certificate, and what they rest on instead.
OTHERWISE: dict[up.Cell, str] = {
    (16, 34): "rule for J, by hand (research/unstable-groups-plan.md, 14)",
    (19, 35): "image of E from (18, 35), by hand; a second program agrees",
    (15, 36): "image of E from (14, 36), by hand; a second program agrees",
    (18, 37): "search over several cells at once",
    (22, 38): "rule for J, by hand (section 14)",
    (23, 38): "follows from (22, 38)",
    (24, 38): "follows from (22, 38)",
    (5, 39): "count of ranks, below",
    (21, 41): "one doubling is open here; search over all cells at once",
    (6, 43): "the bounds leave one group, each rank alone does not",
    (8, 43): "follows from (15, 36)",
    (9, 43): "count of ranks on S^9; also follows from (15, 36)",
    (27, 43): "search over several cells at once",
    (28, 43): "28_43_3 is permanent, by hand (section 15); E from (27, 43)",
    (29, 43): "E from (28, 43) is onto",
    (26, 45): "kernel and image of E into (27, 45), by hand",
    (9, 46): "rule for J, by hand (section 14)",
    (10, 47): "follows from (11, 47)",
    (11, 47): "rule for J, by hand (section 14)",
    (21, 47): "one doubling is open here; by hand (section 15)",
    (22, 49): "E from (21, 49) is an isomorphism, by the orders",
    (35, 49): "search over several cells at once",
    (6, 45): "section 17; two programs",
    (9, 41): "section 17; two programs",
    (23, 41): "section 17; two programs",
    (22, 43): "section 17; two programs",
    (23, 43): "section 17; two programs",
    (24, 43): "section 17; two programs",
    (30, 46): "section 17; two programs",
    (31, 49): "section 17; two programs",
    (20, 34): "section 17; two programs, from the exact order",
    (12, 37): "section 17; two programs, from the exact order",
    (24, 41): "section 17; two programs, from the exact order",
    (28, 42): "section 17; two programs, from the exact order",
    (31, 48): "section 17; two programs, from the exact order",
    (32, 48): "section 17; two programs, from the exact order",
    (32, 49): "section 17; two programs, from the exact order",
    (36, 50): "section 17; two programs, from the exact order",
    (5, 49): "section 17; a program, and by hand",
    (11, 46): "section 17; a program, and by hand",
    (21, 35): "section 17; a program, and by hand",
}


@cache
def data() -> dict[str, Any]:
    out: dict[str, Any] = json.loads(FIXTURE.read_text())
    return out


@cache
def tables() -> list[Any]:
    atlas = ROOT.parent / "data" / "atlas.yaml"
    return list(load_plain(atlas)["tables"])


def cells(part: str) -> dict[up.Cell, Any]:
    out = {}
    for name, value in data()[part].items():
        n, s = name.split(",")
        out[int(n), int(s)] = value
    return out


def groups(part: str) -> dict[up.Cell, up.Partition]:
    return {c: tuple(g) for c, g in cells(part).items()}


def matrices() -> list[up.Map]:
    return [
        up.Map(name, (*a,), (*b,), tuple(m)) for name, a, b, m in data()["maps"]
    ]


def places(m: up.Map) -> Iterator[tuple[up.Cell, up.Cell, int]]:
    """Source, target and shift that the name of a map stands for, with every
    sphere in the stable range named S^(s+2)."""
    (n, s, f), (k, t, _) = m.source, m.target
    if x := re.fullmatch(r"([EHP])\((\d+)\)", m.name):
        q = int(x[2])
        end = {
            "E": (q + 1, s),
            "H": (2 * q - 1, s - q + 1),
            "P": ((q - 1) // 2, s + (q - 1) // 2 - 1),
        }[x[1]]
        assert x[1] != "P" or q % 2 == 1
        yield up.stable((q, s)), up.stable(end), {"E": 0, "H": -1, "P": 2}[x[1]]
    elif x := re.fullmatch(r"(\d+)_(\d+)_(\d+)(?:_\d+)?∘", m.name):
        q, i, g = int(x[1]), int(x[2]), int(x[3])
        yield up.stable((q + i, s)), up.stable((q, i + s)), g
    elif x := re.fullmatch(r"∘(\d+)_(\d+)\[\d+\] stable", m.name):
        # any sphere on which z is a suspension
        i, g = int(x[1]), int(x[2])
        assert t == s + i
        q = n if n < s + 2 else k
        assert q + s >= i + 3
        yield up.stable((q, s)), up.stable((q, t)), g
    else:
        x = re.fullmatch(r"∘(\d+)_(\d+)_(\d+)\[\d+\]", m.name)
        assert x, m.name
        q, i, g = int(x[1]) - s, int(x[2]), int(x[3])
        yield up.stable((q, s)), up.stable((q, s + i)), g
    assert f >= 0


def test_the_maps_are_of_the_allowed_kinds() -> None:
    for m in matrices():
        ((a, b, shift),) = places(m)
        assert (up.cell(m.source), up.cell(m.target)) == (a, b), m
        assert m.target[2] - m.source[2] == shift, m
        assert any(m.matrix), m


def test_the_given_groups_are_in_the_atlas() -> None:
    atlas = up.atlas_groups(tables(), derived=False)
    assert groups("given").items() <= atlas.items()
    assert not groups("given").keys() & groups("groups").keys()


def test_the_stable_doubles_are_published() -> None:
    chart = json.loads((ROOT.parent / "data" / up.STABLE_CHART).read_text())
    published = up.hidden_doubles(chart)
    for c, places in cells("doubles").items():
        assert published[c] == tuple(places)


def fresh() -> dict[up.Cell, up.State]:
    given = groups("given")
    out = {}
    for c, page in cells("cells").items():
        rows = {f: (d, tuple(h) if h else (0,) * d) for f, d, h in page}
        out[c] = up.State(rows, up.known_ranks(c, rows, given), name=c)
    for c, (start, end) in cells("doubles").items():
        up.double(out[c], start, end)
    return out


@cache
def replayed() -> dict[up.Cell, up.State]:
    """Do the steps; those of one round use what is known before it."""
    states, maps = fresh(), matrices()
    splittings = {
        r: [(n, s) for _, n, s in rows]
        for r, rows in groupby(data()["splittings"], lambda x: x[0])
    }
    ruled = {
        r: [(n, s) for _, n, s in rows]
        for r, rows in groupby(data()["orders_in_j"], lambda x: x[0])
    }
    steps = {
        r: list(rows) for r, rows in groupby(data()["steps"], lambda x: x[0])
    }
    changed = set(states)
    for r in range(1, max([*steps, *splittings, *ruled]) + 1):
        for c in changed:
            states[c].close()
        for c in splittings.get(r, ()):
            assert c[0] in (2, 4, 8)
            parts = [states[p].group() for p in up.summands(c)]
            g = tuple(x for p in parts if p is not None for x in p)
            assert None not in parts
            assert sum(g) == states[c].total
            states[c].learn(up.ranks_of(g), ())
            states[c].close()
        for c in ruled.get(r, ()):
            (g,) = up.with_order_in_j(states[c], up.ORDER_IN_J[c])
            states[c].learn(up.ranks_of(g), ())
            states[c].close()
        found = []
        for _, way, path, kind, j, f, bound in steps.get(r, ()):
            step = up.Step(r, way, tuple(path), (kind, j, f, bound))
            assert way in ("<", ">")
            assert kind in ("K", "D")
            chain = [maps[i] for i in path]
            matrix = chain[0].matrix
            for a, b in pairwise(chain):
                assert a.target == b.source
                matrix = tuple(up.times(b.matrix, v) for v in matrix)
            ends = chain[0].source, chain[-1].target
            assert ends[0][2] == f
            found += [
                x
                for x in up.moves(
                    states, step.path, *ends, matrix, r, [step.key]
                )
                if x.step.way == way
            ]
        changed = {x.cell for x in found}
        for x in found:
            state = states[x.cell]
            (state.put if x.step.way == ">" else state.cut)(x.key, x.space)
    for c in changed:
        states[c].close()
    return states


def test_page_and_certificate_leave_one_group() -> None:
    states = replayed()
    expected = groups("groups")
    special = up.KERNEL_CASE[0]
    for c, g in expected.items():
        if c != special:
            assert states[c].group() == g, c
    if special in expected:
        found = up.by_kernel(states, matrices(), groups("given"))
        assert found == expected[special]


def test_the_atlas_has_these_groups() -> None:
    expected = groups("groups")
    assert len(expected) == 464
    assert expected.items() <= up.atlas_groups(tables(), derived=True).items()
    table = next(t for t in tables() if t["id"] == TABLE)
    there = {c for c, _ in up.two_primary(table)}
    assert there - expected.keys() == OTHERWISE.keys()


# ------------------------------------------------------- are the rules right?


def classes(group: Group, level: list[int], j: int) -> dict[up.Key, set[int]]:
    """K and D by going through all elements. Generator e_i has filtration
    level[i], and the levels fall."""
    out: dict[up.Key, set[int]] = {}
    low = min(level)

    def leading(x: int) -> tuple[int, int]:
        if not x:
            return up.NEVER, 0
        f = min(level[i] for i in range(len(level)) if x >> i & 1)
        first = level.index(f)
        width = level.count(f)
        return f, x >> first & ((1 << width) - 1)

    for x in range(1 << len(level)):
        y = x
        for _ in range(j):
            y = group.double(y)
        f, v = leading(x)
        g, w = leading(y)
        for bound in {*level, up.NEVER}:
            if x and f < bound <= g:
                out.setdefault(("K", j, f, bound), set()).add(v)
        for h in set(level):
            if y and h <= f and h < g:
                out.setdefault(("D", j, g, h), set()).add(w)
    assert low >= 0
    return out


def example(rng: random.Random) -> tuple[Group, list[int]]:
    """A random group with a filtration, 2 F^f ⊂ F^(f+1)."""
    size = rng.randint(2, 7)
    level = sorted((rng.randint(1, 7) for _ in range(size)), reverse=True)
    twice = []
    for f in level:
        deep = sum(g > f for g in level)
        twice.append(
            rng.getrandbits(deep) if deep and rng.random() < 0.8 else 0
        )
    return Group(tuple(twice)), level


def bits(space: Iterable[int]) -> int:
    return sum(1 << x for x in {0, *space})


def state_of(group: Group, level: list[int], ranks: dict[int, int]) -> up.State:
    rows = {}
    for f in set(level):
        width, first = level.count(f), level.index(f)
        h0 = [0] * width
        if f + 1 in level:
            start, wide = level.index(f + 1), level.count(f + 1)
            h0 = [
                group.twice[first + i] >> start & ((1 << wide) - 1)
                for i in range(width)
            ]
        rows[f] = width, tuple(h0)
    return up.State(rows, ranks)


def test_the_bounds_hold_in_random_groups() -> None:
    rng = random.Random(1)
    settled = 0
    for trial in range(150):
        group, level = example(rng)
        partition = group.partition()
        ranks = up.ranks_of(partition) if trial % 3 == 0 else {}
        state = state_of(group, level, ranks)
        true: dict[up.Key, set[int]] = {}
        for j in range(1, state.top + 1):
            true |= classes(group, level, j)
        state.close()
        # as if maps brought some of the true bounds
        for _ in range(4):
            key = rng.choice(sorted(state.low))
            space = bits(true.get(key, ()))
            if rng.random() < 0.5:
                state.put(key, space)
            else:
                state.cut(key, space)
            state.close()
        for key in state.low:
            space = bits(true.get(key, ()))
            assert not state.low[key] & ~space, (group.twice, level, key)
            assert not space & ~state.high[key], (group.twice, level, key)
        if (found := state.group()) is not None:
            settled += 1
            assert found == partition
    assert settled > 40


def test_doubling_onto_a_quotient() -> None:
    # all extensions of the quotient (4,2,1) by (Z/2)^2, none contradicts
    assert up.doubles_onto((4, 2, 1, 1, 1), (4, 3, 1, 1, 1, 1))
    assert not up.doubles_onto((4, 2, 1, 1, 1), (4, 4, 1, 1, 1))
    assert up.doubles_onto((1,), (2,))
    assert not up.doubles_onto((1,), (3,))


# --------------------------------------------------------- images of J under P


def test_images_of_j_in_the_known_groups() -> None:
    """Where the theorem says so, P is injective on the image of J: compare the
    order of im P, from the exact sequences and the orders for s ≤ 32."""
    order = {
        c: sum(g)
        for c, g in up.atlas_groups(tables(), derived=False).items()
        if c[1] <= 32
    }
    compared = 0
    for n in range(4, 30, 2):
        image = 0  # log2 |im P| in (n, t), by exactness from t to t + 1
        for t in range(n, 33):
            s = t - n + 1
            hopf = 0 if s == 1 else order[up.stable((2 * n + 1, s - 1))] - image
            image = order[n, t] - (order[up.stable((n + 1, t))] - hopf)
            assert image >= 0, (n, t)
            if s % 4 == 3 and up.image_of_j_survives(n, s):
                m = (s + 1) // 4
                assert image >= 3 + (m & -m).bit_length() - 1, (n, s)
                compared += 1
    assert compared > 20


# --------------------------------------------------- the count of ranks (S^5)

# log2 of the order of E²π_{s+3}(S^3) in π_{s+5}(S^5), argued by hand
IMAGE_OF_S3 = {38: 0, 39: 0, 47: 1}


def test_ranks_of_the_five_sphere() -> None:
    """Ω²S^5{2} = Ω²S^3<3> × W (Cohen; Amelotte, arXiv 1707.04185, p. 1), W the
    fibre of S^3 → Ω²S^5. So for t(s) = rank π_{s+5}(S^5) + log2 |E²π_{s+3}(S^3)|

        t(s) + t(s+1) = |π_{s+5}(S^3)| + |π_{s+3}(S^3)| + |π_{s+6}(S^5)|

    in log2 of the orders, with t(1) = 2.
    """
    order = {n: dict(enumerate(row, 1)) for n, row in cells_of_orders()}
    t = {1: 2}
    for s in range(1, 47):
        t[s + 1] = order[3][s + 2] + order[3][s] + order[5][s + 1] - t[s]
    assert [t[s] for s in range(34, 48)] == [
        6, 6, 4, 4, 4, 4, 6, 9, 11, 9, 6, 4, 5, 5,
    ]  # fmt: skip
    known = groups("given") | groups("groups")
    for s in range(1, 48):
        if (5, s) in known:
            image = t[s] - len(known[5, s])
            assert 0 <= image <= min(order[3][s], order[5][s]), s
    found = {}
    for s, image in IMAGE_OF_S3.items():
        size, rank = order[5][s], t[s] - image
        (found[5, s],) = {
            tuple(sorted(p, reverse=True))
            for p in product(range(1, size + 1), repeat=rank)
            if sum(p) == size
        }
    assert found == {
        (5, 38): (1, 1, 1, 1),
        (5, 39): (1, 1, 1, 1),
        (5, 47): (2, 1, 1, 1),
    }


def cells_of_orders() -> list[tuple[int, list[int]]]:
    return [(int(n), row) for n, row in data()["orders"].items()]
