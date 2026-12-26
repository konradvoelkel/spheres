"""The unstable E2 page in low degrees and the groups a last page allows."""

import json
from collections import Counter
from itertools import product
from pathlib import Path

import unstable_ext
import unstable_groups as ug
from atlas.loader import load_plain

ATLAS = Path(__file__).resolve().parent.parent / "data" / "atlas.yaml"
DATA = ATLAS.parent / "ext"
TOP = 20


def test_classes_that_never_die_are_the_stable_ones() -> None:
    found = Counter(
        (b.stem, b.filtration) for b in unstable_ext.bars(TOP) if b.dies is None
    )
    table = json.loads((DATA / "classical-2.json").read_text())
    stable = Counter((r[0], r[1]) for r in table["rows"])
    for t in range(1, TOP + 1):
        for f in range(1, t + 1):
            assert found[t - f, f] == stable[t - f, f], (t - f, f)


def test_low_groups_fit_on_e2() -> None:
    # Toda: |π_{n+s}(S^n)| at 2, where E2 has no differential to lose it
    found = unstable_ext.bars(12)
    exponents = {(2, 3): 1, (3, 3): 2, (5, 3): 3, (5, 7): 1, (5, 8): 1}
    for (n, s), e in exponents.items():
        total = sum(
            unstable_ext.dimension(found, n, s, f) for f in range(1, 13 - s)
        )
        assert total == e, (n, s)


def test_possible_groups() -> None:
    # π_3^s: a column of three
    column = {1: ["a"], 2: ["b"], 3: ["c"]}
    assert ug.possible(column, {"a": ["b"], "b": ["c"]}) == ({(3,)}, True)
    # one filtration apart and no h0: doubling is seen, so it is 0
    assert ug.possible({1: ["a"], 2: ["b"]}, {}) == ({(1, 1)}, True)
    # two apart: a hidden extension may be there
    assert ug.possible({1: ["a"], 3: ["b"]}, {}) == ({(1, 1), (2,)}, True)
    assert ug.possible({}, {}) == ({()}, True)


def test_possible_agrees_with_all_choices() -> None:
    page = {1: ["a", "b"], 2: ["c"], 3: ["d"], 5: ["e"]}
    h0 = {"a": ["c"], "c": ["d"]}
    # the order of the generators is e, d, c, a, b
    everything = {
        ug.Group((0, x, 2 | y, 4 | z, w)).partition()
        for x, y, z, w in product(range(2), range(2), range(4), range(4))
    }
    assert ug.possible(page, h0) == (everything, True)
    sampled, complete = ug.possible(page, h0, cap=1)
    assert not complete
    assert sampled <= everything


def test_an_open_differential_spoils_source_and_target(tmp_path: Path) -> None:
    chart = tmp_path / "chart.csv"
    chart.write_text(
        "name,n,stem,Adams filtration,h0target,nulldif\n"
        "a,5,20,3,b,\nb,5,20,4,,\nc,5,21,3,,d\nd,5,19,2,,\n"
    )
    cells, h0 = ug.read(chart)
    assert cells == {(5, 19): {2: ["d"]}}
    assert h0 == {"a": ["b"]}


# The last pages behind `unstable_last_page_groups_stems_36_45`, from Baer's
# E8_76.csv: filtration -> number of classes, and h0 as pairs of classes, each
# (filtration, index). The key is (n, stem).
TOWER_44 = ({4: 1, 5: 1, 6: 1}, [((4, 0), (5, 0)), ((5, 0), (6, 0))])
TOWER_43 = ({21: 1, 22: 1, 23: 1}, [((21, 0), (22, 0)), ((22, 0), (23, 0))])
type Class = tuple[int, int]
PAGES: dict[tuple[int, int], tuple[dict[int, int], list[tuple[Class, Class]]]]
PAGES = {
    (2, 40): ({8: 1, 9: 1}, []),
    (3, 39): ({7: 1, 8: 1}, []),
    (7, 37): ({6: 2, 7: 1}, []),
    (27, 36): ({6: 2, 7: 1}, []),
    (7, 45): ({8: 2, 9: 1}, []),
    (9, 36): ({5: 1, 6: 1}, []),
    (9, 44): ({6: 1, 7: 1, 8: 3}, [((6, 0), (7, 0))]),
    **{(n, 44): TOWER_44 for n in (15, 16, 17, 31, 32, 33)},
    **{(n, 43): TOWER_43 for n in (31, 32, 33, 34)},
    (22, 36): (
        {6: 2, 7: 1, 8: 1, 9: 1, 10: 1},
        [((f, 0), (f + 1, 0)) for f in range(6, 10)],
    ),
    (22, 37): (
        {5: 1, 6: 1, 7: 1},
        [((5, 0), (6, 0)), ((6, 0), (7, 0))],
    ),
    (23, 37): ({5: 1, 6: 2}, [((5, 0), (6, 1))]),
    (26, 36): (
        {6: 2, 7: 1, 8: 1},
        [((6, 0), (7, 0)), ((7, 0), (8, 0))],
    ),
    (29, 38): (
        {4: 1, 5: 2, 6: 2, 7: 1, 8: 1},
        [
            ((4, 0), (5, 1)),
            ((5, 0), (6, 0)),
            ((6, 0), (7, 0)),
            ((7, 0), (8, 0)),
        ],
    ),
    (30, 36): (
        {3: 1, 4: 1, 5: 1, 6: 2},
        [((f, 0), (f + 1, 0)) for f in range(3, 6)],
    ),
    (35, 44): (
        {4: 1, 5: 1, 6: 2, 7: 1},
        [((4, 0), (5, 0)), ((5, 0), (6, 1))],
    ),
    (38, 44): (
        {3: 1, 4: 2, 5: 2, 6: 2},
        [
            ((3, 0), (4, 0)),
            ((4, 0), (5, 0)),
            ((4, 1), (5, 1)),
            ((5, 0), (6, 0)),
            ((5, 1), (6, 1)),
        ],
    ),
}


def test_the_25_groups_are_the_only_ones_their_pages_allow() -> None:
    tables = {t["id"]: t for t in load_plain(ATLAS)["tables"]}
    seen = set()
    for c in tables["unstable_last_page_groups_stems_36_45"]["cells"]:
        n, i = c["target"]["n"], c["source"]["i"]
        dims, h0 = PAGES[n, i - n]
        seen.add((n, i - n))
        page = {f: [f"{f}.{j}" for j in range(d)] for f, d in dims.items()}
        doubling = {f"{f}.{a}": [f"{g}.{b}"] for (f, a), (g, b) in h0}
        groups, complete = ug.possible(page, doubling, cap=10**5)
        (group,) = groups
        assert complete
        found = Counter(group)
        plain = " + ".join(
            f"Z/{2**e}" if m == 1 else f"(Z/{2**e})^{m}"
            for e, m in sorted(found.items())
        )
        assert c["value"]["plain"] == plain, (n, i)
        assert sum(group) == sum(dims.values())
    assert seen == set(PAGES)
