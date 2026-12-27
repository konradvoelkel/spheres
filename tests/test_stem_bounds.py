"""The bounds of `scripts/tables/ext_bounds.py` (research/stem-bounds.md) against the large table. The program itself needs published
data that are not in the repository; its blind tests run with it."""

from __future__ import annotations

import csv
import gzip
import itertools
import json
from pathlib import Path
from random import Random

import pytest
import yaml
from ext_published_ranges import (
    STATED,
    TMF_TORSION,
    Seen,
    Table,
    adams_summand,
    direct,
    hidden,
    image_of_j,
    ranges,
)

EXT = Path(__file__).resolve().parent.parent / "data" / "ext"


def test_the_bounds_continue_the_large_table() -> None:
    large = json.loads((EXT / "large-2.json").read_text(encoding="utf-8"))
    after_d2 = {r[0]: r[2] for r in large["rows"]}
    rows = json.loads((EXT / "stem-bounds-2.json").read_text(encoding="utf-8"))[
        "rows"
    ]
    assert [r[0] for r in rows] == list(
        range(91, large["complete_to_stem"]["classical"])
    )
    for stem, e3, bound, with_tmf in rows:
        assert e3 == after_d2[stem]
        assert 0 < with_tmf < bound <= e3


def test_the_bounds_leave_room_for_the_image_of_j() -> None:
    """In stem 8k + 7 the image of J alone has 2-primary order 2^(4 + v_2(k + 1))."""
    rows = json.loads((EXT / "stem-bounds-2.json").read_text(encoding="utf-8"))[
        "rows"
    ]
    for stem, _, _, bound in rows:
        if stem % 8 == 7:
            k = (stem + 1) // 8
            assert bound >= 4 + (k & -k).bit_length() - 1


def test_what_single_differentials_carry() -> None:
    """The page and research/stem-bounds.md §5 name the differentials behind these bounds: a change needs a change there."""
    doc = json.loads((EXT / "stem-bounds-2.json").read_text(encoding="utf-8"))
    bound = {r[0]: r[2] for r in doc["rows"]}
    assert [bound[n] for n in (94, 95, 110, 111)] == [17, 29, 23, 31]
    assert [bound[n] for n in (108, 109, 112, 116, 117)] == [12, 13, 23, 25, 22]
    assert {
        n: bound[n]
        for n in [*range(120, 128), *range(130, 135), *range(139, 151)]
        if n not in (122, 145, 146)
    } == {
        120: 25, 121: 24, 123: 33, 124: 28, 125: 29, 126: 42, 127: 56, 130: 42, 131: 40, 132: 43, 133: 46, 134: 49,
        139: 40, 140: 45, 141: 56, 142: 55, 143: 65, 144: 55, 147: 49, 148: 52, 149: 59, 150: 58,
    }  # fmt: skip
    assert {n: bound[n] for n in [*range(152, 167), 171, 172, 174, 175, 176, 177]} == {
        152: 45, 153: 40, 154: 43, 155: 49, 156: 56, 157: 70, 158: 70, 159: 73, 160: 66, 161: 61, 162: 57, 163: 60,
        164: 62, 165: 72, 166: 81, 171: 74, 172: 79, 174: 89, 175: 85, 176: 73, 177: 66,
    }  # fmt: skip
    assert any("algnov-180" in s for s in doc["sources"])
    # the page: "by at most a factor 2^7"
    assert max(r[2] - r[3] for r in doc["rows"]) == 7


def test_the_published_ranges() -> None:
    """`scripts/tables/ext_published_ranges.py`: inside the bounds, and exact where the atlas has entries that say so."""
    doc = json.loads(
        (EXT / "stem-ranges-lwx-2.json").read_text(encoding="utf-8")
    )
    bounds = json.loads(
        (EXT / "stem-bounds-2.json").read_text(encoding="utf-8")
    )
    bound = {r[0]: r[3] for r in bounds["rows"]}
    assert [r[0] for r in doc["rows"]] == list(range(91, 174))
    assert all(0 <= low <= high <= bound[n] for n, low, high in doc["rows"])
    exact = {n: low for n, low, high in doc["rows"] if low == high}
    with gzip.open(EXT / "motivic-c-large.csv.gz", "rt") as f:
        top = max(
            int(r["stem"]) + int(r["filtration"])
            for r in csv.DictReader(f)
            if not r["tau_torsion"] and 0 < int(r["stem"]) <= 174
        )
    assert top <= 261  # the last stem + filtration of the data set
    assert exact == {
        91: 5, 92: 5, 93: 8, 94: 7, 95: 16, 96: 10, 97: 7, 98: 6, 101: 7, 102: 9, 105: 6, 108: 3, 109: 6, 110: 12,
    }  # fmt: skip
    ends = {n: (low, high) for n, low, high in doc["rows"]}
    # narrower by research/stems-push.md, section 18
    assert {n: ends[n] for n in (112, 113, 116, 119, 120, 121, 127, 128)} == {
        112: (7, 9), 113: (7, 8), 116: (8, 9), 119: (8, 14), 120: (4, 7), 121: (7, 9), 127: (18, 24), 128: (10, 20),
    }  # fmt: skip
    # and by section 22
    assert {n: ends[n] for n in (114, 115, 124, 125, 126)} == {114: (6, 8), 115: (12, 13), 124: (6, 7), 125: (2, 4), 126: (5, 8)}  # fmt: skip
    # lower ends that need the targets below the stem counted once (research/stem-bounds.md, section 6)
    assert {n: ends[n][0] for n in (100, 107, 117, 129, 130, 132, 134, 135, 140, 141, 146, 147, 149, 152, 154, 157)} == {
        100: 6, 107: 7, 117: 5, 129: 14, 130: 9, 132: 4, 134: 9, 135: 14, 140: 3, 141: 6, 146: 8, 147: 8, 149: 3, 152: 8,
        154: 3, 157: 2,
    }  # fmt: skip
    # products of eta_7 and theta_6 with permanent cycles, same section: these ends were 0, 0, 1, 0, 0 without them
    assert {n: ends[n][0] for n in (165, 166, 168, 172, 173)} == {
        165: 1,
        166: 1,
        168: 3,
        172: 1,
        173: 1,
    }
    # the entries that state only an order agree with the count
    atlas = yaml.safe_load(
        (EXT.parent / "atlas.yaml").read_text(encoding="utf-8")
    )
    stated = {
        e["source"]["k"]: e["value"]["bounds"]["order"]
        for e in atlas["entries"]
        if e["id"].endswith("_two_primary_order")
    }
    assert set(stated) == {95, 96, 98, 101, 105, 108}
    for n, o in stated.items():
        assert o == {"p": 2, "log_min": exact[n], "log_max": exact[n]}


def test_the_lower_ends_from_j_and_tmf() -> None:
    """The order of the summand of Adams times the part of tmf below a stem never exceeds the known order (research/stem-bounds.md, section 6)."""
    known = json.loads(
        (
            EXT.parent.parent / "tests/fixtures/two_primary_orders_1_90.json"
        ).read_text()
    )
    exact = 0
    for stem, order in known.items():
        if int(stem) >= 7:
            assert direct(int(stem)) <= order
            exact += direct(int(stem)) == order
    assert exact == 20
    assert [adams_summand(n) for n in (7, 8, 9, 10, 11, 15, 63)] == [
        4, 1, 2, 1, 3, 5, 7,
    ]  # fmt: skip
    assert set(TMF_TORSION) <= set(range(6, 165))
    assert all(n % 24 != 3 for n in TMF_TORSION)
    doc = json.loads(
        (EXT / "stem-ranges-lwx-2.json").read_text(encoding="utf-8")
    )
    assert doc["j_and_tmf"] == [[n, direct(n)] for n in range(91, 177)]
    low = {n: a for n, a, _ in doc["rows"]}
    assert all(low[n] >= max(direct(n), STATED.get(n, 0)) for n in low)


def row(
    stem: int, s: int, level: int, diff: str, base: str = "0"
) -> dict[str, str]:
    return {
        "stem": str(stem), "s": str(s), "level": str(level), "diff": diff, "base": base,
    }  # fmt: skip


def test_the_count_of_a_range() -> None:
    """Made-up tables: an undetermined class can hit one class; not one that tmf or the image of J sees; and one of them must die."""
    null = "[NULL]"
    table = [
        row(20, 9, 9000, null),
        row(20, 12, 9000, null),
        row(21, 5, 9997, null),
    ]
    assert ranges(table)[20] == (1, 2)
    assert ranges(table)[21] == (0, 1)
    both = Seen({(20, 9): 1, (20, 12): 1}, j=False)
    assert ranges(table, seen=both)[20] == (2, 2)
    # nothing left to hit: the class of stem 21 is permanent
    assert ranges(table, seen=both)[21] == (1, 1)
    assert ranges(table, seen=Seen({(20, 9): 1}, j=False))[20] == (1, 2)
    # recorded as hit on page 4, without a source: the undetermined class of stem 21 dies on it
    lost = [*table, row(20, 9, 4, null, "1")]
    assert ranges(lost)[20] == (2, 2)
    assert ranges(lost)[21] == (0, 0)
    with pytest.raises(ValueError, match="no open class"):
        ranges([*table, row(20, 7, 4, null)])
    # two classes of stem 21 share one target: one of them, or their sum, survives
    shared = [
        row(20, 12, 9000, null),
        row(21, 5, 9997, null),
        row(21, 5, 9996, null, "1"),
        row(21, 7, 9997, null),
    ]
    assert ranges(shared)[21] == (2, 3)
    # a class of the stem is lost as a source or as a target, not twice
    both_ways = [
        row(20, 12, 9000, null),
        row(21, 5, 9997, null),
        row(22, 2, 9997, null),
    ]
    assert ranges(both_ways)[21] == (0, 1)
    # the image of J in stem 15: filtrations 4 to 8
    assert image_of_j(15) == [4, 5, 6, 7, 8]
    j = [row(15, s, 9000, null) for s in range(4, 9)] + [row(16, 1, 9998, null)]
    assert ranges(j)[15][0] == 4
    assert ranges(j, seen=Seen())[15][0] == 5


def made_up(random: Random) -> tuple[list[dict[str, str]], dict[int, int]]:
    """A spectral sequence in the stems 20 to 23 with random differentials, and the number of classes that survive in each."""
    null = "[NULL]"
    classes = [
        (n, s, i)
        for n in range(20, 24)
        for s in range(2, 12)
        for i in range(random.choice((0, 0, 1, 1, 2)))
    ]
    random.shuffle(classes)
    free = set(classes)
    rows = []
    for n, s, i in classes:
        targets = [t for t in free if t[0] == n - 1 and t[1] >= s + 2]
        if (n, s, i) in free and targets and random.random() < 0.6:
            t = min(targets)
            free -= {(n, s, i), t}
            r = t[1] - s
            rows.append(row(n, s, 10000 - r, str(t[2]), str(i)))
            rows.append(row(t[0], t[1], r, str(i), str(t[2])))
    rows += [row(n, s, 9000, null, str(i)) for n, s, i in free]
    return rows, {n: sum(c[0] == n for c in free) for n in (20, 21, 22)}


def test_the_count_on_tables_with_hidden_differentials() -> None:
    """The count finds the truth back when differentials are hidden and permanent classes are called undetermined. The second half
    matters: if only the true sources are open, all of them must die, and a lower end that is too high could not show."""
    random = Random(1)
    sharp = 0
    for seed in range(300):
        rows, truth = made_up(random)
        assert all(ranges(rows, last=22)[n] == (truth[n],) * 2 for n in truth)
        blind = ranges(hidden(rows, 2 + seed % 4, 0.5, seed), last=22)
        for n, order in truth.items():
            low, high = blind[n]
            assert low <= order <= high
            sharp += low == order < high
    assert sharp > 100


def most_lost(table: Table, stem: int) -> int:
    """The largest loss by trying all maps from sources to targets."""
    classes = [
        (k, i)
        for k in {*table.permanent, *table.undecided}
        for i in range(table.permanent[k] + len(table.undecided.get(k, ())))
    ]
    sources = [
        (k, i, first)
        for k, pages in table.undecided.items()
        if k[0] in (stem, stem + 1)
        for i, first in enumerate(pages)
    ]
    best = 0
    for choice in itertools.product(
        *([None, *(c for c in classes if c[0][0] == k[0] - 1)] for k, _, _ in sources)
    ):  # fmt: skip
        used = [
            (s, t)
            for s, t in zip(sources, choice, strict=True)
            if t is not None
        ]
        places = [(k, i) for (k, i, _), _ in used] + [t for _, t in used]
        if len(set(places)) == len(places) and all(
            t[0][1] >= k[1] + first for (k, _, first), t in used
        ):
            best = max(best, len(used))
    return best


def test_the_count_against_all_maps() -> None:
    random = Random(2)
    for _ in range(150):
        table = Table()
        for n, m in ((9, 2), (10, 3), (11, 2)):
            for _ in range(m):
                k = n, random.randint(2, 9)
                table.undecided.setdefault(k, []).append(random.randint(2, 4))
        for n in (9, 10):
            table.permanent[n, random.randint(2, 9)] += 1
        size = 4
        # a place of `ends` lists its open classes first here as well: which class of a place is hit does not matter
        assert table.ends(10, lambda _, n: n) == (
            size - most_lost(table, 10),
            size,
        )


def test_the_groups_behind_stem_94() -> None:
    """What research/stem-bounds.md, section 6, says about the places of weight 50 in stem 94 and of the weights 55 and 54 in stem 102."""
    with gzip.open(EXT / "motivic-c-large.csv.gz", "rt") as f:
        table = [
            (
                int(r["stem"]),
                int(r["filtration"]),
                int(r["index"]),
                int(r["weight"]),
                r["tau_torsion"],
            )
            for r in csv.DictReader(f)
            if r["stem"] in ("94", "95", "101", "102", "103")
        ]

    def group(stem: int, s: int, weight: int) -> list[int]:
        """The classes whose multiple by a power of tau is a nonzero element of this weight."""
        return [
            i for n, t, i, w, torsion in table
            if (n, t) == (stem, s) and w >= weight and (not torsion or w - weight < int(torsion))
        ]  # fmt: skip

    assert [group(94, s, 50) for s in (7, 8, 15, 16)] == [[], [], [], []]
    assert group(94, 13, 50) == [0, 1]
    assert group(94, 14, 50) == [2]
    assert group(94, 16, 49) == [2]
    assert group(95, 5, 50) == [0, 1]
    assert group(95, 9, 50) == [0, 1]
    assert group(103, 7, 55) == [0, 1]
    assert group(102, 11, 55) == []
    assert group(102, 12, 55) == [1, 2]
    assert group(102, 17, 54) == [1, 2]
    assert (101, 15, 0, 57, "3") in table


def test_the_weights_behind_stem_105() -> None:
    """What research/stem-bounds.md, section 6, says about weight 50 in stem 95 and weight 52 in stem 98."""
    with gzip.open(EXT / "motivic-c-large.csv.gz", "rt") as f:
        table = [
            (
                int(r["stem"]),
                int(r["filtration"]),
                int(r["index"]),
                int(r["weight"]),
                r["tau_torsion"],
            )
            for r in csv.DictReader(f)
            if r["stem"] in ("95", "98")
        ]

    def group(stem: int, s: int, weight: int) -> list[tuple[int, bool]]:
        """The classes with a nonzero multiple in this weight, and whether they are free of tau-torsion."""
        return [
            (i, not torsion) for n, t, i, w, torsion in table
            if (n, t) == (stem, s) and w >= weight and (not torsion or w - weight < int(torsion))
        ]  # fmt: skip

    assert [len(group(95, s, 50)) for s in range(5, 10)] == [2, 1, 1, 2, 2]
    assert all(free for s in range(5, 10) for _, free in group(95, s, 50))
    # below filtration 15 nothing in weight 52 is killed by a power of tau
    assert all(free for s in range(6, 15) for _, free in group(98, s, 52))
    assert [len(group(98, s, 52)) for s in range(6, 15)] == [1, 0, 2, 2, 2, 2, 2, 1, 2]  # fmt: skip
    # classically (98,14) has a third class, x_{98,14}: it lifts to weight 51 only
    assert (98, 14, 5, 51, "") in table
