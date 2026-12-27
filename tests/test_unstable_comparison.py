"""The groups of `unstable_compared_groups_stems_34_49`: of those that the last page allows, one is left after the comparison with a
known group (research/unstable-groups-plan.md §8). The fixture holds the pages and maps from Baer's data, written by
scripts/tables/unstable_comparison.py --write."""

import json
import re
from pathlib import Path

import unstable_comparison as uc
import unstable_groups as ug
from atlas.loader import load_plain

HERE = Path(__file__).resolve().parent
FIXTURE = HERE / "fixtures" / "unstable_comparison.json"
TABLE = "unstable_compared_groups_stems_34_49"

type Groups = dict[uc.Cell, ug.Partition]


def groups(table: str) -> Groups:
    """The cells of a table by (n, stem), as exponents of 2."""
    tables = {
        t["id"]: t
        for t in load_plain(HERE.parent / "data/atlas.yaml")["tables"]
    }
    out = {}
    for c in tables[table]["cells"]:
        n, i = c["target"]["n"], c["source"]["i"]
        out[n, i - n] = tuple(
            sorted(
                (
                    int(m[1]).bit_length() - 1
                    for m in re.finditer(
                        r"Z/(\d+)\)?(?:\^(\d+))?", c["value"]["plain"]
                    )
                    for _ in range(int(m[2] or 1))
                ),
                reverse=True,
            )
        )
    return out


def test_the_comparison_leaves_the_group_of_the_atlas() -> None:
    ours = groups(TABLE)
    cases = {
        (int(n), int(s)): case
        for key, case in json.loads(FIXTURE.read_text()).items()
        for n, s in [key.split(",")]
    }
    assert set(cases) == set(uc.CELLS)
    for cell, case in cases.items():
        before, after = uc.compare(cell, case)
        assert len(before) == (3 if cell == (11, 36) else 2), cell
        assert after == {ours[cell]}, cell
    # the rest: π_i(S²) = π_i(S³)
    assert set(ours) - set(cases) == {(2, 34), (2, 42), (2, 46)}
    assert ours[2, 42] == ours[3, 41]
    assert ours[2, 46] == ours[3, 45]
    assert ours[2, 34] == groups("stem_33_low_spheres")[3, 33]


def test_the_known_groups_of_the_comparison_are_in_the_atlas() -> None:
    known = groups(TABLE) | groups("unstable_last_page_groups_stems_36_45")
    for (_, s), (m, group) in uc.CELLS.items():
        if 0 < m < s + 2:
            assert known[m, s] == group, (m, s)
    stable = groups_of_stems()
    assert {s: stable[s] for s in uc.STABLE} == uc.STABLE
    assert {s: sum(stable[s]) for s in uc.STEMS} == uc.STEMS
    # π_s(S/2): π_s modulo 2, and the elements of order 2 in the stem below
    assert {
        s: len(stable[s]) + len(stable[s - 1]) for s in uc.STEMS_MOD_2
    } == uc.STEMS_MOD_2


def groups_of_stems() -> dict[int, ug.Partition]:
    """The 2-primary parts of the stable stems 20 to 90 (Isaksen–Wang–Xu)."""
    tables = {
        t["id"]: t
        for t in load_plain(HERE.parent / "data/atlas.yaml")["tables"]
    }
    out = {}
    for c in tables["iwx_stable_stems_20_90"]["cells"]:
        exponents = [
            (int(m[1]) & -int(m[1])).bit_length() - 1
            for m in re.finditer(r"Z/(\d+)\)?(?:\^(\d+))?", c["value"]["plain"])
            for _ in range(int(m[2] or 1))
        ]
        out[c["source"]["k"]] = tuple(
            sorted((e for e in exponents if e), reverse=True)
        )
    return out


def test_maps() -> None:
    # Z/4 -> Z/2: onto exists, one-to-one does not; Z/2 -> Z/4 cannot hit a
    # generator. Elements of Z/4 = (0, 1): bit 1 is a generator.
    assert uc.maps((0, 1), (0,), [[0], [1]])
    assert not uc.maps((0, 1), (0,), [[1], [1]])
    assert not uc.maps((0,), (0, 1), [[2, 3]])
    assert uc.maps((0,), (0, 1), [[1]])
