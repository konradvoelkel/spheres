"""`metastable_groups_stems_51_89`, `metastable_groups_stems_69_87`, `metastable_groups_stems_51_89_wider` and `metastable_stabilization_iso`: the stable group plus K (research/unstable-groups-plan.md §9)."""

import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts" / "stems"))

import metastable_groups as mg  # noqa: E402
from atlas.loader import load_plain  # noqa: E402

DATA = load_plain(ROOT / "data" / "atlas.yaml")
TABLES = {t["id"]: t for t in DATA["tables"]}


def orders(plain: str) -> Counter[int]:
    """The summands by prime powers; Z counts as 0."""
    out: Counter[int] = Counter()
    for part in plain.split(" + ") if plain != "0" else []:
        m = re.fullmatch(r"\(?Z(?:/(\d+))?\)?(?:\^(\d+))?", part)
        assert m, plain
        q, times, p = int(m[1] or 0), int(m[2] or 1), 2
        if q == 0:
            out[0] += times
        while q > 1:
            power = 1
            while q % p == 0:
                q, power = q // p, power * p
            if power > 1:
                out[power] += times
            p += 1
    return out


def stable_groups() -> dict[int, list[Counter[int]]]:
    """Every integral group the atlas has for a stable stem."""
    found: dict[int, list[Counter[int]]] = {}
    for item in [*DATA["tables"], *DATA["entries"]]:
        if item["atlas"] != "classical_stable":
            continue
        for cell in item.get("cells", [item]):
            source = cell.get("source") or item.get("source") or {}
            base = cell.get("base") or item.get("base") or {}
            plain = (cell.get("value") or {}).get("plain", "?")
            if "k" not in source or base.get("id") != "integral":
                continue
            if re.fullmatch(r"[Z()/\d^+ ]+", plain):
                found.setdefault(source["k"], []).append(orders(plain))
    return found


def odd(group: Counter[int]) -> Counter[int]:
    return Counter({q: c for q, c in group.items() if q % 2})


def test_each_group_is_the_stable_one_plus_k() -> None:
    stable = stable_groups()
    checked = 0
    for cell in (
        *TABLES["metastable_groups_stems_51_89"]["cells"],
        *TABLES["metastable_groups_stems_69_87"]["cells"],
    ):
        n = cell["target"]["n"]
        s = cell["source"]["i"] - n
        if s + 1 - n not in mg.KERNEL:
            continue
        extra = Counter(mg.kernel(n, s))
        if n % 2 == 0:
            extra += odd(stable[s + 1 - n][0])
        got = orders(cell["value"]["plain"])
        assert any(got == g + extra for g in stable[s]), (n, s)
        checked += 1
    assert checked == 236


# s - n: {n: exponent of the order of K}, from Adams spectral sequences of P_n
# computed outside this repository (research/unstable-groups-plan.md, section 16).
WIDER_K: dict[int, dict[int, int]] = {
    13: {
        38: 2,
        39: 1,
        40: 3,
        41: 5,
        42: 3,
        43: 3,
        44: 5,
        45: 5,
        46: 2,
        55: 1,
        57: 5,
        58: 3,
        59: 3,
        60: 5,
        61: 5,
        62: 2,
        64: 4,
        65: 7,
        69: 5,
        70: 2,
        71: 1,
        72: 3,
        73: 5,
        74: 3,
        75: 3,
        76: 5,
    },
    14: {
        37: 4,
        38: 6,
        39: 2,
        40: 11,
        41: 3,
        42: 8,
        43: 4,
        44: 11,
        45: 4,
        46: 5,
        54: 6,
        55: 2,
        57: 3,
        58: 8,
        59: 4,
        61: 4,
        62: 5,
        63: 2,
        64: 13,
        68: 11,
        69: 4,
        70: 6,
        71: 2,
        72: 11,
        73: 3,
        74: 8,
        75: 4,
    },
    15: {
        36: 6,
        37: 4,
        38: 2,
        39: 5,
        40: 5,
        41: 5,
        42: 4,
        43: 5,
        44: 6,
        45: 3,
        54: 2,
        56: 5,
        57: 5,
        58: 4,
        60: 6,
        61: 3,
        62: 2,
        67: 5,
        68: 6,
        69: 4,
        70: 2,
        71: 5,
        72: 5,
        73: 5,
        74: 4,
    },
    16: {
        37: 4,
        38: 5,
        39: 3,
        41: 6,
        42: 6,
        44: 7,
        55: 3,
        57: 6,
        61: 4,
        69: 4,
        71: 3,
        73: 6,
    },
    17: {
        34: 5,
        36: 8,
        37: 5,
        38: 2,
        42: 5,
        62: 3,
    },
    18: {
        33: 4,
        37: 0,
        41: 4,
    },
}
# (n, s) where one stable class does not lift, or K is hit once.
ONE_LESS = {(55, 68), (54, 68), (55, 69), (54, 69)}


def test_the_wider_groups_have_the_order_of_stable_plus_k() -> None:
    def length(group: Counter[int]) -> int:
        return sum(
            (q.bit_length() - 1) * c for q, c in group.items() if q % 2 == 0
        )

    stable = stable_groups()
    cells = TABLES["metastable_groups_stems_51_89_wider"]["cells"]
    for cell in cells:
        n = cell["target"]["n"]
        s = cell["source"]["i"] - n
        got = orders(cell["value"]["plain"])
        want = odd(stable[s][0])
        if n % 2 == 0:
            want += odd(stable[s + 1 - n][0])
        assert odd(got) == want, (n, s)
        less = (n, s) in ONE_LESS
        assert length(got) == length(stable[s][0]) + WIDER_K[s - n][n] - less, (
            n,
            s,
        )
    assert len(cells) == sum(map(len, WIDER_K.values())) == 99


def test_ext_of_projective_spaces_bounds_the_wider_k() -> None:
    """Ext is E_2: never smaller than K. Up to s - n = 14, by n mod 16."""
    for k in (13, 14):
        for n, order in WIDER_K[k].items():
            assert sum(mg.towers(48 + n % 16, k + 1)) >= order, (n, k)


def test_k_from_ext_of_projective_spaces() -> None:
    """Ext has the group itself, or more where the image of J has a differential."""
    more = 0
    for j in (5, 6, 7, 8, 9):
        for r in range(16):
            n = 48 + r
            group = [q.bit_length() - 1 for q in mg.kernel(n, n + j - 1)]
            ext = mg.towers(n, j)
            if ext != group:
                assert (n + j) % 8 in (6, 7)
                assert sum(ext) > sum(group)
                more += 1
    assert more == 4


def test_the_families_have_no_ext_on_either_side() -> None:
    for n, k in ((21, 4), (29, 4), (20, 5), (28, 5), (25, 11), (24, 12)):
        assert not mg.towers(n, k)
        assert not mg.towers(n, k + 1)
