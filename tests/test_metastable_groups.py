"""`metastable_groups_stems_51_89`, `metastable_groups_stems_69_87` and `metastable_stabilization_iso`: the stable group plus K (research/unstable-groups-plan.md §9)."""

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
