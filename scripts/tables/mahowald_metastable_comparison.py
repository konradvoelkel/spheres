"""Our groups near the stable range against Mahowald's memoir of 1967, at 2 (research/mahowald-ideas.md §2.10).

For n >= 40 the memoir gives pi_(2n+k)(S^n) as the stable stem plus pi_(n+k+1)(P_n) (Table 4.1), less the classes that
Table 4.4 removes; Tables 4.3 and 4.4 say for which k. Rows 0 to 14 of Table 4.1 are in tests/test_mahowald_so_table.py,
rows 15 to 19 are here, transcribed from p. 7. Run to print the counts:

    uv run python scripts/tables/mahowald_metastable_comparison.py

tests/test_new_results.py checks the numbers of the page on new results against this.
"""

from __future__ import annotations

import math
import re
import sys
from collections import Counter
from pathlib import Path
from typing import Any

import yaml

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests"))

import test_mahowald_so_table as so  # noqa: E402

ITEMS = (
    "near_stable_groups_stems_35_87",
    "metastable_groups_stems_51_89",
    "metastable_groups_stems_69_87",
    "metastable_groups_by_splitting",
    "metastable_groups_stems_51_89_wider",
    "metastable_groups_stems_61_67",
)

# rows 15 to 19 of Table 4.1, columns n = 1, ..., 16 mod 16; A, B, C are letters that the table explains elsewhere
ROWS = {
    15: "2^4 4.2^2.32 8.2^2 2^3.4.64 2^4 32.2 2^2 16.2^2.32 2^3 2.4.32 2^2.4 2^3.4.64 2^4 32 2^2.A B.2^3.32",
    16: "2^6 4.8 8.2^2 2^4.4 2^4 4 16.2 2^5 2^5 4^2 2^2.8 2^4.4 2^3 A.4 B.2^2 2^6",
    17: "8^2.2 4.8.2 2^2.8 2^8 8.2 16.2 2^3 2^9 2.4.8 8.4.2 2^2.8 2^7 A.8.2 B.2^2 2^4 2^10",
    18: "2^3.8 4.8 2^6 4.2^2.16 16.2 4 2^5 8^2.2^2.4 2^3.8 8.4 2^5 A.2^2.16.4 B.2 2.4 2^6 8^3.2^2",
    19: "8.2 2^4.8 16.2^2 8.2^2.16 0 2^2.8 4.8.2 8^2.2^4 8.2 8.2^3 A.2^2.16 B.2^2.8 C.2 2^2.4.8 2.8^2 2^4.8^2",
}

# the last k for which Tables 4.3 and 4.4 are printed, by the residue i = -1, ..., 14 of the stem s = n + k mod 16
LAST = {-1: 16, 0: 16, 1: 24, 2: 28, 3: 28, 4: 20, 5: 14, 6: 18}
LAST |= {7: 20, 8: 20, 9: 28, 10: 28, 11: 28, 12: 28, 13: 16, 14: 16}

# (n, stem s) of our cells whose 2-primary part Table 4.2 prints as we have it; all have n < 40
PRINTED_IN_TABLE_4_2 = (
    (20, 35),
    (31, 35),
    (32, 35),
    (33, 35),
    (35, 39),
    (36, 39),
    (37, 39),
)


def removed(i: int, k: int) -> int:
    """How many summands Z/2 Table 4.4 takes out (from the stable stem and from P_n), as printed."""
    if i == -1:
        return 1 if k >= 2 else 0
    first, second = {
        0: (2, 5),
        1: (5, 8),
        2: (8, 99),
        4: (99, 13),
        5: (13, 99),
    }.get(i, (99, 99))
    return (k >= first) + (k >= second)


def two(plain: str) -> Counter[int]:
    """The orders of the 2-primary summands; 0 stands for Z."""
    out: Counter[int] = Counter()
    for q, m in so.parsed(plain).items():
        if q == 0 or q % 2 == 0:
            out[q] += m
    return out


def log2(group: Counter[int]) -> int:
    return sum(int(math.log2(q)) * m for q, m in group.items() if q)


def printed_row(k: int, n: int) -> tuple[Counter[int], str] | None:
    """Table 4.1, row k, column n mod 16: the group and the letters; None if it is not read."""
    entry = (so.ROWS[k] if k < 15 else ROWS[k]).split()[(n - 1) % 16]
    if entry == "?":
        return None
    group: Counter[int] = Counter()
    letters = ""
    for term in [] if entry == "0" else entry.split("."):
        if term in ("A", "B", "C"):
            letters += term
        elif term == "oo":
            group[0] += 1
        else:
            q, _, m = term.partition("^")
            group[int(q)] += int(m or 1)
    return group, letters


def stable_stems(atlas: dict[str, Any]) -> dict[int, Counter[int]]:
    out: dict[int, Counter[int]] = {}
    for t in atlas["tables"]:
        if t["id"] == "iwx_stable_stems_20_90":
            for c in t["cells"]:
                out[c["source"]["k"]] = two(c["value"]["plain"])
    # the later determination first; an entry that leaves a choice ("?") says nothing
    entries = {e["id"]: e for e in atlas["entries"]}
    for suffix in ("_lwx", "_bix", "", "_iwx_2023", "_iwx"):
        for name, e in entries.items():
            m = re.fullmatch(rf"classical_stable_pi_(\d+){suffix}", name)
            if m and int(m[1]) not in out and "?" not in e["value"]["plain"]:
                out[int(m[1])] = two(e["value"]["plain"])
    return out


def halved(group: list[int], times: int) -> set[tuple[int, ...]]:
    """The groups that remain when `times` summands of order 2 are taken out of an extension."""
    reach = {tuple(sorted(group))}
    for _ in range(times):
        reach = {
            tuple(sorted(y for y in (*t[:j], t[j] // 2, *t[j + 1 :]) if y != 1))
            for t in reach
            for j in range(len(t))
        }
    return reach


def classify(atlas: dict[str, Any]) -> dict[tuple[int, int], str]:
    """(n, s) -> 'same', 'letter', 'other group', 'other order' or 'outside' (n < 40 or k beyond the printed range)."""
    stems = stable_stems(atlas)
    out: dict[tuple[int, int], str] = {}
    for t in atlas["tables"]:
        if t["id"] not in ITEMS:
            continue
        for c in t["cells"]:
            n = c["target"]["n"]
            s = c["source"]["i"] - n
            k, i = s - n, (s + 1) % 16 - 1
            ours = two(c["value"]["plain"])
            if n < 40 or k > LAST[i]:
                out[n, s] = "outside"
                continue
            row = printed_row(k + 1, n)
            if (
                row is None
            ):  # an entry of Table 4.1 that is not read: it has a letter
                out[n, s] = "letter"
                continue
            group, letters = row
            power_of_2 = s - i > 0 and (s - i) & (s - i - 1) == 0
            less = removed(i, k) if power_of_2 else 0
            whole = stems[s] + group
            if letters:
                out[n, s] = "letter"
            elif log2(whole) - log2(ours) != less:
                out[n, s] = "other order"
            elif tuple(sorted(ours.elements())) in halved(
                list(whole.elements()), less
            ):
                out[n, s] = "same"
            else:
                out[n, s] = "other group"
    return out


def worked_out(atlas: dict[str, Any]) -> list[tuple[int, int]]:
    """The cells whose form the memoir gives: the class 2 cells of this group on /new-results/."""
    found = classify(atlas)
    return sorted(c for c, cls in found.items() if cls in ("same", "letter"))


def main() -> None:
    atlas = yaml.load(
        (ROOT / "data" / "atlas.yaml").read_text(), Loader=yaml.CSafeLoader
    )
    found = classify(atlas)
    print(len(found), dict(Counter(found.values())))
    for cell, cls in sorted(found.items()):
        if cls != "same":
            print(cell, cls)


if __name__ == "__main__":
    main()
