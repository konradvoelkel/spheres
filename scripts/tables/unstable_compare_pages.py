"""The differentials of `unstable-pages` against those of Baer 2026, and
against the orders of the groups known from Toda's method.

    python scripts/tables/unstable_compare_pages.py TOP PAGES CHAINS

PAGES is the file that unstable-pages wrote, CHAINS the folder of his archive
proof-chains-76. The bases differ, so the rank of d_r is compared, in each
place with stem + filtration at most TOP at both ends.
"""

import csv
import json
import sys
from collections import Counter, defaultdict
from collections.abc import Mapping
from pathlib import Path
from typing import NamedTuple

from unstable_pages import rref

type Place = tuple[int, int, int]  # sphere, stem, filtration
type Differential = tuple[int, Place]  # page and source
type Ranks = dict[Differential, int | None]  # None: not decided

LAST = 8


class Life(NamedTuple):
    """The class survives to E_life, not beyond E_end; it is 0 on E_hit."""

    life: int
    end: int
    hit: int


def _log(n: int) -> int:
    return n.bit_length() - 1


def read_ours(path: Path) -> dict[Place, list[Life]]:
    out: dict[Place, list[Life]] = defaultdict(list)
    with path.open(encoding="utf-8", newline="") as file:
        rows = csv.reader(file)
        next(rows)
        for n, s, f, _, life, end, hit, _ in rows:
            out[int(n), int(s), int(f)].append(
                Life(int(life), int(end), int(hit))
            )
    return dict(out)


def our_ranks(pages: Mapping[Place, list[Life]]) -> Ranks:
    out: Ranks = {}
    for place, classes in pages.items():
        before: int | None = len(classes) + 1
        for r in range(2, LAST + 1):
            if any(c.life <= r < c.end for c in classes):
                before = None
            if before is None:
                out[r, place] = None
                continue
            after = 1 + sum(c.life > r for c in classes)
            out[r, place] = _log(before) - _log(after)
            before = after
    return out


def baers_ranks(chains: Path) -> Ranks:
    """A rank counts as decided if no earlier page that it rests on is open."""
    out: Ranks = {}
    unsure: set[Place] = set()
    for r in range(2, LAST + 1):
        before = set(unsure)
        file = chains / "data" / f"E{r}" / f"d{r}"
        for key, entry in json.loads(file.read_text(encoding="utf-8")).items():
            if not key.startswith("("):
                continue
            n, s, f = map(int, key[1:-1].split(","))
            rows, columns, v = entry["nrows"], entry["ncols"], entry["v"]
            if rows * columns == 0:
                continue
            decided = not entry["linear_part"]
            matrix = [
                sum(int(v[i * columns + j]) << j for j in range(columns))
                for i in range(rows)
            ]
            rank = len(rref(matrix))
            ends = {(n, s, f), (n, s - 1, f + r)}
            if not decided or (rank and ends & before):
                unsure |= ends
            out[r, (n, s, f)] = rank if decided and not ends & before else None
    return out


def compare(
    ours: Ranks, his: Ranks, top: int
) -> tuple[dict[int, Counter[str]], list[Differential], list[Differential]]:
    """The counts by page; where the ranks differ; where only he decides."""
    counts: dict[int, Counter[str]] = defaultdict(Counter)
    different, only_his = [], []
    for (r, place), rank in sorted(his.items()):
        n, s, f = place
        if s + f + r - 1 > top or not 2 <= n <= top:
            continue
        mine = ours.get((r, place))
        if mine is None:
            kind = "both open" if rank is None else "only his"
            only_his += [(r, place)] * (rank is not None)
        elif rank is None:
            kind = "only ours"
        elif rank == mine:
            kind = "equal, not 0" if rank else "equal, 0"
        else:
            kind = "different"
            different.append((r, place))
        counts[r][kind] += 1
    return counts, different, only_his


def most(pages: Mapping[Place, list[Life]]) -> dict[tuple[int, int], int]:
    """An upper bound for the order (as a power of 2) of the group in stem s
    on S^n: what may survive to E_9, modulo what is known to be hit."""
    out: dict[tuple[int, int], int] = defaultdict(int)
    for (n, s, _), classes in pages.items():
        alive = 1 + sum(c.end > LAST for c in classes)
        hit = 1 + sum(c.hit <= LAST + 1 for c in classes)
        # what may survive need not be a group: round up
        out[n, s] += (alive - 1).bit_length() - _log(hit)
    return dict(out)


def main() -> int:
    top, pages = int(sys.argv[1]), read_ours(Path(sys.argv[2]))
    counts, different, only_his = compare(
        our_ranks(pages), baers_ranks(Path(sys.argv[3])), top
    )
    for r, found in counts.items():
        print(f"d{r}:", ", ".join(f"{k} {v}" for k, v in sorted(found.items())))
    print("only Baer decides:", *only_his)
    print("different:", *different)
    return bool(different)


if __name__ == "__main__":
    sys.exit(main())
