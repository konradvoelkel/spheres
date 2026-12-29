"""`ext_motivic_r_adams.py` and `ext_motivic_r_groups.py` with larger bounds, from the output of `programs/rmot`: classes to stem + filtration 65 and filtration 30.

The inputs and rules are theirs. What differs is which cells are computed (`CELLS`), and that nothing they need is cut off is checked here by counting
(`lost`): for each degree over C, its classes are the sources and targets of the rho-Bockstein differentials that are seen, and the free classes.

    cargo run --release --manifest-path programs/rmot/Cargo.toml -- products 71 65 30 12 > products.txt      # about five minutes and 2.5 GB
    cargo run --release --manifest-path programs/rmot/Cargo.toml -- table 71 13 > bars.json                  # about five minutes
    uv run python scripts/tables/ext_motivic_r_long.py products.txt bars.json --write                          # half a minute
    uv run python scripts/tables/ext_motivic_r_long.py products.txt bars.json --check
"""

from __future__ import annotations

import argparse
import csv
import gzip
import json
import sys
from collections import Counter
from pathlib import Path
from typing import Any

import ext_motivic_r as R
import ext_motivic_r_adams as A
import ext_motivic_r_read as Read

ROOT = Path(__file__).resolve().parents[2]
FILE = ROOT / "data" / "ext" / "motivic-r-adams-long-2.json"
TOTAL, LAST, COWEIGHT = 65, 30, 12
# the last stem of each coweight
STEMS = {4: 30, 5: 30, 6: 30, 7: 30, 8: 30, 9: 30, 10: 30, 11: 30}
OVER_C = ROOT / "data" / "ext" / "motivic-c-large.csv.gz"
CLASSICAL = ROOT / "data" / "ext" / "iwx-classical-e2-2.json"
Place = tuple[int, int, int]  # coweight, stem, filtration


def names(algebra: Read.Algebra) -> dict[tuple[int, int, int, int], str]:
    """As `R.generators` names the classes."""
    over_c = R.names_over_c()
    out = {}
    for c, s, f, i in algebra.classes:
        found = []
        for w, kill, name in over_c.get((s, f), []):
            a = w - (s - c)
            if a >= 0 and (not kill or a < kill):
                t = f"t^{a} " if a > 1 else "t " if a else ""
                found.append(t + ("" if a and name == "1" else name))
        out[c, s, f, i] = " or ".join(found)
    return out


def over_c(coweight: int, stems: int) -> Counter[Place]:
    """The dimension of Ext over C times F2[tau] in the degrees of these coweights and stems."""
    out: Counter[Place] = Counter()
    with gzip.open(OVER_C, "rt", encoding="utf-8") as lines:
        for row in csv.DictReader(x for x in lines if not x.startswith("#")):
            s, f, w = (
                int(row["stem"]),
                int(row["filtration"]),
                int(row["weight"]),
            )
            torsion = int(row["tau_torsion"] or 0)
            if s > stems:
                continue
            for c in range(coweight + 1):
                power = w - (s - c)  # of tau
                if power >= 0 and (not torsion or power < torsion):
                    out[c, s, f] += 1
    return out


def lost(bars: list[list[int]], coweight: int, stems: int) -> dict[Place, int]:
    """The degrees over C that have more classes than the bars account for: each class is the source or the target of a rho-Bockstein differential,
    or it is free, and then it is a classical class at twice the stem of `coweight` plus its filtration. A class that is missing here would be the
    source of a differential whose target the resolution does not reach."""
    seen: Counter[Place] = Counter()
    for s, f, w, r, number in bars:
        c = s - w
        seen[c, s, f] += number
        seen[c - 1, s + r - 1, f + 1] += number
    doc = json.loads(CLASSICAL.read_text(encoding="utf-8"))
    towers = {0}  # the h0-tower of the stem 0
    for row in doc["rows"]:
        entry = dict(zip(doc["columns"], row, strict=True))
        c, f = entry["stem"], entry["f"]
        if 0 < c <= coweight:
            seen[c, 2 * c + f, f] += 1
    for f in range(LAST):
        for c in towers:
            seen[c, f, f] += 1
    # the coweight 0 has h0^f in the stem 0 and h1^f in every stem, and nothing of them is in a cell
    found = over_c(coweight, stems)
    return {
        x: n - seen[x]
        for x, n in found.items()
        if x[0] and x[1] and n != seen[x]
    }


def beyond(bars: list[list[int]], coweight: int, stems: int) -> list[list[int]]:
    """The differentials from a stem 1 to `stems` whose source has coweight 1 to `coweight` and whose target the computation does not keep: its stem +
    filtration is above `TOTAL` or its filtration above `LAST`. `lost` looks at the resolution, which goes further than the classes that are computed."""
    return [
        [s, f, w, r, number]
        for s, f, w, r, number in bars
        if 1 <= s - w <= coweight
        and 1 <= s <= stems
        and (s + r - 1 + f + 1 > TOTAL or f + 1 > LAST)
    ]


def table(path: Path, bars: Path) -> dict[str, Any]:
    # the cells of a coweight c and the cells that a differential joins to them have their torsion from the coweights to c + 1
    rows_of_bars = json.loads(bars.read_text("utf-8"))["rows"]
    if far := beyond(rows_of_bars, max(STEMS) + 1, max(STEMS.values()) + 1):
        raise ValueError(
            f"differentials with a target that is not kept: {far[:10]}"
        )
    missing = lost(
        rows_of_bars,
        max(STEMS) + 1,
        max(STEMS.values()) + 1,
    )
    if missing:
        raise ValueError(
            f"classes over C that the resolution does not account for: {sorted(missing.items())[:20]}"
        )
    old = json.loads(A.FILE.read_text(encoding="utf-8"))
    A.TOTAL, A.LAST, A.COWEIGHT = TOTAL, LAST, COWEIGHT
    A.CELLS = {c: range(1, s + 1) for c, s in STEMS.items()}
    A.NAMED = max(STEMS.values())
    adams = A.Adams(Read.read(path, COWEIGHT, LAST, TOTAL))
    adams.names = names(adams.algebra)  # type: ignore[arg-type]
    doc = A.table(adams)
    doc["program"] = "scripts/tables/ext_motivic_r_long.py"
    doc["kind"] += ", further stems than in motivic-r-adams-2.json"
    rows = {(r[0], r[1]): r for r in doc["rows"]}
    for r in old["rows"]:
        new = rows[r[0], r[1]]
        # the order, the rank of rho and the filtrations are those of the smaller bounds; a group can only be sharper
        assert new[2:4] == r[2:4], (r[:4], new[:4])
        assert [f for f, _ in new[5]] == [f for f, _ in r[5]], r[:2]
        assert all(p in r[4] for p in new[4]), (r[:2], r[4], new[4])
        if new[4] != r[4]:
            print(f"sharper than the stored table: {r[:2]}: {r[4]} -> {new[4]}")
    known = {(r[0], r[1]) for r in old["rows"]}
    doc["rows"] = [r for k, r in rows.items() if k not in known]
    return doc


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    parser.add_argument(
        "products", type=Path, help="of `rmot products 71 65 30 12`"
    )
    parser.add_argument("bars", type=Path, help="of `rmot table 71 13`")
    some = parser.add_mutually_exclusive_group(required=True)
    some.add_argument("--write", action="store_true")
    some.add_argument("--check", action="store_true")
    args = parser.parse_args()
    text = A.dump(table(args.products, args.bars))
    if args.write:
        FILE.write_text(text)
    elif FILE.read_text() != text:
        print(f"{FILE.relative_to(ROOT)}: not what the program writes")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
