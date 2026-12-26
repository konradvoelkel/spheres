"""The published differentials as a layer over the ledger of `scripts/stems/cofibre_transport.py`.

    uv run python scripts/stems/cofibre_published.py --ledger LEDGER.csv --reference DIR [--from-stem 91] [--to-stem 112]

Off by default and never read by `scripts/stems/cofibre_blind_test.py`: the transport itself sees none of this, so the
blind test stays a test. Konrad agreed to the input on 2026-12-22 ("Add them").

**Data.** (D1) Ext over the Steenrod algebra at 2 with all its d_2, to stem 200: Beauvais-Feisthauer, Chua and
Chatham, Zenodo 8021736, `rank.csv` and `d2.csv`. (D2) The classical d_3 of Isaksen, Wang and Xu, Zenodo 6987157,
`Adams-classical-E3.csv`, complete to stem 90. These are the sets `scripts/tables/ext_bounds.py` uses; the argument and
the caveats are in `research/stem-bounds.md` (D1, D2). Nothing from a preprint or a machine search is added here.

**These are classical**, so they are compared with the ledger's classical column only: inverting tau turns this
spectral sequence into the classical one, tau-torsion classes vanish, and a motivic d_r with a tau-free target
becomes the classical d_r on the same page. No published differential is turned into a motivic statement about a
single class.

**The bases differ, and no name is used.** Everything here is compared per bidegree, by ranks, which no choice of
basis can change: that the published classical rank equals the atlas's count of tau-free generators is checked
first, and it holds in all 1955 bidegrees of the stems 1 to 113. The ambiguous names of `REPORT.md` 4 never enter.
"""

from __future__ import annotations

import argparse
import csv
import gzip
import json
import re
from collections import Counter, defaultdict
from collections.abc import Iterator
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
TABLE = ROOT / "data/ext/motivic-c-large.csv.gz"
BOUNDS = ROOT / "data/ext/stem-bounds-2.json"

type Bideg = tuple[int, int]
type Gen = tuple[int, int, int]  # stem, Adams filtration, index


def gen_of(text: str) -> Gen:
    """`62.16.0` as a generator of Ext over A_C."""
    n, f, i = (int(x) for x in text.split("."))
    return (n, f, i)


def rank_f2(vectors: list[int]) -> int:
    rows: dict[int, int] = {}
    n = 0
    for v in vectors:
        while v:
            lead = v.bit_length() - 1
            if lead not in rows:
                rows[lead] = v
                n += 1
                break
            v ^= rows[lead]
    return n


def parse_vector(cell: str) -> int:
    """(D1) writes a target as a list of coefficients, not of indices: `[0]` is zero, `[1, 0]` the first basis
    element. Read as indices it turns every zero differential into a nonzero one, which the test against the
    known orders of the stems catches at once. Same reading as `scripts/tables/ext_bounds.py`'s `vector`.
    """
    return sum(int(x) << i for i, x in enumerate(re.findall(r"\d", cell)))


def read_published(
    reference: Path, to_stem: int, hide_from: int | None
) -> tuple[dict[Bideg, int], dict[Bideg, int], Counter[Bideg]]:
    """(D1)'s ranks and d_2, and (D2)'s d_3 count, per bidegree."""
    dim: dict[Bideg, int] = defaultdict(int)
    for r in csv_rows(reference / "8021736/rank.csv"):
        n, f = int(r["stem"]), int(r["Adams_filtration"])
        if 1 <= n <= to_stem + 1 and int(r["rank"]):
            dim[n, f] = int(r["rank"])
    d2: dict[Bideg, list[int]] = defaultdict(list)
    for r in csv_rows(reference / "8021736/d2.csv"):
        n, f = int(r["stem"]), int(r["Adams_filtration"])
        if not 1 <= n <= to_stem + 1:
            continue
        if hide_from is not None and n >= hide_from:
            continue  # the hold-out test
        v = parse_vector(r["target"])
        if v:
            d2[n, f].append(v)
    d2_rank = {k: rank_f2(v) for k, v in d2.items()}
    d3_count: Counter[Bideg] = Counter()
    path = reference / "6987157/Adams-classical-E3.csv"
    if path.exists():
        for r in csv_rows(path):
            n = int(r["stem"])
            if (
                1 <= n <= to_stem + 1
                and r["drtarget"].strip()
                and not r["name"].endswith(" again")
            ):
                d3_count[n, int(r["Adams filtration"])] += 1
    return dim, d2_rank, d3_count


def csv_rows(path: Path) -> Iterator[dict[str, str]]:
    with gzip.open(path, "rt") if path.suffix == ".gz" else path.open() as fh:
        yield from csv.DictReader(fh)


def our_classical(
    ledger: Path, table: Path
) -> tuple[
    Counter[Bideg],
    dict[Bideg, Counter[int]],
    Counter[Bideg],
    Counter[Bideg],
    dict[tuple[Bideg, int], int],
]:
    """Per bidegree: the tau-free classes, and what the transport forces, by page."""
    weight: dict[Gen, tuple[int, int]] = {}
    for r in csv_rows(table):
        weight[int(r["stem"]), int(r["filtration"]), int(r["index"])] = (
            int(r["weight"]),
            int(r["tau_torsion"] or 0),
        )
    free: Counter[Bideg] = Counter()
    # The *rank* of the forced differential, not the number of classes forced to die: two sources with the same
    # target give rank one, and their sum survives. This is what a published rank may be compared with.
    targets: dict[tuple[Bideg, int], list[int]] = defaultdict(list)
    dies_page: dict[Bideg, Counter[int]] = defaultdict(Counter)
    survives: Counter[Bideg] = Counter()
    openc: Counter[Bideg] = Counter()
    for r in csv_rows(ledger):
        if r["tau_power"] != "0" or r["classical"] == "-":
            continue
        k = (int(r["stem"]), int(r["filtration"]))
        free[k] += 1
        if r["classical"] == "dies":
            page = int(r["detail"].split("(")[0].removeprefix("d_"))
            dies_page[k][page] += 1
            v = 0
            for term in r["detail"].split(" = ", 1)[1].split(" + "):
                name = term.split("*tau^")[0]
                tg = gen_of(name)
                if (
                    weight.get(tg, (0, 0))[1] == 0
                ):  # a tau-torsion summand vanishes classically
                    v ^= 1 << tg[2]
            if v:
                targets[k, page].append(v)
        elif r["classical"] == "survives":
            survives[k] += 1
        else:
            openc[k] += 1
    forced_rank = {k: rank_f2(v) for k, v in targets.items()}
    return free, dies_page, survives, openc, forced_rank


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--ledger", type=Path, required=True)
    ap.add_argument("--reference", type=Path, required=True)
    ap.add_argument("--from-stem", type=int, default=91)
    ap.add_argument("--to-stem", type=int, default=112)
    ap.add_argument(
        "--hide-from",
        type=int,
        help="withhold the published d_2 from this stem on, to test that the rest does not contradict it",
    )
    ap.add_argument("--out", type=Path)
    args = ap.parse_args()

    dim, d2_rank, d3_count = read_published(
        args.reference, args.to_stem, args.hide_from
    )
    free, dies_page, _survives, openc, forced_rank = our_classical(
        args.ledger, TABLE
    )

    # Check first that the two counts of classical classes agree; without it nothing below means anything.
    mismatch = [
        k
        for k in set(dim) | set(free)
        if 1 <= k[0] <= args.to_stem and dim[k] != free[k]
    ]

    report: dict[str, Any] = {
        "bidegrees where the published rank and our tau-free count differ": len(
            mismatch
        ),
        "bidegrees where we force a classical d_2 at all": sum(
            1 for (k, p) in forced_rank if p == 2 and k[0] <= args.to_stem
        ),
        "examples": sorted(mismatch)[:5],
        "CONTRADICTION our forced classical d_2 exceeds the published rank": [],
        "stems": {},
    }

    for k in sorted(set(dim) | set(dies_page)):
        if not 1 <= k[0] <= args.to_stem:
            continue
        ours = forced_rank.get((k, 2), 0)
        theirs = d2_rank.get(k, 0)
        if ours > theirs and (args.hide_from is None or k[0] < args.hide_from):
            report[
                "CONTRADICTION our forced classical d_2 exceeds the published rank"
            ].append({"bidegree": list(k), "ours": ours, "published": theirs})

    for n in range(args.from_stem, args.to_stem + 1):
        total = sum(free[n, f] for f in range(120))
        # The published d_2 is complete, so E_3 is exact: out of (n, f) and into it from (n+1, f-2).
        e3 = sum(
            max(
                free[n, f]
                - d2_rank.get((n, f), 0)
                - d2_rank.get((n + 1, f - 2), 0),
                0,
            )
            for f in range(120)
        )
        later = sum(
            c for f in range(120) for p, c in dies_page[n, f].items() if p > 2
        )
        incoming = sum(
            c
            for f in range(120)
            for p, c in dies_page[n + 1, f].items()
            if p > 2
        )
        open_here = sum(openc[n, f] for f in range(120))
        open_above = sum(openc[n + 1, f] for f in range(120))
        # Every forced differential after page 2 removes its source and its target; the open places may do the
        # same in pairs, one source here and one target here, which is where the lower bound comes from.
        upper = max(e3 - later - incoming, 0)
        lower = max(upper - min(open_here, open_above) - open_here, 0)
        report["stems"][str(n)] = {
            "classical classes": total,
            "after the published d_2": e3,
            "forced later, as a source": later,
            "forced later, from the stem above": incoming,
            "open here": open_here,
            "open in the stem above": open_above,
            "open in n and n+1": open_here + open_above,
            "classes left, at most": upper,
            "classes left, at least": lower,
            "published d_3 listed here": d3_count.get((n, 0), 0),
        }

    if BOUNDS.exists():
        published_bounds = json.loads(BOUNDS.read_text())
        report["the atlas's own bound file"] = {
            str(n): published_bounds.get("bounds", {}).get(str(n))
            for n in range(
                args.from_stem, min(args.to_stem, args.from_stem + 3) + 1
            )
        }

    text = json.dumps(report, indent=1)
    print(text)
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        (args.out / "published-layer.json").write_text(text + "\n")


if __name__ == "__main__":
    main()
