"""The old ledger as a test of the engine: everything it decides, the engine must decide in the same way.

    uv run python scripts/stems/ledger_in_engine.py --ledger LEDGER/ledger.csv --engine ENGINE [--max-stem 90]

LEDGER is the output of `complex_transport.py`, ENGINE that of `spectra_tables.py`, from the same options and the same --max-stem, a few stems
above the --max-stem here: near the end of a run both are incomplete. A fault is

    missing    a class of the ledger that the engine does not list
    lost       decided in the ledger, open in the engine
    other      survives in one, dies in the other
    page       the ledger names d_r(x) = y, and the engine has another page, or y is not among the values it allows
    classical  the ledger says that the class survives, or dies, classically, and the engine does not say so in the lowest weight, where both speak
               about the classical sequence. The page is not compared: where rule C took part, the ledger's `detail` has the page over C, and the
               classical differential can be longer (51.12.0: d_3 on tau x, d_4 on tau^2 x)

The engine may know more; that is counted. The program ends with an error if there is a fault.
"""

from __future__ import annotations

import argparse
import csv
import json
import re
import sys
from collections import Counter
from collections.abc import Iterable, Mapping
from pathlib import Path

type Row = Mapping[str, str]


def name(r: Row) -> str:
    power = r["tau_power"]
    out = ".".join((r["stem"], r["filtration"], r["index"]))
    return out if power == "0" else f"{out}*tau^{power}"


def differential(detail: str) -> tuple[str, list[str]] | None:
    """The page and the summands of the value; None if the ledger does not name it."""
    m = re.match(r"d_(\d+)\(x\) = ([^ ,]+(?: \+ [^ ,]+)*)", detail)
    return (m[1], m[2].split(" + ")) if m else None


def fault(old: Row, new: Row | None, vectors: Mapping[str, int]) -> str | None:
    """What is wrong with the engine's row `new` of classes.csv."""
    if new is None:
        return "missing"
    if old["status"] == "open":
        return None
    if new["status"] == "open":
        return "lost"
    if new["status"] != old["status"]:
        return "other"
    named = differential(old["detail"]) if old["status"] == "dies" else None
    if named is None:
        return None
    y = 0
    for term in named[1]:
        if term not in vectors:
            return "page"
        y ^= vectors[term]
    good = new["open_pages"] == named[0] and str(y) in new["value"].split()
    return None if good else "page"


def lowest(engine: Iterable[Row]) -> dict[tuple[str, str, str], Row]:
    """The row of each generator with the highest power of tau: for a tau-free one, what the engine knows classically."""
    out: dict[tuple[str, str, str], Row] = {}
    for r in engine:
        g = r["stem"], r["filtration"], r["index"]
        if g not in out or int(r["tau_power"]) > int(out[g]["tau_power"]):
            out[g] = r
    return out


def compare(
    ledger: Iterable[Row],
    classes: Iterable[Row],
    engine: Iterable[Row],
    max_stem: int,
) -> tuple[Counter[str], list[str]]:
    listed = {r["class"]: r for r in classes}
    vectors = {k: int(r["vector"]) for k, r in listed.items()}
    low = lowest(engine)
    count, faults = Counter[str](), []
    for old in ledger:
        if int(old["stem"]) > max_stem:
            continue
        key = name(old)
        new = listed.get(key)
        wrong = fault(old, new, vectors)
        g = old["stem"], old["filtration"], old["index"]
        if wrong is None and old["classical"] in ("survives", "dies"):
            there = low[g]["status"] if g in low else ""
            wrong = None if there == old["classical"] else "classical"
        if wrong:
            faults.append(f"{wrong}: {key}, {old['status']} {old['detail']}")
        count["classes"] += 1
        count[wrong or "as in the ledger"] += 1
        if old["status"] == "open" and new:
            count[f"open in the ledger, {new['status']} in the engine"] += 1
    return count, faults


def rows_of(path: Path) -> list[dict[str, str]]:
    with path.open() as fh:
        return list(csv.DictReader(fh))


def main() -> None:
    ap = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    ap.add_argument("--ledger", type=Path, required=True)
    ap.add_argument("--engine", type=Path, required=True)
    ap.add_argument("--max-stem", type=int, default=90)
    args = ap.parse_args()
    count, faults = compare(
        rows_of(args.ledger),
        rows_of(args.engine / "classes.csv"),
        rows_of(args.engine / "ledger.csv"),
        args.max_stem,
    )
    print(json.dumps(count, indent=1))
    if not count["classes"]:
        sys.exit("nothing to compare")
    if faults:
        print(*faults[:20], sep="\n")
        sys.exit(f"{len(faults)} faults: the engine lacks what the ledger has")


if __name__ == "__main__":
    main()
