"""One stem of the sphere, class by class: what is forced, what is open, and what a person would answer.

The ledger of `scripts/cofibre_transport.py` says what our own programs force. This turns one stem of it into
a readable account, adds the published names and the published bound where they exist, and **marks every line
with what it rests on**, because the two are not independent: `data/ext/stem-bounds-2.json` is built from the
same algebraic Novikov data the transport reads, so where our ledger and that bound agree, the agreement
confirms neither.

Published input is marked as such and never silently mixed with ours.

    uv run python scripts/stem_report.py --ledger LEDGER.csv --stem 91 --out REPORT.md
"""

from __future__ import annotations

import argparse
import csv
import json
from collections import Counter, defaultdict
from collections.abc import Callable
from pathlib import Path

type Row = dict[str, str]


def read_ledger(path: Path, stem: int) -> dict[int, list[Row]]:
    """The tau-free classes of the stem and the one above it, by stem, in filtration order."""
    out: dict[int, list[Row]] = defaultdict(list)
    with path.open() as fh:
        for r in csv.DictReader(fh):
            if r["tau_power"] != "0" or r["classical"] == "-":
                continue
            n = int(r["stem"])
            if n in (stem, stem + 1):
                out[n].append(r)
    for rows in out.values():
        rows.sort(key=lambda r: (int(r["filtration"]), int(r["index"])))
    return out


def read_names(path: Path) -> tuple[dict[tuple[int, int, int], str], int]:
    """The published names, with the stem at which they stop."""
    d = json.loads(path.read_text())
    names = {(r[0], r[1], r[2]): r[3] for r in d["rows"]}
    return names, int(d["last_stem"])


def read_bound(path: Path, stem: int) -> tuple[int, int] | None:
    for row in json.loads(path.read_text())["rows"]:
        if row[0] == stem:
            return int(row[1]), int(row[2])
    return None


def open_pages(r: Row) -> list[int]:
    """The pages on which a differential out of this class is still possible.

    This is the ledger's own `open_pages`, which has already dropped the pages whose target cannot lie in
    ker i and the pages rule T1- excludes. Listing instead every nonzero filtration a d_r could reach says
    almost nothing: for most classes of stem 91 that is two dozen filtrations.
    """
    cell = r.get("open_pages", "")
    if not cell or cell == "all":
        return []
    return [int(x) for x in cell.split(",")]


def describe_line(r: Row, name: str | None) -> str:
    detail = r["detail"] or "--"
    rests = r["rests_on"] or "nothing is concluded"
    return (
        f"| {r['filtration']}.{r['index']} | {name or '--'} | {r['status']}/{r['rule']} "
        f"| {r['classical']} | {detail} | {rests} |"
    )


def questions(
    add: Callable[[str], None],
    rows: list[Row],
    names: dict[tuple[int, int, int], str],
    stem: int,
) -> None:
    """One question per open class, in the form someone who knows the literature could act on."""
    add("## The questions a person would have to answer\n")
    add(
        'These are not restatements of "this is open": each names the class, the pages still in play '
        "after our rules, and what would settle it.\n"
    )
    for r in rows:
        if r["classical"] != "open":
            continue
        nm = names.get((int(r["stem"]), int(r["filtration"]), int(r["index"])))
        f = int(r["filtration"])
        tg = open_pages(r)
        if r["status"] != "open":
            where = (
                "it is forced to die motivically, so the question is only whether the target is really "
                "tau-torsion, which is what makes it classically open"
            )
        elif not tg:
            where = (
                f"no page is left on which it could support a differential, so only a differential from "
                f"stem {stem + 1} can kill it"
            )
        elif len(tg) == 1:
            where = (
                f"the only page left is d_{tg[0]}: one differential settles it"
            )
        else:
            where = "the pages left are " + ", ".join(f"d_{q}" for q in tg)
        add(
            f"- **{f}.{r['index']}{f' ({nm})' if nm else ''}**: {where}. Our reason stops at "
            f"`{r['rule']}`{': ' + r['detail'] if r['detail'] else ''}."
        )
    add("")


def build(args: argparse.Namespace) -> str:
    stem = args.stem
    by_stem = read_ledger(args.ledger, stem)
    rows, above = by_stem.get(stem, []), by_stem.get(stem + 1, [])
    names, last_named = read_names(args.names)
    bound = read_bound(args.bounds, stem)
    verdicts = Counter(r["classical"] for r in rows)
    leans = Counter(r["rests_on"] for r in rows if r["classical"] != "open")

    out: list[str] = []
    add = out.append
    add(f"# Stem {stem} of the sphere, class by class\n")
    add(
        f"From `{args.ledger.name}`, the tau-free generators only: those are the classes that survive inverting "
        f"tau, and so the ones that bear on the classical stem. **{len(rows)} classes**, in filtrations "
        f"{min(int(r['filtration']) for r in rows)} to {max(int(r['filtration']) for r in rows)}.\n"
    )
    add("## What our own programs settle\n")
    add(
        f"Classically: **{verdicts['dies']} die, {verdicts['survives']} survive, {verdicts['open']} are "
        f"open.** So on our data alone at most {verdicts['survives'] + verdicts['open']} classes can be left "
        f"in stem {stem}.\n"
    )
    if bound:
        add(
            f"`data/ext/stem-bounds-2.json` (**published data**) gives {bound[0]} after its d_2 and a bound "
            f"of **{bound[1]}**. The gap is the published d_2 and d_3, which that file uses and the ledger "
            f"does not.\n"
        )
        add(
            f"**The two are not independent.** Of the {sum(leans.values())} classes our programs decide "
            f"classically, {leans['ext+algnov+maps']} rest on the algebraic Novikov data that the bound is "
            f"also built from"
            + (
                f", and {leans['ext']} on Ext alone"
                if leans["ext"]
                else ", and not one on Ext alone"
            )
            + f". So where the ledger and the bound of {bound[1]} agree, the agreement confirms neither: "
            f"they are two readings of the same computation.\n"
        )
    add("## The classes\n")
    add("| class | name | motivic | classical | what forces it | rests on |")
    add("|---|---|---|---|---|---|")
    for r in rows:
        key = (int(r["stem"]), int(r["filtration"]), int(r["index"]))
        add(describe_line(r, names.get(key)))
    add("")
    if stem > last_named:
        add(
            f"The published names stop at stem {last_named}, so none are given above.\n"
        )
    else:
        add(
            f"Names are the published ones (**published data**, Isaksen, Wang and Xu through stem "
            f"{last_named}); a dash means that file names no class there, and none is invented here.\n"
        )
    add("### Where the motivic and the classical verdict differ\n")
    differ = [
        r for r in rows if r["status"] == "dies" and r["classical"] == "open"
    ]
    add(
        f"**{len(differ)} classes are forced to die motivically but are classically open**, because the "
        f"target of the forced differential is tau-torsion and vanishes when tau is inverted. Reading the "
        f"motivic column as the classical answer would be wrong for exactly these: "
        + ", ".join(f"{r['filtration']}.{r['index']}" for r in differ)
        + ".\n"
    )
    add("## What is still possible\n")
    still = {
        (int(r["filtration"]), int(r["index"])): open_pages(r)
        for r in rows
        if r["classical"] == "open" and r["status"] == "open"
    }
    single = [k for k, v in still.items() if len(v) == 1]
    add(
        f"**Out of stem {stem}.** The pages still possible per open class, after dropping those whose "
        f"target cannot lie in ker i:\n"
    )
    for (f, i), pages in sorted(still.items()):
        add(
            f"- {f}.{i} -> "
            + (
                ", ".join(f"d_{q}" for q in pages)
                or "no page is left, yet the class is not closed"
            )
        )
    add("")
    if single:
        add(
            "**Where one page is left**, the question is a single differential and nothing more: "
            + ", ".join(
                f"{f}.{i} (d_{still[f, i][0]})" for f, i in sorted(single)
            )
            + ". These are the cheapest to settle.\n"
        )
    ins = {
        (int(r["filtration"]), int(r["index"])): open_pages(r)
        for r in above
        if r["classical"] == "open" and r["status"] == "open"
    }
    landing = sorted({(f, i, q) for (f, i), ps in ins.items() for q in ps})
    add(
        f"**Into stem {stem} from stem {stem + 1}.** Stem {stem + 1} has "
        f"{sum(1 for r in above if r['classical'] == 'open')} classically open classes, and a differential "
        f"out of one of them lands here. The sources still in play, with the page each could use: "
        + (", ".join(f"{f}.{i} by d_{q}" for f, i, q in landing[:40]) or "none")
        + (", and more" if len(landing) > 40 else "")
        + ".\n"
    )
    questions(add, rows, names, stem)
    return "\n".join(out)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--ledger", type=Path, required=True)
    ap.add_argument("--stem", type=int, required=True)
    ap.add_argument(
        "--names", type=Path, default=Path("data/ext/names-c-2.json")
    )
    ap.add_argument(
        "--bounds", type=Path, default=Path("data/ext/stem-bounds-2.json")
    )
    ap.add_argument("--out", type=Path)
    args = ap.parse_args()
    text = build(args)
    if args.out:
        args.out.write_text(text)
        print(f"written {args.out}")
    else:
        print(text)


if __name__ == "__main__":
    main()
