"""The blind test of `scripts/stems/cofibre_transport.py` against Isaksen, Wang and Xu.

    uv run python scripts/stems/cofibre_blind_test.py --cofibre DIR --reference DIR [--max-stem 90]

The published C-motivic Adams differentials of the sphere (Zenodo 6987157, `Adams-motivic-E*.csv`) are **not** an
input to `cofibre_transport.py`; here they are read for the first time, to see whether anything the transport calls
forced contradicts them, and what share of theirs it forces.

The dictionary between their names and the atlas's classes runs through the cofibre: their chart of the algebraic
Novikov spectral sequence names a class of the cofibre by the sphere name whose image under the bottom cell it is,
and `published-names.csv` of `algnov` matched those names to its own classes from degrees, products and the
differentials *of the cofibre*. No differential of the sphere enters the dictionary either.
"""

from __future__ import annotations

import argparse
import csv
import json
import re
from collections import defaultdict
from collections.abc import Collection
from pathlib import Path
from typing import Any

PAGES = [
    ("Adams-motivic-E2.csv", 2),
    ("Adams-motivic-E3.csv", 3),
    ("Adams-motivic-E4.csv", 4),
    ("Adams-motivic-E5.csv", 5),
    ("Adams-motivic-E6.csv", 6),
]


type Gen = tuple[int, int, int]  # stem, Adams filtration, index
type Key = tuple[
    int, int, int, int
]  # the ledger's key: generator and power of tau
type Ledger = dict[Key, tuple[str, str, str]]  # status, rule, detail
type Table = dict[Gen, tuple[int, int]]  # weight and tau-torsion order
type Diffs = dict[
    str, tuple[int, str, int]
]  # published name -> page, target, power of tau


def gen_of(text: str) -> Gen:
    """`62.16.0` as a generator of Ext over A_C."""
    n, f, i = (int(x) for x in text.split("."))
    return (n, f, i)


def read_table(path: Path) -> Table:
    """Each generator's weight and tau-torsion order (0 for a free one)."""
    import gzip

    out = {}
    with gzip.open(path, "rt") as fh:
        for r in csv.DictReader(fh):
            key = (int(r["stem"]), int(r["filtration"]), int(r["index"]))
            out[key] = (int(r["weight"]), int(r["tau_torsion"] or 0))
    return out


def read_ledger(path: Path) -> Ledger:
    out: Ledger = {}
    for r in csv.DictReader(path.open()):
        key = (
            int(r["stem"]),
            int(r["filtration"]),
            int(r["index"]),
            int(r["tau_power"]),
        )
        out[key] = (r["status"], r["rule"], r["detail"])
    return out


def read_dictionary(cofibre: Path) -> dict[str, tuple[int, int, int]]:
    """Published sphere name -> the atlas's generator, through the bottom cell."""
    by_class: dict[str, Gen | None] = {}
    for r in csv.DictReader((cofibre / "bottom-cell-full.csv").open()):
        if r["choices"] != "1":
            continue
        key = r["image"].strip()
        g = gen_of(r["class"])
        if key in by_class:
            by_class[key] = None  # two generators with the same image: unusable
        else:
            by_class[key] = g
    names: dict[str, Gen] = {}
    for r in csv.DictReader((cofibre / "published-names.csv").open()):
        if r["cell"] != "B" or r["choices"] != "1":
            continue
        got = by_class.get(r["class"].strip())
        if got is not None:
            names[r["name"]] = got
    return names


def read_published(
    reference: Path, max_stem: int
) -> tuple[Diffs, set[str], dict[int, set[str]]]:
    """Their differentials by source name, and the names that survive to E_infinity."""
    diffs: Diffs = {}
    present: dict[int, set[str]] = defaultdict(set)
    for fname, page in PAGES:
        path = reference / fname
        if not path.exists():
            continue
        for r in csv.DictReader(path.open()):
            if int(r["stem"]) > max_stem:
                continue
            present[page].add(r["name"])
            if r["drtarget"].strip():
                # `drinfo` is the power of tau in the target: d_r(x) = tau^p * (drtarget).
                info = r["drinfo"].strip()
                power = (
                    0
                    if not info
                    else (
                        1
                        if info == "t"
                        else int(info[1:])
                        if info[0] == "t" and info[1:].isdigit()
                        else -1
                    )
                )
                diffs.setdefault(
                    r["name"], (int(page), r["drtarget"].strip(), power)
                )
    survivors: set[str] = set()
    inf = reference / "Adams-motivic-Einfty.csv"
    if inf.exists():
        for r in csv.DictReader(inf.open()):
            if int(r["stem"]) <= max_stem:
                survivors.add(r["name"])
    return diffs, survivors, present


def forced_kernel(
    ledger: Ledger, table: Table, deg: tuple[int, int, int, int]
) -> bool:
    """Is some class of Ext at `deg` forced to die, yet a *sum* of such classes forced to survive?

    A published name holds only up to the other generators of the same weight and tau-torsion, so the published
    class is a vector in that span, not a chosen generator. The span has the tau-multiples of generators of higher weight
    too: h1 h6 d0 at (78, 6) is the generator 78.6.1 plus tau times 78.6.0, as the products show. The transport's differential is linear, so the
    published class can still be a permanent cycle when each generator of the span dies: it is then the sum.
    This returns True when the span's forced differential has a nonzero kernel.

    Only a dependence among the targets is looked for, which is sound but not complete: a kernel that needs
    three or more generators with pairwise different targets is not found, so a "contradiction" here is a
    report to check by hand, not a verdict.
    """
    n, f, w, t = deg
    rows: list[frozenset[str]] = []
    for (gn, gf, gi, j), (status, _rule, detail) in ledger.items():
        if (gn, gf) != (n, f):
            continue
        wt = table.get((gn, gf, gi))
        if wt is None:
            continue
        gw, gt = wt
        if gw - j != w:
            continue
        gt = gt and gt - j
        # A generator of a cyclic summand is well defined only modulo the summands of the same degree that a
        # power of tau kills no later: free (t = 0) counts as later than every finite order.
        if not (gt == t or (t == 0 and gt > 0) or (t > 0 and 0 < gt <= t)):
            continue
        if status == "dies" and detail.startswith("d_") and " = " in detail:
            rows.append(frozenset(detail.split(" = ", 1)[1].split(" + ")))
        else:
            return True  # a generator of the span that is not forced to die: the span is not all killed
    # Over F2 the kernel of the map sending each generator to its target is nonzero exactly when the targets
    # are linearly dependent, and two equal targets are the simplest dependence.
    seen: dict[frozenset[str], int] = {}
    for r in rows:
        seen[r] = seen.get(r, 0) + 1
    return any(c > 1 for c in seen.values()) or frozenset() in seen


def compare_multiples(
    ledger_path: Path, reference: Path, max_stem: int
) -> dict[str, Any]:
    """Rule H against the charts from E_3 on, which name tau-multiples: `t^2 e0 g`.

    The names are those of `data/ext/names-c-2.json`, right up to tau-multiples and classes that a smaller power of tau
    kills; so a target counts as the same if it differs from theirs by such classes only.
    """
    root = Path(__file__).resolve().parents[2] / "data/ext"
    table = read_table(root / "motivic-c-large.csv.gz")
    names = {
        (n, f, name): (n, f, i)
        for n, f, i, name in json.loads(
            (root / "names-c-2.json").read_text(encoding="utf-8")
        )["rows"]
    }
    ours: dict[Key, tuple[int, list[tuple[Gen, int]]]] = {}
    for r in csv.DictReader(ledger_path.open()):
        if "H" in r["rule"].split("+") and int(r["stem"]) <= max_stem:
            page, _, target = r["detail"].partition("(x) = ")
            terms = []
            for t in target.split(" + "):
                g, _, power = t.partition("*tau^")
                terms.append((gen_of(g), int(power or 0)))
            key = tuple(
                int(r[c]) for c in ("stem", "filtration", "index", "tau_power")
            )
            ours[key[0], key[1], key[2], key[3]] = int(page[2:]), terms
    same = named = 0
    wrong: list[Any] = []
    for fname, page in PAGES[1:]:
        for r in csv.DictReader((reference / fname).open()):
            n, f = int(r["stem"]), int(r["Adams filtration"])
            m = re.fullmatch(r"t(?:\^(\d+))? (.*)", r["name"])
            if not r["drtarget"] or not m or (n, f, m[2]) not in names:
                continue
            g = names[n, f, m[2]]
            mine = ours.get((*g, int(m[1] or 1)))
            if mine is None:
                continue
            named += 1
            theirs = names.get((n - 1, f + page, r["drtarget"]))
            info = r["drinfo"].strip()
            power = 0 if not info else 1 if info == "t" else int(info[1:])
            if mine[0] != page:
                wrong.append((r["name"], n, f, mine, page))
            elif theirs is not None:
                rest = [t for t in mine[1] if t != (theirs, power)]
                if len(rest) == len(mine[1]) or any(
                    not table[t][1] for t, _ in rest
                ):
                    wrong.append((r["name"], n, f, mine, r["drtarget"]))
                else:
                    same += 1
    return {
        "rule H: differentials in range": len(ours),
        "rule H: named in the charts": named,
        "rule H: the same page and target": same,
        "rule H: a different page or target": wrong,
    }


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--cofibre", type=Path, required=True)
    ap.add_argument("--reference", type=Path, required=True)
    ap.add_argument("--ledger", type=Path, required=True)
    ap.add_argument("--max-stem", type=int, default=90)
    args = ap.parse_args()

    ledger = read_ledger(args.ledger)
    table = read_table(Path("data/ext/motivic-c-large.csv.gz"))
    names = read_dictionary(args.cofibre)
    diffs, survivors, present = read_published(args.reference, args.max_stem)

    report = fresh_report(names, diffs)
    twice = {
        n.removesuffix(" again")
        for here in present.values()
        for n in here
        if n.endswith(" again")
    }
    compare(
        report, ledger, names, table, diffs, survivors, args.max_stem, twice
    )
    report |= compare_multiples(args.ledger, args.reference, args.max_stem)
    print(json.dumps(report, indent=1))


def fresh_report(names: dict[str, Gen], diffs: Diffs) -> dict[str, Any]:
    return {
        "names in the dictionary": len(names),
        "their differentials with a named source in range": 0,
        "of those, we force the source to die": 0,
        "of those, with the same page and target": 0,
        "of those, the same up to tau-multiples": 0,
        "of those, another page, but the name has two rows": 0,
        "of those, a different target": [],
        "of those, a different page": [],
        "of those, their target is not in the dictionary": 0,
        "of those, we call the source open": 0,
        "CONTRADICTION we call it permanent, they kill it": [],
        "their differentials in range, all told": sum(
            1 for n, (p, t, q) in diffs.items() if True
        ),
        "their survivors with a name in the dictionary": 0,
        "of those, we force survival": 0,
        "of those, the name is ambiguous and a sum of them survives": 0,
        "CONTRADICTION we kill it, they do not": [],
    }


def compare_differential(
    report: dict[str, Any],
    names: dict[str, Gen],
    name: str,
    theirs: tuple[int, str, int],
    ours: str,
    twice: Collection[str],
) -> None:
    """Page and target, where the ledger names them."""
    page, target, power = theirs
    named = re.match(r"d_(\d+)\(x\) = (.*)", ours)
    if named is None:
        return
    if int(named[1]) != page:
        if name in twice:
            report["of those, another page, but the name has two rows"] += 1
        else:
            report["of those, a different page"].append(
                {"name": name, "theirs": page, "ours": ours}
            )
        return
    tg = names.get(target)
    if tg is None or power < 0:
        report["of those, their target is not in the dictionary"] += 1
        return
    want = written(tg, power)
    rest = [t for t in named[2].split(" + ") if t != want]
    if named[2] == want:
        report["of those, with the same page and target"] += 1
    elif want in named[2].split(" + ") and all("*tau^" in t for t in rest):
        # their names come from the cofibre of tau, which does not see these
        report["of those, the same up to tau-multiples"] += 1
    else:
        report["of those, a different target"].append(
            {"name": name, "theirs": f"tau^{power} {target}", "ours": ours}
        )


def written(g: Gen, power: int) -> str:
    return f"{g[0]}.{g[1]}.{g[2]}" + (f"*tau^{power}" if power else "")


def compare(
    report: dict[str, Any],
    ledger: Ledger,
    names: dict[str, Gen],
    table: Table,
    diffs: Diffs,
    survivors: set[str],
    max_stem: int,
    twice: Collection[str] = (),
) -> None:
    """Fill `report` from the published tables. `twice` has the names that stand for two classes there."""
    for name, (page, target, _) in diffs.items():
        g = names.get(name)
        if g is None or g[0] > max_stem:
            continue
        v = ledger.get((*g, 0))
        if v is None:
            continue
        report["their differentials with a named source in range"] += 1
        if v[0] == "dies":
            report["of those, we force the source to die"] += 1
            compare_differential(report, names, name, diffs[name], v[2], twice)
        elif v[0] == "survives":
            report["CONTRADICTION we call it permanent, they kill it"].append(
                {
                    "name": name,
                    "class": list(g),
                    "their page": page,
                    "their target": target,
                    "our rule": v[1],
                    "our reason": v[2],
                }
            )
        else:
            report["of those, we call the source open"] += 1

    for name in survivors:
        g = names.get(name)
        if g is None or g[0] > max_stem:
            continue
        v = ledger.get((*g, 0))
        if v is None:
            continue
        report["their survivors with a name in the dictionary"] += 1
        if v[0] == "survives":
            report["of those, we force survival"] += 1
        elif v[0] == "dies":
            wt = table.get(g)
            if wt is not None and forced_kernel(
                ledger, table, (g[0], g[1], wt[0], wt[1])
            ):
                report[
                    "of those, the name is ambiguous and a sum of them survives"
                ] += 1
            else:
                report["CONTRADICTION we kill it, they do not"].append(
                    {
                        "name": name,
                        "class": list(g),
                        "our rule": v[1],
                        "our reason": v[2],
                    }
                )


if __name__ == "__main__":
    main()
