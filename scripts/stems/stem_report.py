"""One stem of the sphere, class by class: which classes the published bound leaves, and what could still happen to them.

    uv run python scripts/stems/stem_report.py --ledger LEDGER.csv --stem 91 --reference REF --algnov algnov-180.csv \\
        [--cofibre DIR] [--lwx S0_AdamsE2_ss.csv] [--closing NOTE.md] --out REPORT.md

The ledger is that of `scripts/stems/cofibre_transport.py`. The reduction to the bound is `scripts/tables/ext_bounds.py`, run here and
split by filtration; REF and algnov-180.csv are its inputs. --cofibre lets the report work out the pages left for a
tau-multiple that the ledger does not list. --lwx is the sphere's table in the data set of Lin, Wang and Xu (Zenodo
14272279); it is compared with our d_2 and d_3 before anything is read from it. --closing is written by hand.

Three rules, each after a mistake made here:
- A class is named only if the published E_3 page leaves as many names in its bidegree as there are dimensions.
- `open_pages` of the ledger is about the first *motivic* differential. If its target is tau-torsion, a multiple of the
  class lives on, so these pages never bound the classical differentials. Those are read off the classical pages.
- A multiple tau^k x that the ledger does not list is missing from the listing, not from Ext.
"""

from __future__ import annotations

import argparse
import csv
import json
import sys
from collections import Counter, defaultdict
from collections.abc import Callable
from pathlib import Path

import cofibre_transport as ct

sys.path.insert(1, str(Path(__file__).resolve().parents[1] / "tables"))

import ext_bounds as eb

type Row = dict[str, str]
type Bideg = tuple[int, int]
type Gen = tuple[int, int, int]
type Add = Callable[[str], None]
type Elements = dict[tuple[int, int, int, int], Row]


# ---- input
def read_ledger(
    path: Path, stem: int
) -> tuple[dict[Bideg, list[Row]], Elements]:
    """The tau-free generators of `stem` and the next one by bidegree, and every row of both by element."""
    free: dict[Bideg, list[Row]] = defaultdict(list)
    every: Elements = {}
    with path.open() as fh:
        for r in csv.DictReader(fh):
            n, f = int(r["stem"]), int(r["filtration"])
            if n not in (stem, stem + 1):
                continue
            every[n, f, int(r["index"]), int(r["tau_power"])] = r
            if r["tau_power"] == "0" and r["classical"] != "-":
                free[n, f].append(r)
    return free, every


def read_names(path: Path) -> dict[Gen, str]:
    return {
        (r[0], r[1], r[2]): r[3] for r in json.loads(path.read_text())["rows"]
    }


def read_chart(path: Path) -> dict[Bideg, list[Row]]:
    """A page of the published chart. A class with two lines drawn from it is listed twice, the second time "again"."""
    out: dict[Bideg, list[Row]] = defaultdict(list)
    for r in eb.rows(path):
        if not r["name"].endswith(" again"):
            out[eb.bideg(r)].append(r)
    return out


def read_lwx(path: Path) -> dict[Bideg, list[Row]]:
    out: dict[Bideg, list[Row]] = defaultdict(list)
    with path.open(encoding="utf-16") as fh:
        for r in csv.DictReader(fh):
            out[int(r["stem"]), int(r["s"])].append(r)
    return out


def lwx_page(level: int) -> tuple[str, int]:
    """Notation 3.5 of arXiv 2412.10876: 9000 a permanent cycle, below 5000 the target of d_level, else the source of
    d_(10000 - level)."""
    if level == 9000:
        return "permanent", 0
    return ("target", level) if level < 5000 else ("source", 10000 - level)


def open_pages(r: Row) -> list[int]:
    """The pages the ledger leaves for the first motivic differential; "all" means that it narrowed nothing."""
    cell = r.get("open_pages") or ""
    return [int(x) for x in cell.split(",")] if cell not in ("", "all") else []


def pages_text(pages: list[int]) -> str:
    return ", ".join(f"d_{q}" for q in pages) or "none"


# ---- the classical pages
def fourth_page(b: eb.Bounds, stem: int) -> dict[int, int]:
    """dim E_4 by filtration; exact only where no d_3 near it is undecided, which `build` checks."""
    out = {}
    for (n, f), q in b.E.items():
        if n == stem:
            d = q.d - b.r3[n, f] - b.r3[n + 1, f - 3]
            if d:
                out[f] = d
    return dict(sorted(out.items()))


def left_names(e3: dict[Bideg, list[Row]], k: Bideg, dim: int) -> list[str]:
    """The published names of E_3 that no published d_3 touches, if there are exactly `dim` of them."""
    hit = {
        r["drtarget"]
        for r in e3.get((k[0] + 1, k[1] - 3), [])
        if r["drinfo"] == "3"
    }
    names = [
        r["name"]
        for r in e3.get(k, [])
        if r["drinfo"] != "3" and r["name"] not in hit
    ]
    return names if len(names) == dim else []


def unexplained(
    e4: dict[int, int],
    e3: dict[Bideg, list[Row]],
    einf: dict[Bideg, list[Row]],
    stem: int,
) -> list[int]:
    """Filtrations of `stem` with a class on E_4 that neither survives nor supports a later published differential.
    Something from stem + 1 has to hit it, if the published chart of `stem` is complete."""
    out = []
    for f, d in e4.items():
        later = sum(
            r["drinfo"].isdigit() and int(r["drinfo"]) > 3
            for r in e3.get((stem, f), [])
        )
        out += [f] * (d - later - len(einf.get((stem, f), [])))
    return out


# ---- the sections
def reduction(
    add: Add, b: eb.Bounds, stem: int, e2: dict[Bideg, list[Row]]
) -> None:
    add("## From Ext to the bound\n")
    add(
        "Published data: the classical Ext and its d_2 (Zenodo 8021736) and the d_3 of Isaksen, Wang and Xu (6987157), "
        "with the weights of our Ext over C, as `scripts/tables/ext_bounds.py` combines them. Run again here.\n"
    )
    add(
        "| filtration | Ext | d_2 out | d_2 in | after d_2 | d_3 out | d_3 in | longer | left |"
    )
    add("|---|---|---|---|---|---|---|---|---|")
    total = [0] * 8
    for f in sorted(k[1] for k in b.dim if k[0] == stem):
        k = stem, f
        o2, i2 = b.r2[k], b.r2[stem + 1, f - 2]
        o3, i3 = b.r3[k], b.r3[stem + 1, f - 3]
        longer = b.s[k] - o2 - o3
        after = b.dim[k] - o2 - i2
        row = [
            b.dim[k],
            o2,
            i2,
            after,
            o3,
            i3,
            longer,
            after - o3 - i3 - longer,
        ]
        total = [x + y for x, y in zip(total, row, strict=True)]
        add(f"| {f} | " + " | ".join(str(x) if x else "" for x in row) + " |")
    add("| all | " + " | ".join(f"**{x}**" for x in total) + " |\n")
    if (total[3], total[7]) != (b.after_d2[stem], b.bound[stem]):
        add(
            f"The bound is {b.bound[stem]}: the rest is differentials from stem {stem + 1} whose length the count from "
            f"the cofibre does not give.\n"
        )
    add("The differentials, with the names of the published E_2 chart:\n")
    for page, rank in ((2, b.r2), (3, b.r3)):
        for n in (stem, stem + 1):
            found = []
            for (m, f), rs in sorted(e2.items()):
                here = [r for r in rs if m == n and r["drinfo"] == str(page)]
                if m == n and len(here) != rank[m, f]:
                    found.append(
                        f"({m},{f}): rank {rank[m, f]}, which the chart does not name"
                    )
                else:
                    found += [
                        f"({m},{f}) {r['name']} → {r['drtarget']}" for r in here
                    ]
            add(
                f"- d_{page} out of stem {n}: "
                + ("; ".join(found) or "none")
                + "."
            )
    add("")


def later_published(
    rs: list[Row],
    stem_above: dict[Bideg, list[Row]],
    k: Bideg,
    names: list[str],
) -> str:
    """What the published charts draw on or into the classes `names` after d_3."""
    out = []
    for r in rs:
        if r["name"] in names and r["drinfo"] not in ("", "2", "3"):
            q = r["drinfo"]
            out.append(
                f"{'possible, open there' if q.startswith('p') else f'd_{q}'} → {r['drtarget']}"
            )
    for (_n, f), above in stem_above.items():
        out += [
            f"hit by d_{r['drinfo']} of ({k[0] + 1},{f}) {r['name']}"
            for r in above
            if r["drinfo"] == str(k[1] - f) and r["drtarget"] in names
        ]
    return "; ".join(out) or "nothing"


def lwx_text(rs: list[Row], stem: int, f: int) -> str:
    out = []
    for r in rs:
        kind, q = lwx_page(int(r["level"]))
        if kind == "permanent":
            out.append("permanent cycle, not hit")
        elif q > 3 and kind == "source":
            out.append(
                f"d_{q} into ({stem - 1},{f + q})"
                + (", value open" if r["diff"] == "[NULL]" else "")
            )
        elif q > 3:
            out.append(f"hit by d_{q} from ({stem + 1},{f - q})")
    return "; ".join(out) or "nothing after d_3"


def the_classes_left(add: Add, d: Data) -> None:
    b, stem = d.b, d.stem
    below, here, above = (fourth_page(b, n) for n in (stem - 1, stem, stem + 1))
    add(f"## The {sum(here.values())} that can be left\n")
    add(
        f"Every d_2 and d_3 into and out of stem {stem} is decided, so the pages below start at 4. *Out*: pages r with a class "
        f"on E_4 in ({stem - 1}, f + r). *In*: classes on E_4 of stem {stem + 1} at least 4 filtrations lower, without "
        f"filtrations where our ledger proves every class permanent. Both lists only say that source and target exist; where a d_3 from stem {stem + 2} is undecided, "
        f"the dimension in stem {stem + 1} is an upper bound.\n"
    )
    forced: list[int] = []
    if stem - 1 <= eb.KNOWN:
        forced = unexplained(below, d.e3, d.einf, stem - 1)
    above_rows = {k: v for k, v in d.e3.items() if k[0] == stem + 1}
    add(
        "| filtration | class | published charts after d_3 | Lin, Wang and Xu |"
    )
    add("|---|---|---|---|")
    for f, dim in here.items():
        k = stem, f
        names = left_names(d.e3, k, dim)
        drawn = later_published(d.e3.get(k, []), above_rows, k, names)
        table_says = lwx_text(d.lwx[k], stem, f) if d.lwx else "not read"
        add(
            f"| {f} | {', '.join(names) or f'dimension {dim}'} | {drawn} | {table_says} |"
        )
    add("")
    for f, dim in here.items():
        k = stem, f
        names = left_names(d.e3, k, dim)
        add(
            f"### Filtration {f}: {', '.join(names) or f'dimension {dim}, class not determined'}\n"
        )
        for r in d.free[k]:
            if r["classical"] == "dies":
                continue
            nm = d.names.get((stem, f, int(r["index"])), "no name")
            pages = (
                f", first motivic differential {pages_text(open_pages(r))}"
                if r["status"] == "open"
                else ""
            )
            add(
                f"- our ledger, {f}.{r['index']} ({nm}): {r['status']} by {r['rule']}{pages}"
            )
        add(f"- out: {pages_text([g - f for g in below if g - f >= 4])}")
        if stem - 1 <= eb.KNOWN:
            add(
                f"- out, if the published stem {stem - 1} is complete: {pages_text([g - f for g in sorted(set(forced)) if g - f >= 4])}"
            )
        add(f"- in: {sources_text(d, above, f)}")
        add("")
    if stem - 1 <= eb.KNOWN:
        add(
            f"**Stem {stem - 1} as a condition.** On its E_4, the classes in filtration {', '.join(map(str, forced)) or 'none'} "
            f"neither survive nor support a differential in the published chart, which claims completeness to stem "
            f"{eb.KNOWN}. So {len(forced)} differentials longer than d_3 must leave stem {stem}, and at most "
            f"{sum(here.values()) - len(forced)} classes survive.\n"
        )


def sources_text(d: Data, above: dict[int, int], f: int) -> str:
    """The sources for one target, on one line."""
    parts = []
    for g in here_sources(d, above, f):
        k = d.stem + 1, g
        label = (
            ", ".join(left_names(d.e3, k, above[g])) or f"dimension {above[g]}"
        )
        parts.append(f"d_{f - g} from ({k[0]},{g}) {label}")
    return "; ".join(parts) or "none"


def here_sources(d: Data, above: dict[int, int], f: int) -> list[int]:
    """Filtrations of the stem above that could hit filtration f by a d_r with r >= 4."""
    out = []
    for g in above:
        ours = d.free[d.stem + 1, g]
        permanent = bool(ours) and all(
            r["classical"] == "survives" for r in ours
        )
        if f - g >= 4 and not permanent:
            out.append(g)
    return out


def torsion_exponent(ext: ct.Ext, detail: str) -> int | None:
    """The k with tau^k y = 0 for the target y of the ledger's `detail`; None if y is not known or not torsion."""
    if " = " not in detail:
        return None
    k = 0
    for term in detail.split(" = ", 1)[1].split(" + "):
        name, _, power = term.partition("*tau^")
        order = ext.torsion.get(ct.gen_of(name))
        if order is None:
            return None
        k = max(k, order - int(power or 0))
    return k


def classical_fate(b: eb.Bounds, k: Bideg, w: int) -> tuple[str, bool]:
    """What the published d_2 and d_3 do to a tau-free generator of weight w, and whether that settles it. Its image is
    known only up to classes of higher weight, so each test has to hold for all of F^w outside F^(w+1)."""
    inside, higher = b.inside(k, w), eb.Span(b.inside(k, w + 1))
    if all(not higher.red(x) for x in b.cycles(inside, k)):
        return (
            "the published d_2 is nonzero on it, whatever is added from higher weight: it dies",
            True,
        )
    if all(not b.B[k].red(x) for x in inside):
        return (
            f"it is hit by the published d_2 out of stem {k[0] + 1}: it dies",
            True,
        )
    if k in b.E and b.r3[k] == b.E[k].d:
        return "d_3 is injective on this bidegree: it dies", True
    pages = [g - k[1] for g in fourth_page(b, k[0] - 1) if g - k[1] >= 4]
    return (
        f"it survives d_2 and d_3; classical pages left: {pages_text(pages)}",
        False,
    )


def tau(k: int) -> str:
    return "τ" if k == 1 else f"τ^{k}"


def multiple_text(d: Data, g: Gen, k: int) -> str:
    """The pages left for tau^k x, where tau^k kills d_2(x): so d_2 is not among them."""
    row = d.every.get((*g, k))
    if row is not None:
        pages = [q for q in open_pages(row) if q > 2]
        return f"the ledger has {tau(k)}x as {row['status']}, first motivic differential {pages_text(pages)}"
    if d.rules is None:
        return f"{tau(k)}x is not listed in the ledger"
    n, f, w = g[0], g[1], d.ext.weight[g] - k
    pages = [
        q
        for q in range(3, n + 2)
        if d.rules.target_in_ker_i((n - 1, f + q, w), q)
    ]
    return (
        f"the ledger does not list {tau(k)}x; the same rule (i({tau(k)}x) = 0, so the target is in ker i) leaves "
        f"{pages_text(pages)} for its first motivic differential"
    )


def motivic_against_classical(add: Add, d: Data) -> None:
    differ = [
        r
        for k, rs in sorted(d.free.items())
        if k[0] == d.stem
        for r in rs
        if r["status"] == "dies" and r["classical"] == "open"
    ]
    if not differ:
        return
    add("## Dead motivically, open classically in our ledger\n")
    add(
        "If the target of the motivic d_2(x) is killed by τ^k, then d_2(τ^k x) = 0 and the classical d_2 of x is zero. The "
        "open question is a longer classical differential, that is, one on τ^k x. Where the ledger does not know d_2(x) "
        "exactly, the τ-free part of d_2(x) decides, and the published d_2 gives it.\n"
    )
    for r in differ:
        g = d.stem, int(r["filtration"]), int(r["index"])
        k = torsion_exponent(d.ext, r["detail"])
        fate, _settled = classical_fate(d.b, g[:2], d.ext.weight[g])
        ours = (
            f"{r['detail']}, killed by {tau(k)}; {multiple_text(d, g, k)}"
            if k is not None
            else "our ledger knows that d_2(x) is nonzero, not its value"
        )
        add(
            f"- **{g[1]}.{g[2]}** ({d.names.get(g, 'no name')}): {ours}. Classically: {fate}."
        )
    add("")


def compare_lwx(add: Add, d: Data) -> None:
    """The table is used only if it has our Ext, our d_2 and, where we decide it, our d_3 in the stems it is read in."""
    if not d.lwx:
        return
    ks = [k for k in d.b.dim if d.stem - 1 <= k[0] <= d.stem + 1]
    for k in ks:
        pages = Counter(lwx_page(int(r["level"])) for r in d.lwx[k])
        same3 = k in d.b.undecided or pages["source", 3] == d.b.r3[k]
        if (
            len(d.lwx[k]) != d.b.dim[k]
            or pages["source", 2] != d.b.r2[k]
            or not same3
        ):
            raise SystemExit(
                f"the table of Lin, Wang and Xu differs from ours in {k}"
            )
    alive = [
        k[1]
        for k in sorted(d.lwx)
        if k[0] == d.stem
        for r in d.lwx[k]
        if r["level"] == "9000"
    ]
    unknown = [
        f"({k[0]},{k[1]}) d_{lwx_page(int(r['level']))[1]}"
        for k in sorted(d.lwx)
        if k[0] in (d.stem, d.stem + 1)
        for r in d.lwx[k]
        if r["diff"] == "[NULL]" and r["level"] != "9000"
    ]
    add("## What Lin, Wang and Xu's data set says\n")
    add(
        f"Published (Zenodo 14272279), machine proofs that we did not run again. In stems {d.stem - 1} to {d.stem + 1} it has "
        f"our dimensions, our ranks of d_2 and our ranks of d_3 in all {len(ks)} bidegrees. It leaves {len(alive)} permanent "
        f"classes not hit, in filtrations {', '.join(map(str, alive))}. Differentials out of stem {d.stem} or {d.stem + 1} "
        f"with a value it leaves open: {', '.join(unknown) or 'none'}.\n"
    )


def table(add: Add, d: Data) -> None:
    add("## All classes in our own ledger\n")
    add(
        "Published differentials are no input here. Index and names as in `data/ext/names-c-2.json`.\n"
    )
    add("| class | name | motivic | classical | reason | rests on |")
    add("|---|---|---|---|---|---|")
    for k, rs in sorted(d.free.items()):
        for r in rs if k[0] == d.stem else []:
            nm = d.names.get((*k, int(r["index"])), "no name")
            add(
                f"| {k[1]}.{r['index']} | {nm} | {r['status']}, {r['rule']} | {r['classical']} | {r['detail'] or 'none'} "
                f"| {r['rests_on'] or 'nothing concluded'} |"
            )
    add("")


class Data:
    """Everything one report reads."""

    def __init__(self, args: argparse.Namespace) -> None:
        self.stem: int = args.stem
        self.free, self.every = read_ledger(args.ledger, args.stem)
        self.names = read_names(args.names)
        self.ext = ct.read_ext(ct.TABLE, args.stem + 1, 10**6)
        charts = args.reference / "6987157"
        self.e2 = read_chart(charts / "Adams-classical-E2.csv")
        self.e3 = read_chart(charts / "Adams-classical-E3.csv")
        self.einf = read_chart(charts / "Adams-classical-Einfty.csv")
        self.b = eb.Bounds(args.reference, eb.KNOWN, args.algnov)
        self.lwx = read_lwx(args.lwx) if args.lwx else None
        self.rules: ct.Rules | None = None
        if args.cofibre:
            co = ct.read_cofibre_new(args.cofibre, args.stem + 1)
            maps = ct.read_maps_new(args.cofibre, self.ext, co, args.stem + 1)
            self.rules = ct.Rules(self.ext, co, maps)


def build(d: Data, closing: str = "") -> str:
    stem = d.stem
    near = sorted(
        k for k in d.b.undecided if stem - 1 <= k[0] <= stem + 1 and k in d.b.E
    )
    if near:
        raise SystemExit(
            f"d_3 is not decided in {near}: the E_4 page used here would be wrong"
        )
    out: list[str] = []
    add = out.append
    add(f"# Stem {stem}, class by class\n")
    reduction(add, d.b, stem, d.e2)
    the_classes_left(add, d)
    compare_lwx(add, d)
    motivic_against_classical(add, d)
    table(add, d)
    if closing:
        add(closing.rstrip() + "\n")
    return "\n".join(out)


def main() -> None:
    ap = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    ap.add_argument("--ledger", type=Path, required=True)
    ap.add_argument("--stem", type=int, required=True)
    ap.add_argument("--reference", type=Path, required=True)
    ap.add_argument("--algnov", type=Path)
    ap.add_argument("--cofibre", type=Path)
    ap.add_argument("--lwx", type=Path)
    ap.add_argument(
        "--names", type=Path, default=Path("data/ext/names-c-2.json")
    )
    ap.add_argument("--closing", type=Path)
    ap.add_argument("--out", type=Path)
    args = ap.parse_args()
    text = build(Data(args), args.closing.read_text() if args.closing else "")
    if args.out:
        args.out.write_text(text)
        print(f"written {args.out}")
    else:
        print(text)


if __name__ == "__main__":
    main()
