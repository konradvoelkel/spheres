"""The 2-primary stable stems 1 to 29 from the atlas's own tables, no source read (SPEC §13.52).

    uv run python scripts/tables/low_stems.py [--check]

Input: Ext over A_C with weights, tau-torsion and products (`data/ext/motivic-c-large.csv.gz`), the differentials of the
cofibre of tau (`data/ext/mod-tau-2.json`), and the names of the classes (`data/ext/names-c-2.json`, a convention: they
decide nothing). Output: `data/ext/low-stems-2.json`.

A differential d_r of the sphere keeps the weight, so d_r(x) is a sum of tau^j y with j = weight(y) - weight(x).
- j = 0: the map i to the cofibre of tau is injective modulo tau, and d_r(i(x)) = i(d_r(x)); the cofibre's table decides.
  The file leaves h1-towers out after their first class. A class whose image is not in the file has its differential by Leibniz
  if it is h1 times a known class. Otherwise it lies in such a tower and has the tower's differential; the program stops if no tower, or
  more than one, passes through its degree.
- j > 0: i does not see the target. In this range each such y is gone before page r; the program stops if one is not.
Over C modulo tau-torsion this is the classical spectral sequence at tau = 1. What survives, with the products by h0, gives
the order of each group and a lower bound for the orders of its generators. That the group is the direct sum
of the h0-towers is not decided here: a hidden extension by 2 is invisible (there is one, in stem 23). Tests compare with the atlas's values.
One differential, into stem 29, comes from the ledger (`LEDGER`). LAST is 29 because from stem 30 on some are open there too.
"""

from __future__ import annotations

import argparse
import csv
import gzip
import json
import sys
from collections import defaultdict
from collections.abc import Callable
from pathlib import Path
from typing import Any

EXT = Path(__file__).resolve().parents[2] / "data" / "ext"
OUT = EXT / "low-stems-2.json"
LAST = 29
# What these tables do not see, with the ledger that does (`cofibre_transport.py`, rule C; research/tau-multiples.md): d_3 at (30, 6) is not
# zero, and (29, 9) is the only class it can hit, by a multiple of tau. The verdict rests on published classical d_2 too.
LEDGER = {(30, 6, 0): (3, (29, 9, 0))}
# h0 times that class: d_2 is linear over h0 and zero on it, so it does not hit (29, 9) either
NO_D2 = {(30, 7, 0)}

type Class = tuple[int, int, int]  # stem, filtration, index


def read() -> tuple[
    dict[Class, dict[str, Any]], dict[Class, tuple[int, Class]]
]:
    """The tau-free classes to stem LAST + 1, and the differentials of the cofibre between images of classes."""
    names = {
        (s, f, i): n
        for s, f, i, n in json.loads((EXT / "names-c-2.json").read_text())[
            "rows"
        ]
    }
    classes: dict[Class, dict[str, Any]] = {}
    with gzip.open(EXT / "motivic-c-large.csv.gz", "rt") as fh:
        for r in csv.DictReader(fh):
            c = (int(r["stem"]), int(r["filtration"]), int(r["index"]))
            if not 0 < c[0] <= LAST + 1 or r["tau_torsion"]:
                continue
            by = {}
            for i, d in enumerate((0, 1, 3)):
                by[i] = [
                    (c[0] + d, c[1] + 1, int(t.split("*")[-1]))
                    for t in r[f"h{i}"].split("+")
                    if t
                ]
            classes[c] = {
                "weight": int(r["weight"]),
                "name": names.get(c),
                "h": by,
            }
    table = json.loads((EXT / "mod-tau-2.json").read_text())
    rows = [dict(zip(table["columns"], r, strict=True)) for r in table["rows"]]

    def image(r: dict[str, Any]) -> Class | None:
        n = r["name"]
        return (
            (r["stem"], r["filtration"], int(n[1:]))
            if n[0] == "i" and n[1:].isdigit()
            else None
        )

    ds: dict[Class, tuple[int, Class]] = {}
    for r in rows:
        if r["page"] and r["stem"] <= LAST + 1 and (x := image(r)):
            y = image(rows[r["target"]])
            if y is None:
                sys.exit(f"low_stems: the target of {x} is no image")
            page = r["page"]
            # the file leaves an h1-tower out after its first class (`goes_on`): the differential goes on by Leibniz
            while x in classes and y in classes:
                ds[x] = (page, y)
                nx, ny = classes[x]["h"][1], classes[y]["h"][1]
                if not (r["goes_on"] and len(nx) == len(ny) == 1):
                    break
                x, y = nx[0], ny[0]
    towers(classes, rows, ds, image)
    for x, (page, y) in LEDGER.items():
        w = classes[x]["weight"]
        possible = [
            c
            for c in classes
            if c[:2] == (x[0] - 1, x[1] + page)
            and classes[c]["weight"] >= w
            and c not in ds
        ]
        if x in ds or possible != [y]:
            sys.exit(f"low_stems: the ledger's d{page} from {x} does not fit")
        ds[x] = (page, y)
    for x in NO_D2:
        if not any(classes[z]["h"][0] == [x] for z in LEDGER):
            sys.exit(f"low_stems: {x} is not h0 times a class of the ledger")
    return classes, ds


def towers(
    classes: dict[Class, dict[str, Any]],
    rows: list[dict[str, Any]],
    ds: dict[Class, tuple[int, Class]],
    image: Callable[[dict[str, Any]], Class | None],
) -> None:
    """The classes whose image is not in the file: each lies in the one h1-tower through its degree, up to the classes shown there."""
    shown = {x for r in rows if (x := image(r))}
    at = defaultdict(list)
    for r in rows:
        at[r["stem"], r["filtration"], r["weight"]].append(r)
    known = shown | set(ds)
    for x in sorted(set(classes) - known):
        known.add(x)
        # h1 times a class that is known: Leibniz
        below = [z for z in known if z in classes and classes[z]["h"][1] == [x]]
        if below:
            if d := next((ds[z] for z in below if z in ds), None):
                up = classes[d[1]]["h"][1] if d[1] in classes else []
                if len(up) > 1:
                    sys.exit(f"low_stems: the target of {x} is a sum")
                if up:
                    ds[x] = (d[0], up[0])
            continue
        w = classes[x]["weight"]
        through = [
            (n, r)
            for n in range(1, x[1])
            for r in at[x[0] - n, x[1] - n, w - n]
            if r["goes_on"]
        ]
        if len(through) != 1 or any(r["page"] for r in at[x[0], x[1], w]):
            sys.exit(f"low_stems: the image of {x} is not determined")
        ((n, r),) = through
        if r["page"]:
            y = image(rows[r["target"]])
            for _ in range(n):
                up = classes[y]["h"][1] if y in classes else []
                y = up[0] if len(up) == 1 else None
            if y is None:
                sys.exit(f"low_stems: the target of {x} is not determined")
            ds[x] = (r["page"], y)


def differentials(
    classes: dict[Class, dict[str, Any]], ds: dict[Class, tuple[int, Class]]
) -> dict[Class, tuple[int, Class]]:
    """Those of the sphere: the ones of the cofibre, once every target divisible by tau is seen to be gone."""
    gone = {x: r for x, (r, _) in ds.items()} | {y: r for r, y in ds.values()}
    for x, c in classes.items():
        for y, e in classes.items():
            r = y[1] - x[1]
            if (
                y[0] == x[0] - 1
                and ds.get(x) != (r, y)
                and not (r == 2 and x in NO_D2)
                and r >= 2
                and e["weight"] > c["weight"]
                and min(gone.get(x, 99), gone.get(y, 99)) >= r
            ):
                sys.exit(f"low_stems: d{r} from {x} to {y} is not decided")
    return ds


def build() -> dict[str, Any]:
    classes, ds = read()
    ds = differentials(classes, ds)
    dead = set(ds) | {y for _, y in ds.values()}
    alive = [c for c in sorted(classes) if c not in dead and c[0] <= LAST]

    def times(i: int, x: frozenset[Class]) -> frozenset[Class]:
        """h_i x on E_infinity, x and the product sums of classes (sets, added mod 2); empty where it is zero there."""
        out: frozenset[Class] = frozenset()
        for c in x:
            for t in classes[c]["h"][i]:
                if t in classes and t not in dead:
                    out ^= {t}
        return out

    def lead(x: frozenset[Class], weight: int) -> Class | None:
        """The class of a sum that is not a multiple of tau: the names are up to those."""
        top = [c for c in x if classes[c]["weight"] == weight]
        if len(top) > 1 or (x and not top and len(x) > 1):
            sys.exit(f"low_stems: no name for the sum {sorted(x)}")
        return top[0] if top else next(iter(x), None)

    label = {c: classes[c]["name"].replace("t g", "g") for c in alive}
    doubled = {
        lead(times(0, frozenset({c})), classes[c]["weight"]) for c in alive
    }
    rows = []
    for c in alive:
        tower, n = frozenset({c}), 1
        while tower := times(0, tower):
            n += 1
        prods = [
            lead(times(i, frozenset({c})), classes[c]["weight"] + i)
            for i in (0, 1, 2)
        ]
        rows.append(
            [
                c[0],
                c[1],
                label[c],
                2**n,
                c not in doubled,
                *[
                    label[p] if p is not None and p in label else None
                    for p in prods
                ],
            ]
        )
    return {
        "kind": f"E_infinity of the classical Adams spectral sequence of the sphere at the prime 2, stems 1 to {LAST}",
        "script": "scripts/tables/low_stems.py",
        "inputs": [
            "motivic-c-large.csv.gz",
            "mod-tau-2.json",
            "names-c-2.json",
        ],
        "note": "computed by the atlas from its own tables; the names of the classes are those of Isaksen, Wang and Xu",
        "last_stem": LAST,
        "columns": [
            "stem",
            "filtration",
            "name",
            "order",
            "generator",
            "h0",
            "h1",
            "h2",
        ],
        "rows": rows,
        "differential_columns": [
            "stem",
            "filtration",
            "name",
            "page",
            "target",
        ],
        "differentials": [
            [x[0], x[1], classes[x]["name"], r, classes[y]["name"]]
            for x, (r, y) in sorted(ds.items())
            if x[0] <= LAST + 1
        ],
    }


def text(d: dict[str, Any]) -> str:
    """One row per line."""
    parts = []
    for k, v in d.items():
        if k in ("rows", "differentials"):
            body = ",\n".join(
                "  " + json.dumps(r, ensure_ascii=False) for r in v
            )
            parts.append(f" {json.dumps(k)}: [\n{body}\n ]")
        else:
            parts.append(
                f" {json.dumps(k)}: {json.dumps(v, ensure_ascii=False)}"
            )
    return "{\n" + ",\n".join(parts) + "\n}\n"


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true")
    new = text(build())
    if ap.parse_args().check:
        if not OUT.is_file() or OUT.read_text(encoding="utf-8") != new:
            sys.exit(
                f"{OUT.name} is out of date: run scripts/tables/low_stems.py"
            )
        return
    OUT.write_text(new, encoding="utf-8")
    print(f"{OUT.name}: {new.count(chr(10))} lines")


if __name__ == "__main__":
    main()
