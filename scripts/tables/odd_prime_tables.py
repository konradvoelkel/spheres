"""The Adams-Novikov E_2 terms of the sphere at the odd primes 3 to 23, as the site shows them (`/ext/odd/`).

    uv run python scripts/tables/odd_prime_tables.py RUNS [--check]

RUNS is a folder with the output of the atlas's program `oddnov` for each prime P: `P.txt` (the table), `P-stems.txt` (what the
published differentials leave in each stem, from its `scripts/stems.py`), `P-seeds.txt` (these differentials with their sources; for
P >= 7 only Toda's, and no file), `P.json` (the runs of its `scripts/far.py` with time and memory) and `commit` (`P.commit` if the table of a prime comes from
another version of the program). Writes
`data/ext/adams-novikov-P.json`; with --check it compares instead.

**A row** is a class of filtration s >= 2: a basis element of the associated graded group of Ext^{s,qt} over BP_*BP, q = 2P - 2, for the
filtration by powers of I = (P, v_1, ...), which the algebraic Novikov spectral sequence computes. `f` is its filtration in the Adams
spectral sequence. The three products are lists of [row, coefficient], coefficients modulo the order of that row's element; no
group here has an element of order above P^3 (the script stops otherwise). The line s = 1 is Z/P^(1+v(t)) in every degree t and is left out.

**Names.** On the line s = 2 the groups are those of Miller, Ravenel and Wilson. Where such a group is cyclic its generator is
beta_{m/j,i}, up to a unit, and gets the name `b m j i`. A product with alpha_1 or beta_1 that is a unit times one class gives that
class a name `a1 b1^n ...`. The other classes have none.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import defaultdict
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "data" / "ext"
PRIMES = (3, 5, 7, 11, 13, 17, 19, 23)
PROGRAM = "https://github.com/konradvoelkel/oddnov"
type Terms = list[list[int]]


def valuation(p: int, n: int) -> int:
    v = 0
    while n % p == 0:
        n, v = n // p, v + 1
    return v


def betas(p: int, top: int) -> dict[int, list[tuple[int, int, int]]]:
    """By degree t <= top: the (m, j, i) for which beta_{m/j,i} generates a summand Z/p^i of Ext^2 (Miller-Ravenel-Wilson; Ravenel,
    Complex Cobordism, 2nd ed., Theorem 5.4.1 and Lemma 5.4.3)."""

    def a(n: int) -> int:
        return 1 if n == 0 else p**n + p ** (n - 1) - 1

    out: dict[int, list[tuple[int, int, int]]] = defaultdict(list)
    for m in range(1, top + 1):
        n = valuation(p, m)
        for i in range(n + 1):
            for j in range(p**i if i else 1, a(n - i) + 1, p**i):
                if j % p ** (i + 1) == 0 and (n == i or j <= a(n - i - 1)):
                    continue
                if m == p**n and j > p**n:
                    continue
                if (t := m * (p + 1) - j) <= top:
                    out[t].append((m, j, i + 1))
    return out


def names(p: int, rows: list[list[Any]], top: int) -> None:
    """Fills in the names (column 3)."""
    places = defaultdict(list)
    for i, r in enumerate(rows):
        places[r[0], r[1]].append(i)
    for t, found in betas(p, top).items():
        here = places[2, t]
        if len(found) == 1:
            m, j, i = found[0]
            if len(here) != i:
                raise SystemExit(f"p = {p}: Ext^2 in degree {t}")
            divisible = {k for x in here for k, _ in rows[x][4]}
            (generator,) = [x for x in here if x not in divisible]
            rows[generator][3] = f"b {m} {j} {i}"
    # rows are sorted by s, so the factors of a product come before it; beta_1 first, for the names b1^n x
    for i, r in enumerate(rows):
        if r[3] is None:
            continue
        for column, factor in ((6, "b1"), (5, "a1")):
            terms = r[column]
            if len(terms) != 1 or terms[0][1] % p == 0:
                continue
            to = rows[terms[0][0]]
            if to[3] is None and i < terms[0][0]:
                powers = re.match(r"(a1 )?(?:b1\^(\d+) )?(.*)", r[3])
                assert powers
                one, two, rest = powers[1] or "", int(powers[2] or 0), powers[3]
                if factor == "a1" and one:
                    continue
                one, two = ("a1 ", two) if factor == "a1" else (one, two + 1)
                to[3] = f"{one}{f'b1^{two} ' if two else ''}{rest}"


def classes_of(
    lines: list[str], p: int
) -> tuple[list[list[Any]], list[list[Any]], int]:
    """The rows and the groups of the program's output for s >= 2, and the length of the longest algebraic differential."""
    index: dict[str, int] = {}
    rows: list[list[Any]] = []
    groups: list[list[Any]] = []
    products: list[tuple[int, str, str]] = []
    classes = []
    longest = 2
    for line in lines:
        w = line.split()
        s = int(w[1]) if w[0] in "EGP" else int(w[2])
        if w[0] == "E" and len(w) > 7:
            longest = max(longest, int(w[7]))
        if s < 2:
            continue
        if w[0] == "E" and len(w) == 7:
            classes.append((s, int(w[2]), int(w[5]), w[6]))
        elif w[0] == "G":
            groups.append([s, int(w[2]), [int(e) for e in w[4].split(",")]])
        elif w[0] in "PM":
            left, right = line.split(" : ")
            column = 4 if w[0] == "P" else {"[1;1;0]": 5, f"[2;{p};0]": 6}[w[1]]
            products.append(
                (
                    column,
                    f"{s} {w[2 if w[0] == 'P' else 3]} {left.split()[-1]}",
                    right,
                )
            )
    for s, t, f, name in sorted(classes, key=lambda c: c[:3]):
        index[f"{s} {t} {name}"] = len(rows)
        rows.append([s, t, f, None, [], [], []])
    if max(e for g in groups for e in g[2]) > 3:
        raise SystemExit(f"p = {p}: a group with an element of order > p^3")
    shift = {4: (0, 0), 5: (1, 1), 6: (2, p)}
    for column, source, right in products:
        i = index[source]
        s, t = rows[i][0] + shift[column][0], rows[i][1] + shift[column][1]
        out: Terms = []
        for term in right.split(" + "):
            c, name = term.split()
            if int(c):
                out.append([index[f"{s} {t} {name}"], int(c)])
        rows[i][column] = sorted(out)

    def exponent(i: int) -> int:
        """The order of the element of row i is at most p to this power."""
        return 1 + max((exponent(k) for k, _ in rows[i][4]), default=0)

    for r in rows:
        for column in (4, 5, 6):
            r[column] = [
                [k, rest]
                for k, c in r[column]
                if (rest := c % p ** exponent(k))
            ]
    names(p, rows, max(g[1] for g in groups))
    return rows, sorted(groups), longest


def stems_of(
    folder: Path, p: int
) -> tuple[int, list[list[int]], list[list[Any]]]:
    """How far the differentials are published, what they leave in each stem, and these differentials with their sources."""
    q = 2 * p - 2
    known = 158 if p == 3 else 404 if p == 5 else (p * p + p) * q - 1
    found = re.findall(
        r"^(\d+) E2 (\d+) left (\d+)",
        (folder / f"{p}-stems.txt").read_text(),
        re.MULTILINE,
    )
    stems = [[int(x) for x in m] for m in found if int(m[0]) <= known]
    seeds = []
    if p > 5:
        n = q * p * p - 2
        seeds = [
            [
                2 * p - 1,
                n,
                n - 1,
                "Toda: d(beta_{p/p}) = alpha_1 beta_1^p, Ravenel, Theorem 4.4.22",
            ]
        ]
    else:
        for line in (folder / f"{p}-seeds.txt").read_text().splitlines():
            if m := re.match(
                r"(\d+) (\d+)\.\d+:\S+ ->\??\s*(\d+)\.\S+\s+# (.*)", line
            ):
                seeds.append([int(m[1]), int(m[2]), int(m[3]), m[4]])
    return known, stems, seeds


def table(folder: Path, p: int) -> dict[str, Any]:
    q = 2 * p - 2
    lines = (folder / f"{p}.txt").read_text().splitlines()
    head = re.match(r"# p=(\d+) T=(\d+) R=(\d+)", lines[0])
    assert head and int(head[1]) == p
    top, digits = int(head[2]), int(head[3])
    rows, groups, longest = classes_of(lines[1:], p)
    known, stems, seeds = stems_of(folder, p)
    runs = json.loads((folder / f"{p}.json").read_text())
    last = next(r for r in runs["runs"] if r["T"] == top and r["exit"] == 0)
    top_s = max(r[0] for r in rows)
    return {
        "kind": "the E_2 term of the Adams-Novikov spectral sequence of the sphere, Ext over BP_*BP, at an odd prime, for s >= 2",
        "prime": p,
        "q": q,
        "tmax": top,
        # a class of a larger degree t lies on a line s <= top_s + 2, for beta_1 raises s by 2 and t by p
        "complete_to_stem": q * (top + 1) - top_s - 3,
        "script": "scripts/tables/odd_prime_tables.py",
        "program": PROGRAM,
        "program_run": {
            "commit": (
                folder / f"{p}.commit"
                if (folder / f"{p}.commit").exists()
                else folder / "commit"
            )
            .read_text()
            .strip(),
            "digits": digits,
            "threads": runs["threads"],
            "seconds": last["seconds"],
            "gigabytes": last["gigabytes"],
        },
        "longest_algebraic_differential": longest,
        "columns": ["s", "t", "f", "name", "p", "alpha1", "beta1"],
        "group_columns": ["s", "t", "exponents"],
        "stem_columns": ["stem", "length_of_E2", "length_left"],
        "differential_columns": ["r", "from_stem", "to_stem", "source"],
        "differentials": seeds,
        "stems_to": known,
        "stems": stems,
        "groups": groups,
        "rows": rows,
    }


def text(data: dict[str, Any]) -> str:
    long = ("differentials", "stems", "groups", "rows")
    lines = [
        f" {json.dumps(k)}: {json.dumps(v, ensure_ascii=False)}"
        for k, v in data.items()
        if k not in long
    ]
    for k in long:
        rows = ",\n  ".join(
            json.dumps(r, separators=(",", ":"), ensure_ascii=False)
            for r in data[k]
        )
        lines.append(f' "{k}": [\n  {rows}\n ]')
    return "{\n" + ",\n".join(lines) + "\n}\n"


def main() -> None:
    parser = argparse.ArgumentParser(
        description=(__doc__ or "").splitlines()[0]
    )
    parser.add_argument("runs", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for p in PRIMES:
        path = OUT / f"adams-novikov-{p}.json"
        new = text(table(args.runs, p))
        if not args.check:
            path.write_text(new)
        elif path.read_text() != new:
            sys.exit(f"{path.name} is out of date")
        data = json.loads(new)
        named = sum(r[3] is not None for r in data["rows"])
        print(
            f"p = {p}: t <= {data['tmax']}, complete to stem {data['complete_to_stem']}, {len(data['rows'])} classes, {named} with a name"
        )


if __name__ == "__main__":
    main()
