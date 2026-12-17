"""Ext over the classical and the C-motivic Steenrod algebra at the prime 2, as generated tables.

Over C the dual Steenrod algebra is the subring F2[tau][xi_i, tau^-1 xi_i^2] of F2[tau, tau^-1][xi_1, xi_2, ...]
(Dugger-Isaksen, arXiv 0901.1632, section 2). Give xi_i^(2b+e), e in {0, 1}, the weight b(2^i - 1) + e(2^(i-1) - 1).
Then a map of free modules is a classical map that respects the weights, and the power of tau at each place is a
difference of weights: the structure constants are the classical ones times a power of tau, and that power is never
negative (`research/ext-pages-plan.md` section 3). So a minimal resolution over F2[tau] is computed with the classical
monomial basis of `ext_certificate.py`, and Ext is the cohomology of the complex of free F2[tau]-modules `Hom(C_*, F2[tau])`,
whose differential has the entries tau^k. This is a one-parameter persistence problem; its bars are the classes.

A class is a bar of a generator `g` of Ext in the degree (stem, f, w): `kill = k` if tau^k g = 0 (smallest such k),
`None` if g generates a free module. A product with h_i (i = 0, 1, 2; weight 0, 1, 2) is a list of pairs `[row, p]`
meaning the sum of tau^p times the class `row`; the empty list is zero. The classes in the table are generators of Ext as a
module over F2[tau], chosen by the persistence algorithm; the product is unique once these are fixed.

Classical table: tau = 1, that is the free classes of the C-motivic table; the tests compare it with the minimal resolution of
`ext_certificate.py`, which does not use weights (and is slower).

    uv run python scripts/ext_motivic.py --write       # data/ext/classical-2.json, data/ext/motivic-c-2.json
    uv run python scripts/ext_motivic.py --check       # the stored files are what the program writes (about a minute)
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from collections.abc import Iterable
from functools import cache
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

from ext_certificate import PRIMES, coproduct, monomials

Table = dict[str, Any]
ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "ext"
TOP = 60
PROGRAM = "scripts/ext_motivic.py"

# the monomial xi_1^(2^i), which is the Milnor basis element Sq^(2^i) and is dual to h_i
HOPF = {i: PRIMES[0] ** 2**i for i in range(3)}
# the weights of h_0, h_1, h_2
HOPF_WEIGHT = {0: 0, 1: 1, 2: 2}


@cache
def weight(m: int) -> int:
    """The weight of a monomial (a number prod PRIMES[i-1]^a_i) in the classical dual algebra."""
    w = 0
    for i, p in enumerate(PRIMES, 1):
        a = 0
        while m % p == 0:
            m //= p
            a += 1
        b, e = divmod(a, 2)
        w += b * (2**i - 1) + e * (2 ** (i - 1) - 1)
    return w


@cache
def _by_second(m: int) -> dict[int, set[int]]:
    out: dict[int, set[int]] = {}
    for a, b in coproduct(m):
        out.setdefault(b, set()).add(a)
    return out


def _reduce(
    echelon: dict[int, tuple[int, int]], v: int, pre: int
) -> tuple[int, int]:
    """Reduce v by the echelon form (leading bit -> (vector, preimage)); returns (rest, preimage)."""
    while v:
        b = v.bit_length() - 1
        if b not in echelon:
            return v, pre
        v ^= echelon[b][0]
        pre ^= echelon[b][1]
    return 0, pre


class WeightedResolution:
    """A resolution of F2 over the C-motivic Steenrod algebra for the internal degrees t <= top.

    `gens[s]` lists the (degree, weight) of the generators of C_s; `diff[s][i]` the terms (j, S) of d(e_i), e_i in C_{s+1}
    (S a monomial: the Milnor basis element dual to it). The resolution is minimal in each weight, the weights of the
    terms satisfy w(e_i) >= w(e_j) + weight(S).
    """

    def __init__(self, top: int) -> None:
        self.top = top
        n = 2 * top + 6
        self.gens: list[list[tuple[int, int]]] = [[] for _ in range(n)]
        self.diff: list[list[list[tuple[int, int]]]] = [[] for _ in range(n)]
        self.gens[0] = [(0, 0)]
        self.least_exponent = 0  # of tau in any entry of any differential; the theory says it is >= 0
        self.contraction_entries = 0
        for t in range(top + 1):
            self._extend(t)

    def basis(self, s: int, t: int) -> list[tuple[int, int, int]]:
        found = [
            (gw + weight(m), i, m)
            for i, (gt, gw) in enumerate(self.gens[s])
            if gt <= t
            for m in monomials(t - gt)
        ]
        found.sort()
        return found

    def _columns(
        self,
        s: int,
        source: list[tuple[int, int, int]],
        target: list[tuple[int, int, int]],
    ) -> list[int]:
        place: dict[int, list[tuple[int, int]]] = {}
        for k, (_, j, n) in enumerate(target):
            place.setdefault(j, []).append((k, n))
        out = []
        for w, i, m in source:
            v = 0
            for j, c in self.diff[s][i]:
                for k, n in place.get(j, ()):
                    if m in _by_second(n).get(c, ()):
                        v ^= 1 << k
            out.append(v)
            if v:
                self.least_exponent = min(
                    self.least_exponent, w - target[v.bit_length() - 1][0]
                )
        return out

    def _extend(self, t: int) -> None:
        s = 0
        base = self.basis(0, t)
        # the cycles of C_0, with their weights: every vector if t > 0
        cycles = [(base[k][0], 1 << k) for k in range(len(base))] if t else []
        while True:
            if s + 1 >= len(self.gens):
                raise RuntimeError("the resolution is longer than expected")
            source = self.basis(s + 1, t)
            cols = self._columns(s, source, base) if self.gens[s + 1] else []
            items = sorted(
                [(w, 0, k) for k, (w, _, _) in enumerate(source)]
                + [(w, 1, k) for k, (w, _) in enumerate(cycles)]
            )
            echelon: dict[int, tuple[int, int]] = {}
            kernel: list[tuple[int, int]] = []
            order: list[tuple[int, int, int]] = []
            for w, kind, k in items:
                if kind == 0:
                    n = len(order)
                    order.append((w, source[k][1], source[k][2]))
                    rest, pre = _reduce(echelon, cols[k], 1 << n)
                    if rest:
                        echelon[rest.bit_length() - 1] = (rest, pre)
                    else:
                        kernel.append((w, pre))
                else:
                    rest, _ = _reduce(echelon, cycles[k][1], 0)
                    if rest:
                        gi = len(self.gens[s + 1])
                        self.gens[s + 1].append((t, w))
                        self.diff[s].append(
                            [
                                (base[b][1], base[b][2])
                                for b in range(len(base))
                                if cycles[k][1] >> b & 1
                            ]
                        )
                        n = len(order)
                        order.append((w, gi, 1))
                        rest2, pre2 = _reduce(echelon, cycles[k][1], 1 << n)
                        echelon[rest2.bit_length() - 1] = (rest2, pre2)
            if not order and not any(self.gens[s + 1 :]):
                break
            new_base = self.basis(s + 1, t)
            index = {b: k for k, b in enumerate(new_base)}
            kernel_sorted = [
                (
                    w,
                    sum(
                        1 << index[order[n]]
                        for n in range(len(order))
                        if p >> n & 1
                    ),
                )
                for w, p in kernel
            ]
            # a contraction without negative exponents: every cycle has a preimage of at most its weight
            for w, v in cycles:
                rest, p = _reduce(echelon, v, 0)
                assert rest == 0
                top = max(
                    (order[n][0] for n in range(len(order)) if p >> n & 1),
                    default=0,
                )
                assert top <= w, "the contraction needs a negative power of tau"
                self.contraction_entries += p.bit_count()
            clean: dict[int, tuple[int, int]] = {}
            for _, v in sorted(kernel_sorted):
                rest, _ = _reduce(clean, v, 0)
                if rest:
                    clean[rest.bit_length() - 1] = (rest, 0)
            cycles = [(new_base[b][0], x[0]) for b, x in sorted(clean.items())]
            assert sorted(w for w, _ in cycles) == sorted(
                w for w, _ in kernel_sorted
            )
            base = new_base
            s += 1
            if not cycles and not any(self.gens[s + 1 :]):
                break


# ----------------------------------------------------------------------------------------------------------------------
# Ext over C as the bars of the cochain complex


class Bar:
    """A generator of Ext^{s,t} as a module over F2[tau]: born at weight `birth`, killed by tau^kill (None: free)."""

    def __init__(
        self, s: int, t: int, birth: int, kill: int | None, rep: int
    ) -> None:
        self.s, self.t, self.birth, self.kill, self.rep = s, t, birth, kill, rep
        self.row = -1

    @property
    def death(self) -> int | None:
        return None if self.kill is None else self.birth - self.kill


def motivic_bars(r: WeightedResolution) -> list[Bar]:  # noqa: C901
    """All generators of Ext as a module over F2[tau] with their cocycles, sorted into rows."""
    syms: dict[tuple[int, int], list[int]] = {}
    for s, gens in enumerate(r.gens):
        for i, (t, _) in enumerate(gens):
            syms.setdefault((s, t), []).append(i)
    for (s, _), lst in syms.items():
        lst.sort(key=lambda i: (-r.gens[s][i][1], i))
    pos = {
        (s, t): {i: p for p, i in enumerate(lst)}
        for (s, t), lst in syms.items()
    }
    bars: dict[tuple[int, int], list[Bar]] = {}
    pivots: dict[tuple[int, int], dict[int, tuple[int, int, int]]] = {}
    for t in range(r.top + 1):
        for s in range(len(r.gens)):
            here = syms.get((s, t), [])
            if not here:
                continue
            nxt = syms.get((s + 1, t), [])
            cols = [0] * len(here)
            for k in nxt:
                for j, n in r.diff[s][k]:
                    if n == 1:
                        cols[pos[s, t][j]] ^= 1 << pos[s + 1, t][k]
            pivot: dict[int, tuple[int, int, int]] = {}  # low -> (column, R, V)
            cycle: dict[int, int] = {}  # position -> V of a cycle column
            for p, c in enumerate(cols):
                v, rep = c, 1 << p
                while v:
                    low = v.bit_length() - 1
                    if low not in pivot:
                        break
                    _, pr, pv = pivot[low]
                    v ^= pr
                    rep ^= pv
                if v:
                    pivot[v.bit_length() - 1] = (p, v, rep)
                else:
                    cycle[p] = rep
            pivots[s, t] = pivot
            # the paired bars of Ext^{s+1}
            if nxt:
                for low, (p, rmask, _) in pivot.items():
                    wb = r.gens[s + 1][nxt[low]][1]
                    wd = r.gens[s][here[p]][1]
                    if wb > wd:
                        bars.setdefault((s + 1, t), []).append(
                            Bar(s + 1, t, wb, wb - wd, rmask)
                        )
            # the essential bars of Ext^s: cycles that are not the low of a pivot of the previous step
            prev = pivots.get((s - 1, t), {})
            for p, v in cycle.items():
                if p not in prev:
                    bars.setdefault((s, t), []).append(
                        Bar(s, t, r.gens[s][here[p]][1], None, v)
                    )
    flat = [
        b
        for k in sorted(bars, key=lambda k: (k[1] - k[0], k[0]))
        for b in bars[k]
    ]
    flat.sort(
        key=lambda b: (
            b.t - b.s,
            b.s,
            -b.birth,
            b.kill is None,
            b.kill or 0,
            b.rep,
        )
    )
    for n, b in enumerate(flat):
        b.row = n
    r.syms, r.pos, r.pivots, r.bars = syms, pos, pivots, bars  # type: ignore[attr-defined]
    return flat


def motivic_products(
    r: WeightedResolution, rows: list[Bar]
) -> list[list[list[list[int]]]]:
    """For every row and i = 0, 1, 2 the product with h_i: a list of [row, power of tau]."""
    syms, pos = r.syms, r.pos  # type: ignore[attr-defined]
    targets: dict[tuple[int, int], dict[int, list[int]]] = {}
    for s in range(len(r.gens) - 1):
        for k, terms in enumerate(r.diff[s]):
            for j, n in terms:
                for i, m in HOPF.items():
                    if n == m:
                        targets.setdefault((s, i), {}).setdefault(j, []).append(
                            k
                        )
    out: list[list[list[list[int]]]] = []
    for b in rows:
        per: list[list[list[int]]] = []
        for i in range(3):
            t2, s2 = b.t + 2**i, b.s + 1
            level = b.birth + HOPF_WEIGHT[i]
            if (s2, t2) not in syms:
                per.append([])
                continue
            y = 0
            for p in range(len(syms[b.s, b.t])):
                if b.rep >> p & 1:
                    for k in targets.get((b.s, i), {}).get(
                        syms[b.s, b.t][p], ()
                    ):
                        if r.gens[s2][k][0] == t2:
                            y ^= 1 << pos[s2, t2][k]
            per.append(_express(r, y, level, s2, t2))
        out.append(per)
    return out


def _express(
    r: WeightedResolution, y: int, level: int, s: int, t: int
) -> list[list[int]]:
    """y, a cocycle in weight `level`, as the sum of tau^p (class) over the bars alive in this weight."""
    if not y:
        return []
    syms, pivots, bars = r.syms, r.pivots, r.bars  # type: ignore[attr-defined]
    vecs: list[tuple[int, list[Bar]]] = []
    below = pivots.get((s - 1, t), {})
    for p, rmask, _ in below.values():
        if r.gens[s - 1][syms[s - 1, t][p]][1] >= level:
            vecs.append((rmask, []))
    vecs.extend(
        (b.rep, [b])
        for b in bars.get((s, t), [])
        if b.birth >= level and (b.death is None or b.death < level)
    )
    echelon: dict[int, tuple[int, int]] = {}
    tags: list[list[Bar]] = []
    for v, tag in vecs:
        t_idx = len(tags)
        tags.append(tag)
        rest, pre = _reduce(echelon, v, 1 << t_idx)
        if rest:
            echelon[rest.bit_length() - 1] = (rest, pre)
    rest, pre = _reduce(echelon, y, 0)
    assert rest == 0, "a product is not a combination of the classes"
    used: dict[int, int] = {}
    for n in range(len(tags)):
        if pre >> n & 1:
            for b in tags[n]:
                used[b.row] = b.birth - level
    return sorted([row, p] for row, p in used.items())


# ----------------------------------------------------------------------------------------------------------------------
# Names from the literature


def table8() -> list[dict[str, Any]]:
    text = (DATA / "stable-stems-table8.json").read_text(encoding="utf-8")
    rows: list[dict[str, Any]] = json.loads(text)["rows"]
    return rows


def _unique_names(
    entries: Iterable[tuple[tuple[Any, ...], str]],
    rows: Iterable[tuple[Any, ...]],
) -> dict[tuple[Any, ...], str]:
    """Name a row only if its degree holds exactly one class and the literature names exactly one generator there."""
    named: dict[tuple[Any, ...], list[str]] = {}
    for key, nm in entries:
        named.setdefault(key, []).append(nm)
    count: dict[tuple[Any, ...], int] = {}
    for key in rows:
        count[key] = count.get(key, 0) + 1
    return {
        k: v[0] for k, v in named.items() if len(v) == 1 and count.get(k) == 1
    }


# ----------------------------------------------------------------------------------------------------------------------
# The tables


def classical_table(motivic: Table) -> Table:
    """tau = 1: the free classes of the C-motivic table, without the weight; the torsion classes die."""
    rows = motivic["rows"]
    free = [n for n, r in enumerate(rows) if r[3] is None]
    index = {n: k for k, n in enumerate(free)}
    top = motivic["tmax"]
    degrees = [(rows[n][0], rows[n][1]) for n in free]
    names = _unique_names(
        (
            ((e["stem"], e["f"]), e["name"].removeprefix("τ").strip())
            for e in table8()
            if e["stem"] + e["f"] <= top
        ),
        degrees,
    )
    out = []
    for n in free:
        stem, f = rows[n][0], rows[n][1]
        prods = [
            sorted([index[row], 0] for row, _ in rows[n][5 + h] if row in index)
            for h in range(3)
        ]
        out.append([stem, f, names.get((stem, f)), *prods])
    return {
        "kind": "classical Ext table over the Steenrod algebra at the prime 2 (tau = 1 in the C-motivic table)",
        "tmax": top,
        "columns": ["stem", "f", "name", "h0", "h1", "h2"],
        "rows": out,
    }


def motivic_table(top: int) -> Table:
    r = WeightedResolution(top)
    rows = motivic_bars(r)
    prods = motivic_products(r, rows)
    degrees = [(b.t - b.s, b.s, b.birth) for b in rows]
    names = _unique_names(
        (
            ((e["stem"], e["f"], e["w"]), e["name"])
            for e in table8()
            if e["stem"] + e["f"] <= top
        ),
        degrees,
    )
    out = [
        [b.t - b.s, b.s, b.birth, b.kill, names.get(d), *p]
        for b, d, p in zip(rows, degrees, prods, strict=True)
    ]
    return {
        "kind": "Ext table over the C-motivic Steenrod algebra at the prime 2, as generators of a module over F2[tau]",
        "tmax": top,
        "columns": ["stem", "f", "w", "kill", "name", "h0", "h1", "h2"],
        "rows": out,
        "statistics": {
            "least_exponent_of_tau": r.least_exponent,
            "contraction_entries": r.contraction_entries,
        },
    }


def render(table: Table, base: str) -> str:
    rows = table["rows"]
    digest = hashlib.sha256(
        json.dumps(rows, separators=(",", ":")).encode()
    ).hexdigest()
    head = {
        "base": base,
        "prime": 2,
        "program": PROGRAM,
        **{k: v for k, v in table.items() if k != "rows"},
        "rows_sha256": digest,
        "sources": [
            "Dugger-Isaksen, arXiv 0901.1632, section 2 (the dual algebra)",
            "Isaksen, Stable stems, arXiv 1407.8418v2, Table 8 (names of the generators)",
        ],
        "verification": "computed by the atlas; compared with the classical table and with Table 8 (tests/test_ext_motivic.py)",
    }
    body = ",\n".join(
        json.dumps(r, ensure_ascii=False, separators=(",", ":")) for r in rows
    )
    return (
        json.dumps(head, ensure_ascii=False, indent=1).rstrip("}\n").rstrip()
        + ',\n "rows": [\n'
        + body
        + "\n ]\n}\n"
    )


def build(top: int = TOP) -> dict[str, str]:
    motivic = motivic_table(top)
    return {
        "classical-2.json": render(classical_table(motivic), "classical"),
        "motivic-c-2.json": render(motivic, "C"),
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--top", type=int, default=TOP)
    args = ap.parse_args()
    files = build(args.top)
    for name, text in files.items():
        path = DATA / name
        if args.write:
            path.write_text(text, encoding="utf-8")
        elif args.check and path.read_text(encoding="utf-8") != text:
            sys.exit(f"{path} is not what {PROGRAM} writes")
    if not (args.write or args.check):
        sys.stdout.write(files["motivic-c-2.json"][:2000])


if __name__ == "__main__":
    main()
