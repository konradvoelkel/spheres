"""Ext over the C2-equivariant Steenrod algebra at the prime 2: the part of the negative cone, by the minimal resolution of `ext_motivic_r.py`.

The cohomology of a point is M^C2 = M + NC, with M = F2[tau, rho] as over R and the negative cone NC with the basis gamma/(rho^j tau^k), j >= 0,
k >= 1. Write (stem, filtration, coweight) for the degree of a class; rho has (-1, 0, 0), tau (0, 0, 1), gamma/(rho^j tau^k) has (j, 0, -1-k).

1. The equivariant algebra is M^C2 (x)_M A with A the algebra over R (Guillou-Hill-Isaksen-Ravenel, arXiv 1708.09568v2, section 2.2). Let P -> M be the
   resolution over R. All P and M itself are free over M, so M^C2 (x)_M P -> M^C2 is still a resolution, and Ext over C2 is the cohomology of
   Hom_A(P, M^C2).
2. M^C2 = M + NC as a module over A, not only additively. This argument is ours; the papers take the splitting as known. An operation of degree k > 0
   raises the cohomological degree s by k and the weight w by at most k/2. So it lowers the coweight w - s, which is >= 0 on M and <= -2 on NC, and does not
   lead from NC to M. It raises s, which is >= 0 on M and <= 0 on NC, and does not lead from M to NC. So Ext_C2 = Ext_R + Ext_NC as modules
   over Ext_R, with no connecting map, and the product of two classes of Ext_NC is 0 (the same paper, Proposition 2.2).
3. In Hom_A(P, NC) a generator of P of coweight c' contributes to the coweight c the classes with tau^-k, k = c' - c - 1 >= 1, once in every stem from its own
   on: finitely many in each degree. A acts on gamma/(rho^j tau^k) as on tau^-k, and multiples of rho or tau that leave NC are 0 (Guillou-Isaksen, arXiv
   2404.14627v1, (4.1) and the sequence (5.3)). An operation of degree < 2^N does not see tau^(2^N), so tau^-k may be replaced by tau^(2^N - k); here 2^N = 64.
4. rho lowers the stem by 1. For each coweight the complex is a persistence problem over F2[rho]: a class x that rho kills is divided by rho as often as
   possible, x/rho, ..., x/rho^(r-1), and x/rho^r does not exist because d_r(x/rho^r) = y in the rho-Bockstein spectral sequence. Such a tower
   is one row of the table. If the target y lies beyond the end of the resolution, only a lower bound for r is given.
5. h_0 and h_1 act through the coproduct: the coefficient of Sq^1 or Sq^2 in Sq^s tau^-k (`Tower.product`).

A class has the names of the classes in its place on the E_1 page of that spectral sequence, as in Guillou-Isaksen: gamma/tau^k x for a class x over C, and Q y for a
class y that a power of tau kills, one stem above y and one filtration below. A name holds up to multiples in higher rho-filtration.

    uv run python scripts/tables/ext_c2.py --write    # data/ext/c2-2.json (two minutes, 0.3 GB)
    uv run python scripts/tables/ext_c2.py --check    # the stored file is what the program writes
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import Counter, defaultdict
from functools import cached_property
from typing import Any

import ext_motivic_r as R

FILE = R.ROOT / "data" / "ext" / "c2-2.json"
OVER_C = R.ROOT / "data" / "ext" / "motivic-c-2.json"
TOP = 60
PERIOD = 64
LAST_STEM = 30
COWEIGHTS = (-9, 13)
TOWER = 4  # of the h_0-towers over stem 0 only the first classes are listed
COUNTED = (25, 12)  # the numbers of classes: last stem and coweight

Name = tuple[str, int, str]
Place = tuple[int, int, int]


class Tower:
    """A class x that rho kills, and its quotients by rho: `length` of them with x itself, None if the end is not reached."""

    def __init__(
        self, x: int, stem: int, length: int | None, target: Place | None
    ) -> None:
        self.x, self.stem, self.length, self.target = x, stem, length, target


class Cone:
    """Hom_A(P, NC). A cochain in one coweight and filtration is a set of generators of P (a bit vector)."""

    def __init__(self, stages: list[list[R.Generator]], top: int) -> None:
        self.stages, self.top = stages, top
        self.images: dict[tuple[int, int], dict[int, int]] = {}
        self.found: dict[tuple[int, int], list[Tower]] = {}

    def stem(self, f: int, g: int) -> int:
        return self.stages[f][g][0] - f

    def tau(self, f: int, g: int, c: int) -> int:
        """The k of gamma/tau^k at a generator, for the coweight c."""
        t, w, _ = self.stages[f][g]
        return t - f - w - c - 1

    def generators(self, f: int, c: int) -> list[int]:
        """Those with k >= 1, the high stems first."""
        if not 0 <= f < len(self.stages):
            return []
        some = [g for g in range(len(self.stages[f])) if self.tau(f, g, c) >= 1]
        return sorted(some, key=lambda g: (-self.stem(f, g), g))

    def coboundary(self, f: int, c: int) -> dict[int, int]:
        """The images of the generators in filtration f + 1 and coweight c - 1."""
        if (f, c) not in self.images:
            out = dict.fromkeys(self.generators(f, c), 0)
            for h in self.generators(f + 1, c - 1):
                for s, g in self.stages[f + 1][h][2]:
                    if g in out and R.on_tau(s, PERIOD - self.tau(f, g, c)):
                        out[g] ^= 1 << h
            self.images[f, c] = out
        return self.images[f, c]

    def below(self, f: int, stem: int) -> int:
        """The generators that a cochain in this stem can use."""
        return sum(
            1 << g
            for g in range(len(self.stages[f]))
            if self.stem(f, g) <= stem
        )

    def reduced(self, f: int, c: int) -> list[tuple[int, int, int | None, int]]:
        """(generator, cochain, generator of the target or None, bar length) after column reduction."""
        if not 0 <= f < len(self.stages):
            return []
        images = self.coboundary(f, c)
        order = self.generators(f + 1, c - 1)
        rank = {h: i for i, h in enumerate(order)}
        table: dict[int, tuple[int, int]] = {}
        out: list[tuple[int, int, int | None, int]] = []
        for g in self.generators(f, c):
            y, x = sum(1 << rank[h] for h in R.bits(images[g])), 1 << g
            while y and (hit := table.get(y.bit_length())):
                y ^= hit[0]
                x ^= hit[1]
            if y:
                table[y.bit_length()] = (y, x)
                h = order[y.bit_length() - 1]
                out.append(
                    (g, x, h, self.stages[f + 1][h][0] - self.stages[f][g][0])
                )
            else:
                out.append((g, x, None, 0))
        return out

    def towers(self, f: int, c: int) -> list[Tower]:
        """All towers of a filtration and coweight, by the stem of x."""
        if (f, c) not in self.found:
            hit = {h for _, _, h, _ in self.reduced(f - 1, c + 1)}
            out = []
            for g, x, h, r in self.reduced(f, c):
                if h is not None and r:
                    place = (self.stem(f + 1, h), f + 1, c - 1)
                    out.append(Tower(x, self.stem(f, g), r, place))
                elif h is None and g not in hit:
                    out.append(Tower(x, self.stem(f, g), None, None))
            self.found[f, c] = sorted(
                out, key=lambda b: (b.stem, b.length is None, b.length)
            )
        return self.found[f, c]

    def basis(self, f: int, stem: int, c: int) -> list[Tower]:
        """The towers with a class in the stem: a basis of Ext_NC there."""
        return [
            b
            for b in self.towers(f, c)
            if b.stem <= stem and (b.length is None or stem < b.stem + b.length)
        ]

    def express(self, y: int, f: int, stem: int, c: int) -> list[Tower]:
        """A cocycle as a sum of basis classes."""
        some = self.below(f, stem)
        zero = R.Reduced(
            [
                x & some
                for g, x in self.coboundary(f - 1, c + 1).items()
                if self.stem(f - 1, g) <= stem + 1
            ]
            if f
            else []
        )
        basis = self.basis(f, stem, c)
        table: dict[int, tuple[int, int]] = {}
        for i, b in enumerate(basis):
            v, track = zero.rest(b.x & some), 1 << i
            while v and (hit := table.get(v.bit_length())):
                v, track = zero.rest(v ^ hit[0]), track ^ hit[1]
            assert v, "the towers are independent"
            table[v.bit_length()] = (v, track)
        v, track = zero.rest(y & some), 0
        while v:
            hit = table[v.bit_length()]
            v, track = zero.rest(v ^ hit[0]), track ^ hit[1]
        return [basis[i] for i in R.bits(track)]

    def product(
        self, i: int, b: Tower, f: int, c: int
    ) -> list[tuple[Tower, int]]:
        """h_i on a tower (i = 0, 1): the (y, k) with h_i (x/rho^j) = sum of y/rho^(j-k) for all j; y/rho^j is 0 for j < 0."""
        room = self.top - i - 1 - f - b.stem
        last = room if b.length is None else min(room, b.length - 1)
        if last < 0 or f + 1 >= len(self.stages):
            return []
        stem = b.stem + last
        some = set(R.bits(b.x & self.below(f, stem)))
        y = 0
        for h in self.generators(f + 1, c):
            n = sum(
                (2**i,) in R.right_of(s, PERIOD - self.tau(f, g, c))
                for s, g in self.stages[f + 1][h][2]
                if g in some
            )
            if n % 2:
                y ^= 1 << h
        out = []
        for z in self.express(y, f + 1, stem + i, c):
            k = last - (stem + i - z.stem)
            assert k >= 0, "rho kills x, so it kills h_i x"
            out.append((z, k))
        return out


class Names:
    """The names of the classes with rho x = 0 on the E_1 page, by place."""

    def __init__(self) -> None:
        doc = json.loads(OVER_C.read_text(encoding="utf-8"))
        known = R.names_over_c()
        self.at: dict[Place, list[Name]] = defaultdict(list)
        for s, f, w, kill, *_ in doc["rows"]:
            c = s - w
            name = (
                " or ".join(
                    n
                    for v, k, n in known.get((s, f), [])
                    if (v, k) == (w, kill or 0)
                )
                if s
                else R.times_h("1", 0, f)
                if f
                else "1"
            )
            if kill is None:
                for k in range(1, c - COWEIGHTS[0] + 2):
                    self.at[s, f, c - 1 - k].append(("gamma", k, name))
            else:
                for a in range(kill):
                    self.at[s + 1, f - 1, c + a].append(("Q", a, name))

    @cached_property
    def places(self) -> Counter[Place]:
        return Counter({p: len(v) for p, v in self.at.items()})


def text(name: Name) -> str:
    """("gamma", 3, "h0 h2") -> "g/t^3 h0 h2", ("Q", 0, "h1^4") -> "Q(h1^4)"."""
    kind, n, x = name
    if kind == "gamma" and n > 1 and x.startswith("t "):
        n, x = n - 1, x[2:]
    t = f"t^{n}" if n > 1 else "t" if n else ""
    if kind == "gamma":
        return f"g/{t}" + ("" if x == "1" else f" {x}")
    return f"Q({t} {x})" if t else f"Q({x})"


def number_over_r(stages: list[list[R.Generator]], c: int) -> list[int | None]:
    """The number of classes of Ext over R by stem; None where a tower goes on.

    A generator of filtration f and coweight <= c lies in degree t <= 2 (c + f), since its weight is at most t / 2. So up to filtration TOP / 2 - c
    the resolution has all that count."""
    last = COUNTED[0]
    if c < 0:
        return [0] * (last + 1)
    if c == 0:
        return [None] * (last + 1)
    basis = R.Basis(stages, c, TOP)
    return [
        None
        if s == 0 and c % 2 == 0
        else sum(len(basis.multiples(f, s)) for f in range(TOP // 2 - c + 1))
        for s in range(last + 1)
    ]


def table(stages: list[list[R.Generator]]) -> dict[str, Any]:
    cone, names = Cone(stages, TOP), Names()
    rows: list[list[Any]] = []
    low, high = COWEIGHTS
    for c in range(low, high + 1):
        for f in range(len(stages) - 1):
            number = {
                id(b): sum(
                    a.stem == b.stem
                    for a in cone.towers(f, c)[: cone.towers(f, c).index(b)]
                )
                for b in cone.towers(f, c)
            }
            above = cone.towers(f + 1, c)
            index = {
                id(b): sum(a.stem == b.stem for a in above[: above.index(b)])
                for b in above
            }
            for b in cone.towers(f, c):
                if b.stem > LAST_STEM or b.stem + f > TOP - 2:
                    continue
                if b.stem == 0 and f >= TOWER:
                    continue
                rows.append(
                    [
                        c,
                        b.stem,
                        f,
                        number[id(b)],
                        b.length,
                        [text(n) for n in names.at[b.stem, f, c]],
                        [text(n) for n in names.at[b.target]]
                        if b.target
                        else [],
                        *(
                            [
                                [z.stem, index[id(z)], k]
                                for z, k in cone.product(i, b, f, c)
                            ]
                            for i in (0, 1)
                        ),
                    ]
                )
    rows.sort(key=lambda r: r[:4])
    last, most = COUNTED
    count = []
    for c in range(low, most + 1):
        over_r = number_over_r(stages, c)
        for s in range(last + 1):
            endless = s == 0 and c < 0 and c % 2 == 0
            n = sum(len(cone.basis(f, s, c)) for f in range(TOP // 2 + 1))
            count.append([c, s, over_r[s], None if endless else n])
    return {
        "kind": "Ext over the C2-equivariant Steenrod algebra at the prime 2: the summand of the negative cone, as towers of quotients by rho",
        "base": "C2",
        "prime": 2,
        "verification": "computed by the atlas, not refereed; compared with the printed Tables 9.1, 10.1, 10.2, 11.3 and 11.4 of arXiv 2404.14627v1, with our table "
        "over C on the E_1 page, and with the orders of the groups in the atlas (tests/test_ext_c2.py)",
        "program": "scripts/tables/ext_c2.py",
        "sources": [
            "Guillou-Hill-Isaksen-Ravenel, arXiv 1708.09568v2, Proposition 2.2 (the splitting)",
            "Guillou-Isaksen, arXiv 2404.14627v1, sections 4 and 5 (the negative cone, the names)",
        ],
        "names": "g/t^k x for gamma/tau^k x and Q(y) as in Guillou-Isaksen, x and y with the names of Isaksen, Wang and Xu (doi:10.5281/zenodo.6987156, CC BY 4.0), "
        "t for tau; several where several classes of the E_1 page have the place",
        "stems_to": LAST_STEM,
        "coweights": list(COWEIGHTS),
        "stem_plus_filtration_to": TOP - 2,
        "stem_0": f"in the even negative coweights an h_0-tower without end; the filtrations below {TOWER} are listed",
        "columns": [
            "coweight",
            "stem",
            "f",
            "number",
            "length",
            "names",
            "target",
            "h0",
            "h1",
        ],
        "length": "r: the classes x, x/rho, ..., x/rho^(r-1) exist, and d_r(x/rho^r) is the class `target` of the rho-Bockstein spectral sequence; null: the "
        f"end was not reached, r > {TOP} - stem - f",
        "products": "a sum of [stem, number, k]: h_i (x/rho^j) is the sum of the y/rho^(j-k), y the class of that stem and number in the filtration one higher",
        "count_columns": ["coweight", "stem", "over_r", "negative_cone"],
        "count": f"the number of classes in each stem and coweight c, all quotients and multiples by rho included; over R to filtration {TOP // 2} - c; "
        "null: without end",
        "counts": count,
        "rows": rows,
    }


def dump(doc: dict[str, Any]) -> str:
    """As in ext_motivic_r, with the counts on lines of one coweight."""
    counts = defaultdict(list)
    for r in doc["counts"]:
        counts[r[0]].append(json.dumps(r, separators=(",", ":")))
    lines = ",\n".join("  " + ",".join(v) for v in counts.values())
    out = R.dump({**doc, "counts": "COUNTS"})
    return out.replace('"COUNTS"', f"[\n{lines}\n ]")


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--write", action="store_true")
    group.add_argument("--check", action="store_true")
    args = parser.parse_args()
    out = dump(table(R.resolution(TOP)))
    if args.write:
        FILE.write_text(out, encoding="utf-8")
    elif FILE.read_text(encoding="utf-8") != out:
        print(f"{FILE.relative_to(R.ROOT)}: not what the program writes")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
