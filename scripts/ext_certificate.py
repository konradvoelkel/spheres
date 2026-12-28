"""Find a minimal resolution of F_2 over the Steenrod algebra up to a degree, with a contraction.

The output is a Lean file with data only (generators, differentials, contraction). Lean does not trust it:
`lean/AtlasOfSpheres/Theory/Steenrod/SteenrodResolution.lean` checks it and derives Ext from the check.

A monomial xi_1^a xi_2^b xi_3^c ... is written as the number 2^a 3^b 5^c ..., and the element of the Milnor
basis dual to it by the same number.

    uv run python scripts/ext_certificate.py 18 > lean/AtlasOfSpheres/Theory/Steenrod/SteenrodResolutionData.lean
"""

from __future__ import annotations

import sys
import textwrap
from functools import cache

# xi_i has the degree 2^i - 1: eight of them reach every degree below 511
PRIMES = [2, 3, 5, 7, 11, 13, 17, 19]

Pair = tuple[int, int]


@cache
def monomials(t: int, i: int = 0) -> tuple[int, ...]:
    """The monomials of degree t in xi_{i+1}, xi_{i+2}, ..."""
    w = 2 ** (i + 1) - 1
    if t == 0:
        return (1,)
    if w > t:
        return ()
    return tuple(
        PRIMES[i] ** a * m
        for a in range(t // w + 1)
        for m in monomials(t - a * w, i + 1)
    )


def xi(n: int) -> int:
    return 1 if n == 0 else PRIMES[n - 1]


@cache
def coproduct(m: int) -> frozenset[Pair]:
    """The terms (a, b) of the coproduct of a monomial: sum of a (x) b."""
    if m == 1:
        return frozenset({(1, 1)})
    i = next(i for i, p in enumerate(PRIMES) if m % p == 0)
    out: set[Pair] = set()
    for a, b in coproduct(m // PRIMES[i]):
        for k in range(i + 2):
            out ^= {(a * xi(i + 1 - k) ** 2**k, b * xi(k))}
    return frozenset(out)


class Resolution:
    """C_0 <- C_1 <- ..., C_s free on gens[s]; diff[s][i] = the terms (j, S) of d(e_i), e_i in C_{s+1}."""

    def __init__(self, top: int) -> None:
        self.top = top
        self.gens: list[list[int]] = [[] for _ in range(top + 3)]
        self.diff: list[list[list[Pair]]] = [[] for _ in range(top + 3)]
        self.gens[0] = [0]
        self.contraction: dict[tuple[int, int], dict[Pair, list[Pair]]] = {}
        for t in range(top + 1):
            self._extend(t)

    def basis(self, s: int, t: int) -> list[Pair]:
        return [
            (i, m)
            for i, d in enumerate(self.gens[s])
            if d <= t
            for m in monomials(t - d)
        ]

    def rows(self, s: int, t: int) -> dict[Pair, list[Pair]]:
        """(d z)(j, T) = the sum of z over the listed places, for z in C_{s+1} of degree t."""
        out: dict[Pair, list[Pair]] = {}
        for j, m in self.basis(s, t):
            terms = [
                (i, a)
                for i, terms in enumerate(self.diff[s])
                for k, c in terms
                if k == j
                for a, b in sorted(coproduct(m))
                if b == c
            ]
            out[j, m] = terms
        return out

    def images(self, s: int, t: int) -> list[int]:
        """The images in C_s of the basis of C_{s+1} in degree t, as bit masks."""
        source = {q: n for n, q in enumerate(self.basis(s + 1, t))}
        cols = [0] * len(source)
        for n, (_, places) in enumerate(self.rows(s, t).items()):
            for q in places:
                cols[source[q]] ^= 1 << n
        return cols

    def _extend(self, t: int) -> None:
        """Add the generators of degree t and compute the contraction in this degree."""
        size = len(self.basis(0, t))
        # `project` is the projection of C_s to the cycles; every vector of C_0 of degree > 0 is one
        project = [1 << n for n in range(size)] if t else [0]
        for s in range(t + 1):
            base = self.basis(s, t)
            echelon: dict[
                int, tuple[int, int]
            ] = {}  # leading bit -> (cycle, preimage)

            def reduce(
                v: int, e: dict[int, tuple[int, int]] = echelon
            ) -> tuple[int, int]:
                pre = 0
                for b in sorted(e, reverse=True):
                    if v >> b & 1:
                        v ^= e[b][0]
                        pre ^= e[b][1]
                return v, pre

            cols = self.images(s, t)
            for n, v in enumerate(cols):
                rest, pre = reduce(v)
                if rest:
                    echelon[rest.bit_length() - 1] = (rest, pre ^ 1 << n)
            new = 0
            for v in project:
                rest, pre = reduce(v)
                if rest:
                    self.gens[s + 1].append(t)
                    self.diff[s].append(
                        [base[n] for n in range(len(base)) if rest >> n & 1]
                    )
                    # generators of degree t come last in the basis of C_{s+1} in degree t
                    echelon[rest.bit_length() - 1] = (
                        rest,
                        pre ^ 1 << len(cols) + new,
                    )
                    new += 1
            target = self.basis(s + 1, t)
            cols = self.images(s, t)
            # H_s = section . projection
            sections = [reduce(v)[1] for v in project]
            table = {
                q: [base[n] for n, v in enumerate(sections) if v >> k & 1]
                for k, q in enumerate(target)
            }
            self.contraction[s, t] = {
                q: places for q, places in table.items() if places
            }
            # the projection of C_{s+1} to its cycles: 1 - section . d
            project = [1 << n ^ reduce(v)[1] for n, v in enumerate(cols)]


def lean(r: Resolution) -> str:
    """The Lean file: the same data as literals."""

    def pairs(x: list[Pair]) -> str:
        return "[" + ", ".join(f"({a}, {b})" for a, b in x) + "]"

    def entry(q: Pair, x: list[Pair]) -> str:
        return f"(({q[0]}, {q[1]}), {pairs(x)})"

    def block(items: list[str]) -> str:
        return "[" + ", ".join(items) + "]"

    def wrapped(text: str) -> str:
        return "\n".join(
            textwrap.wrap(
                text,
                98,
                initial_indent="    ",
                subsequent_indent="      ",
                break_long_words=False,
                break_on_hyphens=False,
            )
        )

    length = max(s for s, g in enumerate(r.gens) if g) + 1
    contraction = [
        block(
            [
                block(
                    [
                        entry(q, x)
                        for q, x in r.contraction.get((s, t), {}).items()
                    ]
                )
                for t in range(r.top + 1)
            ]
        )
        for s in range(length)
    ]
    return HEADER.format(
        top=r.top,
        gens=wrapped(block([str(r.gens[s]) for s in range(length)])),
        diff=wrapped(
            block([block([pairs(x) for x in r.diff[s]]) for s in range(length)])
        ),
        contraction=wrapped("[")
        + "\n"
        + ",\n".join(map(wrapped, contraction))
        + "]",
    )


HEADER = """import AtlasOfSpheres.Theory.Steenrod.SteenrodResolutionCheck

/-!
# A minimal resolution over the Steenrod algebra up to degree {top}: the data

Generated by `scripts/ext_certificate.py {top}`; do not edit. Nothing here is trusted: the theorems
are in `AtlasOfSpheres/Theory/Steenrod/SteenrodExt.lean`, which checks these lists.
-/

namespace AtlasOfSpheres

/-- Generators, differentials and contraction, for the degrees `≤ {top}`. -/
def steenrodCertificate : ExtCertificate where
  top := {top}
  gens :=
{gens}
  diff :=
{diff}
  contraction :=
{contraction}

end AtlasOfSpheres
"""


if __name__ == "__main__":
    sys.stdout.write(lean(Resolution(int(sys.argv[1]))))
