"""The groups of homotopy spheres from the stable stems of the atlas (SPEC §6.6, proofs/homotopy-spheres.md).

For n >= 5 there is an exact sequence 0 -> bP_{n+1} -> Theta_n -> coker J_n -> Z/2 -> bP_n -> 0, whose last map but one is the
Kervaire invariant (Kervaire-Milnor); it splits (Brumfiel). So Theta_n follows from the order of bP_{n+1}, a formula in Bernoulli
numbers, and from the stem modulo the image of J. A stem that is known at some primes only gives the parts at these primes, and a
stem with a bounded order gives a bound.

Pure: it reads the values from the resolved atlas and gets the two files it needs beside it as arguments.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Iterable, Mapping
from dataclasses import dataclass, field
from typing import Any

from . import terms as T
from .candidates import Table
from .expr import adams_m, bernoulli
from .kinds import cell_key
from .model import Atlas

# Browder; Mahowald-Tangora; Barratt-Jones-Mahowald; Hill-Hopkins-Ravenel; Lin-Wang-Xu for 126, a recent preprint
KERVAIRE_ONE = (2, 6, 14, 30, 62, 126)
# the last dimension of the table: the last one with an element of Kervaire invariant one
LAST = 126
# At p >= 29 the cokernel of J begins in stem 2p(p-1) - 2 >= 1622; the tables of the primes to 23 say what is there.
TABLES = (3, 5, 7, 11, 13, 17, 19, 23)

type Exponents = tuple[
    int, int
]  # the order of a p-group: p^at_least to p^at_most


@dataclass(frozen=True)
class Part:
    """The p-primary part: its order, and its cyclic summands where the group is known."""

    order: Exponents
    group: tuple[int, ...] | None


@dataclass
class Sphere:
    n: int
    bp: int
    parts: dict[int, Part] = field(default_factory=dict[int, Part])
    own: bool = False  # rests on a stem that the atlas concluded itself

    @property
    def order(self) -> tuple[int, int]:
        low = high = self.bp
        for p, part in self.parts.items():
            low, high = low * p ** part.order[0], high * p ** part.order[1]
        return low, high

    @property
    def group(self) -> tuple[int, ...] | None:
        """The cyclic summands beside bP_{n+1}, or None."""
        out: list[int] = []
        for _, part in sorted(self.parts.items()):
            if part.group is None:
                return None
            out += part.group
        return tuple(out)


def bp_order(n: int) -> int:
    """The order of bP_{n+1}, n >= 5 (Kervaire-Milnor; Isaksen-Wang-Xu 2023, Theorem 1.5)."""
    if n % 2 == 0:
        return 1
    if n % 4 == 1:
        return 1 if n + 1 in KERVAIRE_ONE else 2
    k = (n + 1) // 4
    numerator = abs(4 * bernoulli(2 * k) / k).numerator
    return int(2 ** (2 * k - 2) * (2 ** (2 * k - 1) - 1) * numerator)


def prime_of(q: int) -> int:
    return next(p for p in range(2, q + 1) if q % p == 0)


def exponent(q: int, p: int) -> int:
    e = 0
    while q % p == 0:
        q, e = q // p, e + 1
    return e


def image_of_j(n: int, p: int) -> int:
    """The exponent of p in the order of the image of J, which is cyclic."""
    if n % 4 == 3:
        return exponent(adams_m(n), p)
    return int(p == 2 and n % 8 in (0, 1))


def without_j(n: int, p: int, summands: Iterable[int]) -> tuple[int, ...]:
    """The p-primary part of the stem modulo the image of J, a direct summand."""
    rest = Counter(summands)
    if j := image_of_j(n, p):
        if not rest[p**j]:
            raise ValueError(
                f"stem {n} has no summand Z/{p**j} for the image of J"
            )
        rest[p**j] -= 1
    return tuple(sorted(rest.elements()))


def kernel_of_kervaire(n: int, part: Part) -> Part:
    """The elements of Kervaire invariant 0, a subgroup of index 2 where there is one of invariant 1."""
    if n not in KERVAIRE_ONE:
        return part
    low, high = part.order
    # every subgroup of index 2 of (Z/2)^r is (Z/2)^(r-1); of other groups it is not determined by its index
    known = part.group is not None and set(part.group) == {2}
    group = part.group[1:] if known and part.group else None
    return Part((low - 1, high - 1), group)


@dataclass
class Stem:
    """What the atlas has of a stem: the whole group, or its parts at single primes."""

    whole: tuple[int, ...] | None = None
    parts: dict[int, tuple[int, ...]] = field(
        default_factory=dict[int, tuple[int, ...]]
    )
    orders: dict[int, Exponents] = field(default_factory=dict[int, Exponents])
    own: bool = False


def _concluded(A: Atlas, item: str) -> bool:
    for items in (A.entries, A.tables, A.families):
        if item in items:
            return items[item].get("conclusion") == "atlas"
    return False


def read_stem(A: Atlas, table: Table, n: int) -> Stem:
    slot = table["classical_stable", cell_key({}, {"k": n}), "sections"]
    out = Stem()
    for base in slot["pick"]:
        c = slot["cands"][slot["pick"][base]]
        if base == "integral" and not c.localization and c.term is not None:
            nf = T.normalize(c.term, A.voc)
            if c.status == "proved" and nf.concrete and nf.integral:
                out.whole, out.own = nf.torsion, _concluded(A, c.origin_id)
                return out
    for c in slot["cands"]:
        loc = c.localization or {}
        if loc.get("kind") != "completion":
            continue
        p, own = loc["at"], _concluded(A, c.origin_id)
        if c.term is not None and c.status == "proved":
            nf = T.normalize(c.term, A.voc)
            if nf.concrete:
                out.parts[p] = tuple(
                    q for q in nf.torsion + nf.ltorsion if q % p == 0
                )
                out.own |= own
        elif order := (c.bounds or {}).get("order"):
            low, high = out.orders.get(p, (0, 10**6))
            out.orders[order["p"]] = (
                max(low, order.get("log_min", 0)),
                min(high, order.get("log_max", 10**6)),
            )
            out.own |= own
    return out


def sphere(
    n: int,
    stem: Stem,
    ranges: Mapping[int, Exponents],
    odd: Mapping[int, Mapping[int, int]],
) -> Sphere:
    """Theta_n, n >= 5. `ranges`: the exponent of 2 in the orders of the later stems; `odd`: for the primes from 3 to 23 the
    most that the Adams-Novikov spectral sequence leaves of the cokernel of J, by stem."""
    out = Sphere(n, bp_order(n), own=stem.own)
    if stem.whole is not None:
        primes = sorted({prime_of(q) for q in stem.whole})
        found = {p: [q for q in stem.whole if q % p == 0] for p in primes}
    else:
        found = {p: list(g) for p, g in stem.parts.items()}
        for p in (2, *TABLES):
            if p in found:
                continue
            j = image_of_j(n, p)
            if p == 2:
                order = ranges[n]
                if own := stem.orders.get(2):
                    order = max(order[0], own[0]), min(order[1], own[1])
                out.own = True  # the ranges are counted by the atlas
            elif p in stem.orders:
                order = stem.orders[p]
            else:
                if odd[p].get(n, 0):  # only an upper bound: a value is needed
                    raise ValueError(f"stem {n}: no value at {p}")
                order = (j, j)
            low, high = order[0] - j, order[1] - j
            if low < 0 or high < low:
                raise ValueError(f"stem {n}: no order at {p}: {order}")
            group = (p,) * high if low == high <= 1 else None
            out.parts[p] = kernel_or_all(n, p, Part((low, high), group))
    for p, summands in found.items():
        rest = without_j(n, p, summands)
        e = sum(exponent(q, p) for q in rest)
        out.parts[p] = kernel_or_all(n, p, Part((e, e), rest))
    out.parts = {
        p: x for p, x in sorted(out.parts.items()) if x.order != (0, 0)
    }
    return out


def kernel_or_all(n: int, p: int, part: Part) -> Part:
    return kernel_of_kervaire(n, part) if p == 2 else part


def spheres(
    A: Atlas,
    table: Table,
    ranges: Mapping[int, Exponents],
    odd: Mapping[int, Mapping[int, int]],
) -> list[Sphere]:
    """n = 1 to LAST. Theta_n = 0 for n <= 4: trivial for 1 and 2, Perelman for 3, Kervaire-Milnor for 4 (h-cobordism classes)."""
    low = [Sphere(n, 1) for n in range(1, 5)]
    return low + [
        sphere(n, read_stem(A, table, n), ranges, odd)
        for n in range(5, LAST + 1)
    ]


def inputs(
    ranges: dict[str, Any], tables: Mapping[int, dict[str, Any]]
) -> tuple[dict[int, Exponents], dict[int, dict[int, int]]]:
    """The two arguments of `spheres` from data/ext/stem-ranges-lwx-2.json and data/ext/adams-novikov-P.json."""
    for p, doc in tables.items():
        if doc["stems_to"] < LAST:
            raise ValueError(f"the table at {p} ends in stem {doc['stems_to']}")
    return (
        {k: (low, high) for k, low, high in ranges["rows"]},
        {
            p: {k: left for k, _, left in doc["stems"] if left}
            for p, doc in tables.items()
        },
    )


def to_json(s: Sphere) -> dict[str, Any]:
    """Orders as strings: they pass 2^53."""
    low, high = s.order
    group = s.group
    return {
        "n": s.n,
        "bp": str(s.bp),
        "order": [str(low), str(high)],
        "group": None if group is None else list(group),
        "parts": {
            str(p): {
                "exponent": list(x.order),
                "group": None if x.group is None else list(x.group),
            }
            for p, x in s.parts.items()
        },
        "concluded_here": s.own,
    }
