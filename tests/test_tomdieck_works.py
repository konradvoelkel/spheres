"""Degrees of equivariant maps after Tammo tom Dieck, as the essay `degrees-with-symmetry` states them."""

from collections.abc import Iterable
from fractions import Fraction
from itertools import permutations, product
from math import gcd, prod

Perm = tuple[int, ...]
Group = frozenset[Perm]


def mul(a: Perm, b: Perm) -> Perm:
    return tuple(a[i] for i in b)


def inv(a: Perm) -> Perm:
    return tuple(sorted(range(len(a)), key=a.__getitem__))


def closure(gens: Iterable[Perm], n: int) -> Group:
    gens = list(gens)
    seen = {tuple(range(n))}
    todo = list(seen)
    while todo:
        x = todo.pop()
        for g in gens:
            y = mul(x, g)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return frozenset(seen)


def conj(h: Group, g: Perm) -> Group:
    gi = inv(g)
    return frozenset(mul(mul(g, x), gi) for x in h)


def even(p: Perm) -> bool:
    return (
        sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p)))
        % 2
        == 0
    )


C2: Group = closure([(1, 0)], 2)
C5: Group = closure([(1, 2, 3, 4, 0)], 5)
C7: Group = closure([(1, 2, 3, 4, 5, 6, 0)], 7)
S3: Group = frozenset(permutations(range(3)))
A5: Group = frozenset(p for p in permutations(range(5)) if even(p))


class Burnside:
    """Table of marks of a group all of whose subgroups have two generators."""

    def __init__(self, g: Group) -> None:
        n = len(next(iter(g)))
        self.g = g
        subgroups = {closure(p, n) for p in product(g, repeat=2)}
        classes: list[list[Group]] = []
        while subgroups:
            h = next(iter(subgroups))
            c = {conj(h, x) for x in g}
            subgroups -= c
            classes.append(sorted(c, key=sorted))
        self.classes = sorted(
            classes, key=lambda c: (-len(c[0]), sorted(map(sorted, c)))
        )
        self.weyl = [len(g) // len(c) // len(c[0]) for c in self.classes]
        # |(G/K)^H| = |W K| * number of conjugates of K that contain H
        self.marks = [
            [w * sum(h[0] <= k for k in ks) for h in self.classes]
            for ks, w in zip(self.classes, self.weyl, strict=True)
        ]

    def contains(self, x: list[int]) -> bool:
        """Is x (one number for each class of subgroups, the largest first) a difference of G-sets?"""
        rest = [Fraction(v) for v in x]
        for i, row in enumerate(self.marks):
            c = rest[i] / row[i]
            if c.denominator != 1:
                return False
            rest = [r - c * m for r, m in zip(rest, row, strict=True)]
        return not any(rest)

    def picard(self) -> int:
        units = sum(
            self.contains(list(s))
            for s in product((1, -1), repeat=len(self.classes))
        )
        phi = [sum(gcd(a, w) == 1 for a in range(1, w + 1)) for w in self.weyl]
        q = Fraction(prod(phi) * units, 2 ** len(self.classes))
        assert q.denominator == 1
        return int(q)


def orders(b: Burnside) -> list[int]:
    return [len(c[0]) for c in b.classes]


def test_reflection() -> None:
    b = Burnside(C2)
    for x, y in product(range(-6, 7), repeat=2):  # [fixed points, all points]
        assert b.contains([x, y]) == ((x - y) % 2 == 0)


def test_s3() -> None:
    b = Burnside(S3)
    assert orders(b) == [6, 3, 2, 1]
    assert b.marks == [[1, 1, 1, 1], [0, 2, 0, 2], [0, 0, 1, 3], [0, 0, 0, 6]]
    for g, c3, c2, one in product(
        range(-3, 4), range(-3, 4), range(-3, 4), range(-6, 7)
    ):
        assert b.contains([g, c3, c2, one]) == (
            (one + 3 * c2 + 2 * c3) % 6 == 0 and (c3 - g) % 2 == 0
        )


def test_a5() -> None:
    b = Burnside(A5)
    assert orders(b) == [60, 12, 10, 6, 5, 4, 3, 2, 1]
    assert prod(b.weyl) == 1440
    for x in product((0, 1), repeat=8):
        g, a4, d5, d3, c5, v4, c3, c2 = x
        for one in range(60):
            rule = (
                (c5 - d5) % 2 == 0
                and (c3 - d3) % 2 == 0
                and (c2 - v4) % 2 == 0
                and (v4 - a4) % 3 == 0
                and (one + 15 * c2 + 20 * c3 + 24 * c5) % 60 == 0
            )
            assert b.contains([*x, one]) == rule
        assert g in (0, 1)
    # the element that is 1 on the whole group and 0 on every proper subgroup
    assert b.contains([1, 0, 0, 0, 0, 0, 0, 0, 0])
    assert not Burnside(S3).contains([1, 0, 0, 0])


def test_index_is_product_of_weyl_groups() -> None:
    for g in (C2, C5, C7, S3, A5):
        b = Burnside(g)
        assert prod(b.marks[i][i] for i in range(len(b.classes))) == prod(
            b.weyl
        )


def test_printed_formula_20() -> None:
    """Invent. Math. 47, p. 277, (20) for S3, H = 1 and a set with one point: the printed coefficient fails."""

    def normalizer(h: Group) -> Group:
        return frozenset(x for x in S3 if conj(h, x) == h)

    def total(printed: bool) -> int:
        out = 0
        for c in Burnside(S3).classes:
            k = c[0]
            if len(k) == 6:  # not cyclic
                continue
            nk = normalizer(k)
            phi = sum(gcd(a, len(k)) == 1 for a in range(1, len(k) + 1))
            out += (len(nk) // len(nk) if printed else len(S3) // len(nk)) * phi
        return out

    assert total(printed=True) == 4
    assert total(printed=False) == 6


def test_picard_orders() -> None:
    assert [Burnside(g).picard() for g in (C2, C5, C7, S3, A5)] == [
        1,
        2,
        3,
        1,
        2,
    ]


def test_powers_of_z() -> None:
    """The degrees (all points, fixed points) = (k, 1) of z -> z^k generate {(x, y): x = k y mod p} with (p, 0)."""
    for p, k in ((5, 2), (7, 3), (3, 2)):
        gen = {
            ((a * k + b * p), a) for a in range(-4, 5) for b in range(-20, 21)
        }
        for x, y in product(range(-10, 11), range(-4, 5)):
            assert ((x, y) in gen) == ((x - k * y) % p == 0)


def test_weights_of_the_map_of_degree_one() -> None:
    """(z, w) -> (conj(z)^a w^b, z^q + w^p), weights p, q on the left and 1, pq on the right, -ap + bq = 1."""
    p, q, a, b = 2, 3, 1, 1
    assert (
        -a * p + b * q == 1
    )  # the weight of the first entry, and the degree of the map
    assert p * q == q * p
