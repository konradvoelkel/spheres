"""The solver of scripts/stems/unstable_structures.py against brute force."""

import random
from itertools import combinations, product

from unstable_groups import Group
from unstable_structures import (
    Structure,
    exponent,
    homomorphism,
    image,
    structures,
)


def some(rng: random.Random, size: int) -> tuple[list[int], Structure]:
    f = sorted((rng.randint(0, 4) for _ in range(size)), reverse=True)
    return f, tuple(
        sum(1 << j for j in range(i) if f[j] > f[i] and rng.random() < 0.45)
        for i in range(size)
    )


def deeper(f: list[int], above: int) -> list[int]:
    places = [j for j, g in enumerate(f) if g > above]
    return [
        sum(1 << j for j in c)
        for k in range(len(places) + 1)
        for c in combinations(places, k)
    ]


def multiple(g: Group, x: int, k: int) -> int:
    for _ in range(k):
        x = g.double(x)
    return x


def test_homomorphisms() -> None:
    rng = random.Random(5)
    answers = []
    for _ in range(400):
        fa, a = some(rng, rng.randint(1, 3))
        fb, b = some(rng, rng.randint(1, 4))
        shift = rng.randint(-1, 2)
        kill = rng.choice([None, 1, 2])
        lead = [
            sum(
                1 << j
                for j, g in enumerate(fb)
                if g == f + shift and rng.random() < 0.6
            )
            for f in fa
        ]
        g = Group(b)
        values = [
            [g.add(x, t) for t in deeper(fb, f + shift)]
            for x, f in zip(lead, fa, strict=True)
        ]
        found = any(
            all(g.double(v[i]) == image(g, v, a[i]) for i in range(len(a)))
            and (kill is None or not any(multiple(g, x, kill) for x in v))
            for v in product(*values)
        )
        assert homomorphism(a, fa, b, fb, lead, shift, kill) == found
        answers.append(found)
    assert 20 < answers.count(False) < 380


def isomorphic(a: Structure, b: Structure, f: list[int]) -> bool:
    """By an isomorphism that is the identity on the page."""
    g = Group(b)
    values = [
        [g.add(1 << i, t) for t in deeper(f, f[i])] for i in range(len(f))
    ]
    return any(
        all(g.double(v[i]) == image(g, v, a[i]) for i in range(len(a)))
        for v in product(*values)
    )


def test_no_structure_is_missing() -> None:
    rng = random.Random(3)
    for _ in range(60):
        size = rng.randint(2, 4)
        f = sorted((rng.randint(0, 6) for _ in range(size)), reverse=True)
        seen = [
            sum(
                1 << j
                for j in range(i)
                if f[j] == f[i] + 1 and rng.random() < 0.5
            )
            for i in range(size)
        ]
        listed = structures(f, seen)
        assert listed is not None
        for a in product(
            *([s | t for t in deeper(f, f[i] + 1)] for i, s in enumerate(seen))
        ):
            assert any(isomorphic(a, b, f) for b in listed)


def test_exponent() -> None:
    rng = random.Random(7)
    for _ in range(200):
        f, a = some(rng, rng.randint(1, 5))
        g = Group(a)
        i = rng.randrange(len(a))
        orders = [
            next(k for k in range(9) if not multiple(g, g.add(1 << i, t), k))
            for t in deeper(f, f[i])
        ]
        assert exponent(a, f, i) == min(orders)


def test_a_map_settles_a_hidden_doubling() -> None:
    """A class x whose double may be y, two filtrations up; if x goes to a
    class of order 2 under a map that keeps y, then 2x = 0."""
    page, seen = [3, 1], [0, 0]
    both = structures(page, seen)
    assert both is not None
    assert sorted(Group(a).partition() for a in both) == [(1, 1), (2,)]
    left = [
        a
        for a in both
        if homomorphism(a, page, (0, 0), [3, 1], [0b01, 0b10], 0)
    ]
    assert [Group(a).partition() for a in left] == [(1, 1)]
