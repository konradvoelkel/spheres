"""The essay on combing spheres: the two combs, the tables of levels and of vector fields, the quadratic map."""

import re
from itertools import product
from pathlib import Path

ESSAYS = Path(__file__).parents[1] / "web/content/essays"

TEXT = (ESSAYS / "combing-spheres.md").read_text(encoding="utf-8")


def row(label: str, table: str) -> list[str]:
    line = next(x for x in table.splitlines() if x.startswith(f"| {label} |"))
    return [x.strip() for x in line.strip("|").split("|")][1:]


def sphere(p: int) -> list[tuple[int, int, int]]:
    return [
        (x, y, z)
        for x, y, z in product(range(p), repeat=3)
        if (x * x + y * y + z * z) % p == 1
    ]


def cross(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, int, int]:
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def level(squares: set[int], m: int) -> int:
    n, sums = 1, set(squares)
    while m - 1 not in sums:
        sums = {(a + b) % m for a in sums for b in squares}
        n += 1
    return n


def test_a_rotation_without_poles() -> None:
    for p in (3, 5, 7, 11):
        a, b = next(
            (a, b)
            for a, b in product(range(p), repeat=2)
            if (a * a + b * b + 1) % p == 0
        )
        assert all(any(c % p for c in cross((a, b, 1), x)) for x in sphere(p))
    assert len(sphere(3)) == 6


def test_muellers_matrix() -> None:
    for p in (11, 23, 37, 43):
        w = next(w for w in range(p) if (w * w - w + 2) % p == 0)
        for x, y, z in sphere(p):
            second = (
                -y + z + 1,
                (1 - w) * x + y + (1 + w) * z + w,
                -x - y + 2 * z + 1 - w,
            )
            third = (
                w * y + (2 - w) * z,
                (1 - 2 * w) * x + (1 + w) * y + 3 * z + 1,
                -2 * x + (2 - w) * z - w,
            )
            det = sum(
                a * b
                for a, b in zip((x, y, z), cross(second, third), strict=True)
            )
            assert (det - 2 + w) % p == 0


def test_levels() -> None:
    for p in (3, 5, 7, 11, 13, 17, 19, 23):
        assert level({a * a % p for a in range(p)}, p) == (
            1 if p % 4 == 1 else 2
        )

    # Q_2: a primitive solution of a sum of n + 1 squares = 0 exists iff it exists modulo 8
    def isotropic(n: int) -> bool:
        return any(
            sum(a * a for a in v) % 8 == 0 and any(a % 2 for a in v)
            for v in product(range(8), repeat=n)
        )

    assert [isotropic(n) for n in range(2, 6)] == [False, False, False, True]
    assert -15 % 8 == 1


def test_thresholds() -> None:
    table = {
        int(n): int(bound)
        for line, bound in re.findall(
            r"^\| (\$S\^\{?\d+.*?) \| (\d+) \|$", TEXT, re.M
        )
        for n in re.findall(r"S\^\{?(\d+)", line)
    }
    assert table == {
        n: max(2**e for e in range(9) if 2**e <= 2 * n + 1)
        for n in range(2, 15, 2)
    }


def fields(n: int) -> int:
    m, e = n + 1, 0
    while m % 2 == 0:
        m, e = m // 2, e + 1
    return int(2 ** (e % 4) + 8 * (e // 4) - 1)


def test_vector_fields() -> None:
    assert [int(c) for c in row("fields", TEXT)] == [
        fields(int(c)) for c in row("$n$", TEXT)
    ]
