"""Two computations after Mark Behrens: a congruence between modular forms for beta_1 at 5, root invariants at 3."""

import re
from pathlib import Path

from atlas.kinds import cell_key
from conftest import real_atlas, real_table
from test_classical_spectra import group, part

N = 60
Series = list[int]


def sigma(n: int, k: int) -> int:
    return sum(d**k for d in range(1, n + 1) if n % d == 0)


def mul(a: Series, b: Series) -> Series:
    return [sum(a[i] * b[n - i] for i in range(n + 1)) for n in range(N)]


def double(f: Series) -> Series:
    """f(q^2)"""
    return [0 if n % 2 else f[n // 2] for n in range(N)]


def test_the_square_of_delta_modulo_five() -> None:
    e2 = [1] + [-24 * sigma(n, 1) for n in range(1, N)]
    e4 = [1] + [240 * sigma(n, 3) for n in range(1, N)]
    e6 = [1] + [-504 * sigma(n, 5) for n in range(1, N)]
    disc = [
        (x - y) // 1728
        for x, y in zip(mul(e4, mul(e4, e4)), mul(e6, e6), strict=True)
    ]
    assert disc[:4] == [0, 1, -24, 252]
    delta = [2 * x - y for x, y in zip(double(e2), e2, strict=True)]
    eps = [(x - y) // 240 for x, y in zip(e4, double(e4), strict=True)]
    assert delta[:4] == [1, 24, 24, 96]
    assert eps[:5] == [0, 1, 8, 28, 64]
    square = mul(disc, disc)
    assert [n for n in range(14) if square[n] % 5] == [2, 3, 7, 12, 13]
    left = [x - y for x, y in zip(double(square), square, strict=True)]
    root = mul(
        mul(delta, eps),
        [x + y for x, y in zip(mul(delta, delta), eps, strict=True)],
    )
    assert all(
        (x + y) % 5 == 0 for x, y in zip(left, mul(root, root), strict=True)
    )


def beta(m: int, j: int) -> int:
    """The stem of beta_{m/j} at p = 3."""
    return (4 * m - j) * 4 - 2


def test_root_invariants_at_three() -> None:
    text = (
        Path(__file__).parents[1] / "web/content/essays/the-root-invariant.md"
    ).read_text(encoding="utf-8")
    section = text.split("## At the prime 3")[1].split("\n## ")[0]
    first, second = re.findall(r"^\| stem \| (.*) \|$", section, re.M)
    source = [int(x) for x in first.split(" | ")]
    target = [
        int(re.sub(r"\[(\d+)\].*", r"\1", x)) for x in second.split(" | ")
    ]
    assert source == [4 * i - 1 for i in (1, 2, 3, 3, 4, 5, 6, 6)]
    assert target == [
        beta(1, 1),
        2 * beta(1, 1) + 3,
        beta(3, 2),
        beta(3, 1),
        5 * beta(1, 1),
        beta(5, 1),
        beta(6, 2),
        beta(6, 1),
    ]
    assert all(t >= 3 * s for s, t in zip(source, target, strict=True))
    atlas, table = real_atlas(), real_table()
    for t in target:
        v = atlas.group_value(
            table, "classical_stable", cell_key({}, {"k": t}), "integral"
        )
        assert v is not None
        assert part(group(v["plain"])[1], 3), t
