"""The prime ideals of the essay: real motives have 14 supports, the loss of type for abelian groups, the primes of the
Milnor-Witt K-theory of the reals in degree 0; the order of the Dehn twist; the series in Lawson and Naumann."""

from itertools import combinations

from test_spheres_from_discs import row
from test_sullivan_tables import ESSAYS

# Balmer and Gallauer's six points: the higher point lies in the closure of the lower one
UP = {
    "M0": {"L0", "M1", "N0"},
    "M1": {"L1", "N1"},
    "L0": {"L1"},
    "N0": {"N1"},
    "L1": set(),
    "N1": set(),
}


def test_fourteen_supports() -> None:
    sets = [set(c) for r in range(7) for c in combinations(UP, r)]
    closed = [c for c in sets if all(UP[x] <= c for x in c)]
    assert len(closed) == 14
    text = (ESSAYS / "prime-ideals.md").read_text(encoding="utf-8")
    assert "there are 14 (Corollary 1.4" in text


def test_a_loss_of_one() -> None:
    """The free set C_p has the marks (p, 0): they satisfy the congruence of the Burnside ring."""
    for p in (2, 3, 5):
        d1, dg = p, 0
        assert (d1 + (p - 1) * dg) % p == 0


def test_rank_and_signature_meet_at_two() -> None:
    """A form a<1> + b<-1>: rank and signature agree modulo 2 and modulo no odd prime."""
    pairs = [(a + b, a - b) for a in range(-6, 7) for b in range(-6, 7)]
    assert all((r - s) % 2 == 0 for r, s in pairs)
    for p in (3, 5, 7):
        assert {(r % p, s % p) for r, s in pairs} == {
            (x, y) for x in range(p) for y in range(p)
        }


def test_dehn_twists() -> None:
    text = (ESSAYS / "kervaire-invariant-one.md").read_text(encoding="utf-8")
    cells = [
        int(x)
        for c in row("$n$, even", text)
        for x in c.split(",")
        if x.strip().isdigit()
    ]
    assert [2 * n + 2 for n in cells] == [(1 << j) - 2 for j in range(3, 8)]


def test_series_of_lawson_and_naumann() -> None:
    """c = -1 + 4 x c^3 as a power series in x = t^-3."""
    c = [-1, 0, 0, 0]
    for _ in range(4):
        cube = [
            sum(
                c[i] * c[j] * c[n - i - j]
                for i in range(n + 1)
                for j in range(n + 1 - i)
            )
            for n in range(4)
        ]
        c = [-1] + [4 * cube[n - 1] for n in range(1, 4)]
    assert c == [-1, -4, -48, -768]
