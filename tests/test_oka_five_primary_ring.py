"""Oka 1975, Part III, p. 435-436: the additive basis of the 5-primary stems outside the image of J, against our table of the
Adams-Novikov spectral sequence at 5, stem by stem."""

from __future__ import annotations

import json
from collections import Counter
from pathlib import Path

P, Q = 5, 8
TABLE = Path(__file__).parents[1] / "data/ext/adams-novikov-5.json"


def basis(last: int) -> Counter[int]:
    """The length of the group in each stem, from the monomials that the relations (22.3) to (23.10) leave."""

    def beta(s: int) -> int:
        return (s * P + s - 1) * Q - 2

    b, a = beta(1), Q - 1
    epsilon = {
        i: (P * P + i) * Q - 2 for i in range(1, P)
    }  # degree of beta_P is that of epsilon_{P-1}
    lam = {i: (2 * P * P + i) * Q - 4 for i in range(1, P - 2)}
    kappa = [(P * P + (s + 2) * P + s + 1) * Q - 5 for s in range(1, P - 2)]
    phi = a + beta(2) + beta(P - 1) - b  # (23.9)
    stems = [r * b for r in range(1, last // b + 1)]
    stems += [a + r * b for r in range(1, P)]
    for s in [*range(2, P), *range(P + 1, 2 * P - 1)]:
        stems += [r * b + beta(s) for r in range(P)]
        stems += [
            a + r * b + beta(s)
            for r in range(P)
            if not (r and P < s <= 2 * P - 3)
        ]
    top = beta(2) + beta(P - 1)
    stems += [r * b + top for r in range(P)]
    stems += [a + r * b + top for r in range(P - 1)]
    stems += [r * b + (P * P + 1) * Q - 3 for r in range(P)]  # epsilon'
    stems += [r * b + k for k in kappa for r in range(P)]
    stems += list(epsilon.values())
    stems += [a + x for i, x in epsilon.items() if i < P - 2]
    stems += [phi, phi]  # of order p^2: p phi = alpha_1 epsilon_{P-1}, (22.9)
    stems += [*lam.values(), a + lam[1], (2 * P * P + 1) * Q - 5]
    return Counter(x for x in stems if x <= last)


def test_the_basis_has_the_order_of_every_stem() -> None:
    table = json.loads(TABLE.read_text())
    last = table["stems_to"]
    ours = Counter({s: left for s, _, left in table["stems"] if left})
    assert last == 404
    assert basis(last) == ours
    assert ours.total() == 81


def test_the_stems_the_essay_lists() -> None:
    assert sorted(basis(126)) == [38, 45, 76, 83, 86, 93, 114, 121, 124]
