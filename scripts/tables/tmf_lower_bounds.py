"""Lower bounds for the order of the 2-primary stable stems from the image in tmf and the image of J (proofs/tmf-lower-bounds.md).

    uv run python scripts/tables/tmf_lower_bounds.py     # the pattern modulo 192 and the unknown stems to 191

A_n is the image of the stem n in the K(1)-local sphere (the image of J and the elements mu; Adams), h_n the image in pi_n(tmf)
(Behrens-Mahowald-Quigley, Theorem 1.2). Both are quotients of the stem, so it has at least |A_n| |h_n| / q_n elements, q_n the order
of the largest common quotient. The groups of tmf are read from the atlas's table `tmf_two_primary`.
"""

from __future__ import annotations

import re
from functools import cache
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]
# Theorem 9.26 of Bruner-Rognes: where the towers under B of the eight summands ko[0..7] start, in degrees 1 and 2 mod 8
TOWERS = {
    1: (1, 25, 57, 81, 97, 129, 153, 177),
    2: (2, 26, 50, 82, 98, 122, 154, 178),
}
PERIOD = 192


@cache
def torsion() -> dict[int, list[int]]:
    """The torsion of pi_k(tmf) at 2 for k < 192, as the exponents of its cyclic summands."""
    data = yaml.load(
        (ROOT / "data/atlas.yaml").read_text(), Loader=yaml.CSafeLoader
    )
    table = next(t for t in data["tables"] if t["id"] == "tmf_two_primary")
    out = {}
    for c in table["cells"]:
        logs = []
        for a in c["value"]["plain"].replace(" ", "").split("+"):
            m = re.fullmatch(r"\(?Z/(\d+)\)?(?:\^(\d+))?", a)
            if m:
                logs += [int(m[1]).bit_length() - 1] * int(m[2] or 1)
        out[c["source"]["k"]] = sorted(logs, reverse=True)
    return out


def tmf_image(n: int) -> list[int]:
    """h_n for n >= 1, the exponents of its cyclic summands."""
    k = n % PERIOD
    group = list(torsion()[k])
    if n <= 3:  # everything
        return group
    for _ in range(sum(k >= s for s in TOWERS.get(n % 8, ()))):
        group.remove(1)  # the towers; what is left is the B-power torsion
    if n % 24 == 3:
        group = []
    return sorted(group + ([1] if n % 8 in (1, 2) else []), reverse=True)


def j_image(n: int) -> list[int]:
    """A_n at 2 (Adams, J(X) IV, Theorems 1.1 to 1.6; the Adams conjecture in the degrees 7 mod 8)."""
    if n in (1, 2):
        return [1]
    r = n % 8
    if r == 0:
        return [1]
    if r == 1:
        return [1, 1]
    if r == 2:
        return [1]
    if r in (3, 7):
        return [((n + 1) & -(n + 1)).bit_length()]  # 8 in 3 mod 8, 2^(v(n+1)+1)
    return []


def common(a: list[int], h: list[int]) -> int:
    """log2 of the order of the largest common quotient."""
    return sum(min(x, y) for x, y in zip(a, h, strict=False))


def bound(n: int) -> int:
    """log2 of the lower bound for the order of the 2-primary part of the stem n >= 1."""
    a, h = j_image(n), tmf_image(n)
    return sum(a) + sum(h) - common(a, h)


def residues() -> list[int]:
    """The residues of n modulo 192 for which h_n is not 0 (n >= 4)."""
    return [r for r in range(PERIOD) if tmf_image(r + PERIOD)]


def main() -> None:
    print("h_n is not 0 for n = r mod 192:", residues())
    print("stem, bound, from J alone, more (stems 91 to 191)")
    for n in range(91, 192):
        more = bound(n) - sum(j_image(n))
        if more:
            print(n, bound(n), sum(j_image(n)), f"+{more}", tmf_image(n))


if __name__ == "__main__":
    main()
