"""Unstable $C_2$-equivariant groups pi_{a,b}(S^{p,q}) from the classical groups of spheres.

The formulas and their proofs are in `proofs/c2-unstable-splitting.md`; the numbers of its sections stand at each
case below. Input: the classical groups pi_i(S^n) and the groups `MOD2` of maps out of suspended projective planes.
`cell` returns the direct sum as a list of orders of cyclic groups (0 for Z), or None where no formula applies.

    uv run python scripts/tables/c2_unstable.py          # the cells of the two tables, one per line
"""

from __future__ import annotations

import re
import sys
from collections import Counter
from collections.abc import Callable, Iterator
from pathlib import Path

type Group = list[int]  # orders of cyclic summands, 0 for Z
type Classical = Callable[[int, int], Group | None]  # (n, i) -> pi_i(S^n)

# M(p, k) = [Sigma^{p+k-2} RP^2, S^p], an extension of the 2-torsion of pi_{p+k-1} by pi_{p+k}/2 in which twice a
# lift of x is x∘eta (§5). Rows p = 3 to 8, columns k = 0 to 7; p = 1 gives 0 and p = 2 is row 3 moved by one.
MOD2: dict[int, tuple[Group, ...]] = {
    3: ([2], [2], [4], [2, 2], [2, 2], [4], [2], []),
    4: ([2], [2], [4], [2, 2, 2], [2, 2, 2], [4, 4], [2, 2, 2], [2]),
    5: ([2], [2], [4], [2, 2], [2, 2], [4], [2, 2], [2, 2]),
    6: ([2], [2], [4], [2, 2], [2], [2], [2], [2, 2]),
    7: ([2], [2], [4], [2, 2], [2], [], [2], [2, 2]),
    8: ([2], [2], [4], [2, 2], [2], [], [2], [2, 2, 2]),
}


def mod2(p: int, k: int) -> Group | None:
    """The group M(p, k) of maps from the (p+k-2)-fold suspension of RP^2 to S^p."""
    if k < 0 or (p == 1 and k >= 1):
        return []
    if p == 2:
        return [2] if k == 0 else mod2(3, k - 1)
    row = MOD2.get(p)
    return row[k] if row is not None and k < len(row) else None


def _sum(*parts: Group | None) -> Group | None:
    out: Group = []
    for g in parts:
        if g is None:
            return None
        out += g
    return sorted(out, key=lambda n: (n != 0, -n))


def cell(p: int, q: int, a: int, b: int, pi: Classical) -> Group | None:
    """pi_{a,b}(S^{p,q}) for a - b >= 1, or None where the note proves no formula."""
    n, k = a - b, a - p
    if n < 1 or q < 0 or q > p or b < 0:
        return None
    if q == 0:  # §4: maps out of the orbit space
        if b == 3:
            return mod2(p, k)
        if b == 4:
            return _sum(pi(p, a), mod2(p, k - 1))
        return None
    if (p, q, b) == (2, 1, 2) and n >= 2:  # §7: the Hopf map S^{3,2} -> S^{2,1}
        return cell(3, 2, a, b, pi)
    if not 1 <= b <= q or (n == 1 and p - q == 1):
        return None
    fixed: Group | None = pi(p - q, n) if p > q else []  # §2
    if b == 1:  # §3
        return _sum(fixed, pi(p, a))
    if b == 2 and q % 2 == 0:
        return _sum(fixed, pi(p, a - 1), pi(p, a))
    if b == 3 and q % 4 == 0:
        return _sum(fixed, pi(p, a - 2), mod2(p, k))
    if b == 4 and q % 4 == 0:
        return _sum(fixed, pi(p, a - 3), pi(p, a), mod2(p, k - 1))
    if q % 4 == 3 and b == 2 and (k <= p - 2 or (p, q) == (3, 3)):  # §6
        return _sum(fixed, mod2(p, k))
    if q % 4 == 3 and b == 3 and k <= p - 2:
        return _sum(fixed, pi(p, a), mod2(p, k - 1))
    return None


def parse(plain: str) -> Group | None:
    """A sum of cyclic groups in plain text; None for anything else."""
    out: Group = []
    for term in [] if plain == "0" else plain.split(" + "):
        m = re.fullmatch(r"\(?Z(?:/(\d+))?\)?(?:\^(\d+))?", term)
        if m is None:
            return None
        out += [int(m[1] or 0)] * int(m[2] or 1)
    return out


def write(group: Group) -> tuple[str, str]:
    """The group as TeX and as plain text."""
    if not group:
        return "0", "0"
    tex, plain = [], []
    for order, times in sorted(
        Counter(group).items(), key=lambda x: (x[0] != 0, -x[0])
    ):
        t = r"\mathbb{Z}" + (f"/{order}" if order else "")
        s = "Z" + (f"/{order}" if order else "")
        if times == 1 or order == 0:
            tex += [t] * times
            plain += [s] * times
        else:
            tex.append(f"({t})^{{{times}}}")
            plain.append(f"({s})^{times}")
    return r"\oplus".join(tex), " + ".join(plain)


def window(
    p_max: int = 8, q_max: int = 4, m_max: int = 4, t_max: int = 4
) -> Iterator[tuple[int, int, int, int]]:
    """The cells (p, q, a, b) of the display window of `c2_unstable`."""
    for q in range(q_max + 1):
        for p in range(max(q, 1), p_max + 1):
            for b in range(q + t_max + 1):
                for m in range(-1, m_max + 1):
                    yield p, q, p - q + m + b, b


def _main() -> None:
    root = Path(__file__).resolve().parents[2]
    sys.path[:0] = [str(root / "tests"), str(root / "scripts")]
    from conftest import real_table

    known: dict[tuple[str, tuple[int, ...]], str] = {}
    own = {
        "c2_unstable_split_groups",
        "c2_unstable_projective_groups",
        "c2_unstable_above_groups",
        "c2_unstable_three_sphere_groups",
        "c2_unstable_beyond_range_groups",
        "c2_unstable_seven_eight_groups",
    }
    for (atlas, key, _), slot in real_table().items():
        base = {"c2_unstable": "C2", "classical_unstable": "integral"}.get(
            atlas
        )
        if base in slot["pick"]:
            c = slot["cands"][slot["pick"][base]]
            if c.localization is None and c.origin_id not in own:
                nums = tuple(v for x in key if x != "|" for v in [x[1]])
                known[atlas, nums] = c.plain

    def pi(n: int, i: int) -> Group | None:
        if i < n:
            return []
        s = known.get(("classical_unstable", (n, i)))
        return None if s is None else parse(s)

    for p, q, a, b in window():
        g = cell(p, q, a, b, pi)
        if g is None or ("c2_unstable", (p, q, a, b)) in known:
            continue
        if p == 1:  # the rule `c2_circle_target_vanishing`
            continue
        tex, plain = write(g)
        print(
            f"{'projective' if q == 0 else 'split'}: {{target: {{p: {p}, q: {q}}}, source: {{a: {a}, b: {b}}}, "
            f"value: {{latex: '{tex}', plain: '{plain}'}}}}"
        )


if __name__ == "__main__":
    _main()
