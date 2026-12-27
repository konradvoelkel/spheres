"""Integral unstable groups of spheres, put together from their primary parts.

For the stems 43 to 50: the 2-primary groups of the atlas, Toda's 3-primary
table of 2003 and his parts for p >= 5 (`toda_odd_parts.py`). For n odd the
group is the sum of the parts. For n even and p odd it is Serre's isomorphism

    pi_{i-1}(S^{n-1})_(p) + pi_i(S^{2n-1})_(p) = pi_i(S^n)_(p),

which also gives the summand Z of pi_{2n-1}(S^n).

    uv run python scripts/tables/integral_unstable.py [--write]

gives the table `integral_unstable_stems_43_50` every cell that has a 2-primary
group and no integral one from elsewhere, and puts their number into its
statement; without --write it only says what would change. Run it again when the
atlas has new 2-primary groups. `tests/test_integral_assembly.py` does the sum in its own way and fails if a
cell is missing.
"""

import argparse
import re
import sys
from collections import Counter, defaultdict
from functools import cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from atlas.loader import load_plain  # noqa: E402
from atlas.model import Atlas  # noqa: E402

ID = "integral_unstable_stems_43_50"
STEMS = range(43, 51)
# p-torsion starts in stem 2p - 3, so 23 is the last prime up to stem 50
ODD = (3, 5, 7, 11, 13, 17, 19, 23)
LAST = 35  # Toda's tables in the atlas end at this sphere

# the orders of the cyclic summands, prime powers; 0 for a summand Z
type Group = Counter[int]
type Values = dict[tuple[int, int, int | None], set[str]]


def parse(plain: str) -> Group:
    """'Z + (Z/12)^2' as prime powers."""
    out: Group = Counter()
    for summand in plain.replace(" ", "").split("+"):
        m = re.fullmatch(r"\(?(Z_2|Z|0)(?:/(\d+))?\)?(?:\^(\d+))?", summand)
        if not m:
            raise ValueError(f"not a group: {plain}")
        if m[1] == "0":
            continue
        order, times = int(m[2] or 0), int(m[3] or 1)
        if not order:
            out[0] += times
        for p in (2, *ODD, 29, 31, 37, 41, 43, 47):
            power = 1
            while order and order % p == 0:
                order, power = order // p, power * p
            if power > 1:
                out[power] += times
        if order > 1:
            raise ValueError(f"a prime above 47: {plain}")
    return out


def invariant_factors(g: Group) -> list[int]:
    """0 for each Z, then the orders, each a multiple of the next."""
    free = [0] * g[0]
    by_prime: dict[int, list[int]] = defaultdict(list)
    for q in sorted((q for q in g.elements() if q), reverse=True):
        by_prime[next(p for p in (2, *ODD) if q % p == 0)].append(q)
    out: list[int] = []
    for powers in by_prime.values():
        out += [1] * (len(powers) - len(out))
        for i, q in enumerate(powers):
            out[i] *= q
    return free + out


def spell(g: Group) -> dict[str, str]:
    plain, latex = [], []
    for q, times in Counter(invariant_factors(g)).items():
        a, b = (f"Z/{q}", rf"\mathbb{{Z}}/{q}") if q else ("Z", r"\mathbb{Z}")
        plain.append(a if times == 1 else f"({a})^{times}")
        latex.append(b if times == 1 else f"({b})^{{{times}}}")
    return {
        "latex": r"\oplus".join(latex) or "0",
        "plain": " + ".join(plain) or "0",
    }


class Parts:
    """The primary parts that the atlas holds."""

    def __init__(self, atlas: Atlas) -> None:
        # (n, stem, None or the prime) -> the groups
        self.values: Values = defaultdict(set)
        for slot in atlas.resolve(atlas.candidates()).values():
            for c in slot["cands"]:
                loc = c.localization
                if (
                    c.atlas != "classical_unstable"
                    or "?" in c.plain
                    or (loc and loc["kind"] != "completion")
                ):
                    continue
                n = c.target["n"]
                key = n, c.source["i"] - n, loc["at"] if loc else None
                self.values[key].add(c.plain)
        self.odd = cache(self._odd)

    def group(self, n: int, k: int, p: int | None) -> Group:
        spellings = [parse(v) for v in self.values[n, k, p]]
        if any(g != spellings[0] for g in spellings):
            raise ValueError(f"two groups at n={n}, k={k}, p={p}")
        return spellings[0]

    def _odd(self, n: int, k: int, p: int) -> Group:
        """The p-part of pi_{n+k}(S^n) for n and p odd."""
        if k <= 0 or n == 1:
            return Counter()
        # n odd: stable at p for k < (p - 1)(n + 1) - 2 (Serre); so S^35 is
        # enough up to stem 69, and S^(k+2) always
        n = min(n, k + 1 + k % 2, LAST)
        if k < 20:
            whole = self.group(n, k, None)
        elif k > 55:
            raise ValueError(f"no 3-primary table for stem {k}")
        elif (n, k, p) in self.values:
            whole = self.group(n, k, p)
        else:  # the tables list the nonzero parts only
            return Counter()
        return Counter({q: e for q, e in whole.items() if q and q % p == 0})

    def whole(self, n: int, k: int) -> Group:
        """The integral group of pi_{n+k}(S^n)."""
        out = Counter(self.group(n, k, 2))
        for p in ODD:
            if n % 2:
                out += self.odd(n, k, p)
            else:
                out += self.odd(n - 1, k, p) + self.odd(2 * n - 1, k - n + 1, p)
        return out

    def cells(self) -> list[tuple[int, int]]:
        """(stem, n) with a 2-primary group and no integral one."""
        return sorted(
            (k, n)
            for (n, k, p), found in self.values.items()
            if p == 2 and k in STEMS and found
            if not self.values.get((n, k, None))
        )


def lines(parts: Parts) -> list[str]:
    """The cells as data/atlas.yaml writes them."""
    out = []
    for k, n in parts.cells():
        value = spell(parts.whole(n, k))
        out.append(
            f"      - {{target: {{n: {n}}}, source: {{i: {n + k}}}, value: "
            f"{{latex: '{value['latex']}', plain: '{value['plain']}'}}}}\n"
        )
    return out


def replaced(text: str, cells: list[str]) -> tuple[str, list[str]]:
    """The file with these cells in the table, and the cells before."""
    start = text.index(f"  - id: {ID}\n")
    end = text.index("\n  - id: ", start) + 1
    head, old = text[start:end].split("    cells:\n")
    head, found = re.subn(r"for \d+ pairs", f"for {len(cells)} pairs", head)
    if found != 1:
        raise ValueError("the statement does not say the number of pairs")
    new = head + "    cells:\n" + "".join(cells)
    return text[:start] + new + text[end:], old.splitlines(keepends=True)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    path = ROOT / "data" / "atlas.yaml"
    plain = load_plain(path)
    # without the table itself: its groups on S^2 and S^3 give one another
    plain["tables"] = [t for t in plain["tables"] if t["id"] != ID]
    cells = lines(Parts(Atlas(plain)))
    text, old = replaced(path.read_text(encoding="utf-8"), cells)
    for sign, some, others in (("-", old, cells), ("+", cells, old)):
        for line in some:
            if line not in others:
                print(sign, line.strip())
    print(f"{len(old)} cells before, {len(cells)} now")
    if args.write:
        path.write_text(text, encoding="utf-8")


if __name__ == "__main__":
    main()
