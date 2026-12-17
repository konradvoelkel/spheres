"""Counts how much of a fixed goal window each atlas fills (research/progress-charts.md).

A goal is a finite window of cells per atlas. The windows are larger than the ones the site shows, so the atlas is
expanded here with a larger `display` (families, rules and maps then speak about the new cells too); `data/atlas.yaml`
is only read. Every cell gets one letter, the best thing known about it:

    L  the whole group, proved in Lean
    W  the whole group, proved in the literature, read at its source (`citation_checked`)
    U  the whole group, proved in the literature, not yet read at its source (`unverified`)
    b  partly: the whole group, but only over some base fields or under a hypothesis on the field
    e  partly: a value with an unknown piece (an extension, a summand, another group that is not known)
    p  partly: only at some primes, or with a prime inverted
    a  announced or conjectured, not proved
    t  only a trace: the group contains something, or is not 0
    .  open: nothing (a rational value alone counts as nothing, as on the site)

    uv run python research/progress-charts/count.py            # writes build/progress-counts.json
    uv run python research/progress-charts/count.py --repo DIR --out FILE   # for another checkout (history.py)
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import Counter
from collections.abc import Callable
from pathlib import Path
from typing import Any

ORDER = "LWUbepat."
GENERAL = {
    "motivic_unstable": "perfect_field",
    "motivic_stable": "perfect_field",
    "eta_periodic": "perfect_field",
    "classical_unstable": "integral",
    "classical_stable": "integral",
    "c2_unstable": "C2",
    "c2_stable": "C2",
    "etale": "l_adic",
    "classical_su": "integral",
    "classical_so": "integral",
    "classical_sp": "integral",
}
# a hypothesis that the atlas itself makes
GIVEN = {"eta_periodic": {"char_ne_2"}}
# symbols that are made from a classical stable stem: they are known when the stem is
FROM_STEM = {"W_half_pi_s", "pi_s_odd", "pi_s_away_char"}

Coords = dict[str, int]
Where = Callable[[Coords], bool]


def triangle(c: Coords) -> bool:
    return 0 <= c["w"] <= c["s"]


def unstable_spheres(p: int, q: int, m: int) -> Where:
    return lambda c: (
        2 <= c["p"] <= p
        and 0 <= c["q"] <= min(q, c["p"] - 1)
        and 0 <= c["m"] <= m
        and 0 <= c["b"] <= c["q"] + 4
    )


# the first n for which pi_i of the n-th group (or pi_{n+k}(S^n)) is stable: one cell stands for all stable ones
FIRST_STABLE: dict[str, Callable[[Coords], int]] = {
    "classical_unstable": lambda c: c["k"] + 2,
    "etale": lambda c: c["k"] + 2,
    "classical_su": lambda c: max(2, c["i"] // 2 + 1),
    "classical_so": lambda c: max(3, c["i"] + 2),
    "classical_sp": lambda c: max(1, (c["i"] - 2) // 4 + 1),
}


def rows(aid: str, low: int, axis: str, first: int, last: int) -> Where:
    """Every unstable row, and one row for the stable groups."""
    return lambda c: (
        first <= c[axis] <= last and low <= c["n"] <= FIRST_STABLE[aid](c)
    )


def line(axis: str, last: int) -> Where:
    return lambda c: 0 <= c[axis] <= last


def box(p: int, q: int, m: int) -> dict[str, int]:
    return {"p_max": p, "q_max": q, "m_max": m, "t_max": 4}


# atlas -> goal -> window; `display`: what the atlas is expanded to
GOALS: dict[str, dict[str, Where]] = {
    "classical_stable": {"far": line("k", 300), "near": line("k", 126)},
    "classical_unstable": {
        "far": rows("classical_unstable", 2, "k", 0, 100),
        "near": rows("classical_unstable", 2, "k", 0, 32),
    },
    "etale": {
        "far": rows("etale", 2, "k", 0, 100),
        "near": rows("etale", 2, "k", 0, 32),
    },
    "motivic_stable": {
        "far": lambda c: triangle(c) and c["s"] <= 100,
        "near": lambda c: triangle(c) and c["s"] <= 30,
    },
    "c2_stable": {
        "far": lambda c: triangle(c) and c["s"] <= 100,
        "near": lambda c: triangle(c) and c["s"] <= 30,
    },
    "motivic_unstable": {
        "far": unstable_spheres(10, 5, 19),
        "near": unstable_spheres(8, 4, 4),
    },
    "c2_unstable": {
        "far": unstable_spheres(10, 5, 19),
        "near": unstable_spheres(8, 4, 4),
    },
    "eta_periodic": {"far": line("m", 300), "near": line("m", 126)},
    "classical_su": {
        "far": rows("classical_su", 2, "i", 3, 50),
        "near": rows("classical_su", 2, "i", 3, 23),
    },
    "classical_so": {
        "far": rows("classical_so", 3, "i", 1, 50),
        "near": rows("classical_so", 3, "i", 1, 23),
    },
    "classical_sp": {
        "far": rows("classical_sp", 1, "i", 3, 50),
        "near": rows("classical_sp", 1, "i", 3, 23),
    },
}
DISPLAY: dict[str, dict[str, int]] = {
    "classical_stable": {"k_max": 300},
    "classical_unstable": {"n_max": 102, "k_max": 100},
    "etale": {"n_max": 102, "k_max": 100},
    "eta_periodic": {"m_max": 300},
    "motivic_stable": {"m_max": 100, "w_max": 100},
    "c2_stable": {"m_max": 100, "w_max": 100},
    "motivic_unstable": box(14, 7, 19),
    "c2_unstable": box(10, 5, 19),
    "classical_su": {"n_max": 27, "i_max": 50},
    "classical_so": {"n_max": 52, "i_max": 50},
    "classical_sp": {"n_max": 13, "i_max": 50},
}


def best(letters: list[str]) -> str:
    return min(letters, key=ORDER.index, default=".")


class Counting:
    """The expanded atlas and the letter of each cell."""

    def __init__(self, repo: Path) -> None:
        sys.path.insert(0, str(repo / "scripts"))
        from atlas import domain, lean_report
        from atlas import terms as T
        from atlas.kinds import KINDS, cell_key
        from atlas.loader import load_rt, to_plain
        from atlas.model import Atlas

        self.T, self.cell_key = T, cell_key
        plain = to_plain(load_rt(repo / "data" / "atlas.yaml"))
        lean = lean_report.report(domain.build(plain), plain, repo / "lean")
        self.lean_cells: set[tuple[str, Any]] = set()
        per_item: dict[str, list[bool]] = {}
        for s in lean["statements"]:
            done = s["proof"] == "edited"
            per_item.setdefault(s["item"], []).append(done)
            if s.get("cell") and done:
                c = s["cell"]
                key = cell_key(c.get("target") or {}, c.get("source") or {})
                self.lean_cells.add((s["item"], key))
        self.lean_items = {i for i, ok in per_item.items() if all(ok)}
        self.lean_total = lean["summary"]["proof"].get("edited", 0)
        self.lean_stated = Counter(s["atlas"] for s in lean["statements"])
        self.lean_proved = Counter(
            s["atlas"] for s in lean["statements"] if s["proof"] == "edited"
        )
        for a in plain["atlases"]:
            a["display"].update(DISPLAY.get(a["id"], {}))
        self.A = Atlas(plain)
        self.KINDS = KINDS
        self.table = self.A.resolve(self.A.candidates())
        self.memo: dict[tuple[str, Any], str] = {}

    def cands(self, aid: str, key: Any) -> list[Any]:
        return [
            c
            for level in ("sheaf", "sections")
            for c in self.table.get((aid, key, level), {"cands": []})["cands"]
        ]

    def letter(self, aid: str, key: Any) -> str:
        """The best of the cell's values."""
        if (aid, key) not in self.memo:
            self.memo[aid, key] = "."  # a value that names its own cell
            self.memo[aid, key] = best(
                [self.value(aid, c) for c in self.cands(aid, key)]
            )
        return self.memo[aid, key]

    def cell_ref(self, x: Any) -> tuple[str, Any] | None:
        """The cell a symbol names (`pi^s_3`), also for a checkout whose model does not say so yet."""
        if hasattr(self.A, "cell_ref"):
            return self.A.cell_ref(x)
        cell = (self.A.symbols.get(x.id) or {}).get("cell")
        if not cell or not all(isinstance(i, int) for i in x.idx):
            return None
        t, s = (
            {
                k: int(x.idx[int(str(v)[1:])] if str(v).startswith("#") else v)
                for k, v in (cell.get(part) or {}).items()
            }
            for part in ("target", "source")
        )
        return cell["atlas"], self.cell_key(t, s)

    def named(self, term: Any) -> list[str]:
        """The letters of the cells that a value names (`pi^s_3 + Z/2`)."""
        T, out, stack = self.T, [], [term]
        while stack:
            x = stack.pop()
            if isinstance(x, T.Sym):
                ref = self.cell_ref(x)
                if ref is None and x.id in FROM_STEM:
                    ref = (
                        "classical_stable",
                        self.cell_key({}, {"k": x.idx[0]}),
                    )
                if ref is not None:
                    out.append(self.letter(*ref))
            elif isinstance(x, T.Sum):
                stack += list(x.parts)
            elif isinstance(x, T.Ext):
                stack += [x.sub, x.quot]
            elif isinstance(x, T.Quot | T.Pow | T.Compl):
                stack.append(x.base)
        return out

    def has_extension(self, term: Any) -> bool:
        T, stack = self.T, [term]
        while stack:
            x = stack.pop()
            if isinstance(x, T.Ext):
                return True
            if isinstance(x, T.Sum):
                stack += list(x.parts)
            elif isinstance(x, T.Quot | T.Pow | T.Compl):
                stack.append(x.base)
        return False

    def value(self, aid: str, c: Any) -> str:
        loc = c.localization
        if loc and loc.get("kind") == "rationalization":
            return "."
        if c.plain.strip() == "?":
            return "t" if c.bounds else "."
        if c.status != "proved":
            return "a" if c.status != "open_unknown" else "."
        term = c.term if c.term is not None else self.A.plain_term(c.plain)
        names = self.named(term) if term is not None else []
        if (
            names
            and isinstance(term, self.T.Sym)
            and term.id not in FROM_STEM
            and names[0] not in "LWU"
        ):
            return names[0]  # only another name of a cell that is not known
        if loc:
            return "p"
        if (
            "?" in c.plain
            or (term is not None and self.has_extension(term))
            or any(n not in "LWU" for n in names)
        ):
            return "e"
        general = GENERAL[aid]
        free = set(c.hypotheses) <= GIVEN.get(aid, set()) or self.A.satisfies(
            general, c.hypotheses
        )
        if general not in c.bases or not free:
            return "b"
        if not names and self.in_lean(c):
            return "L"
        if c.verification != "citation_checked" or "U" in names:
            return "U"
        return "W"

    def in_lean(self, c: Any) -> bool:
        """As on the site (web/site/grid-data.mjs, leanOf): the cell's own statement, or the item's."""
        if (c.origin_id, c.key) in self.lean_cells:
            return True
        carried = c.via or c.origin in ("transport", "rule_iso", "rule_sum")
        return not carried and c.origin_id in self.lean_items

    def primes(self, aid: str, key: Any) -> set[int]:
        return {
            int(c.localization["at"])
            for c in self.cands(aid, key)
            if c.localization
            and c.localization.get("kind") == "completion"
            and "?" not in c.plain
            and c.status == "proved"
        }

    def atlas(self, aid: str) -> list[tuple[Coords, Any, str]]:
        """Every cell of the far goal: coordinates, key, letter."""
        kind = self.A.kind(aid)
        own = [
            (self.KINDS[kind].coords(t, s), self.cell_key(t, s))
            for t, s in self.A.window(aid)
        ]
        first = FIRST_STABLE.get(aid)
        axis = "k" if aid in ("classical_unstable", "etale") else "i"
        stable: dict[int, list[str]] = {}
        if first:
            for c, key in own:
                if c["n"] >= first(c):
                    stable.setdefault(c[axis], []).append(self.letter(aid, key))
        out = []
        for c, key in own:
            if not GOALS[aid]["far"](c):
                continue
            x = self.letter(aid, key)
            if first and c["n"] == first(c):
                x = best(stable[c[axis]])
            out.append((c, key, x))
        return out


SHOW = {  # the coordinates a cell is drawn at
    "classical_stable": ("k",),
    "eta_periodic": ("m",),
    "classical_unstable": ("k", "n"),
    "etale": ("k", "n"),
    "motivic_stable": ("s", "w"),
    "c2_stable": ("s", "w"),
    "motivic_unstable": ("p", "q", "m", "b"),
    "c2_unstable": ("p", "q", "m", "b"),
    "classical_su": ("i", "n"),
    "classical_so": ("i", "n"),
    "classical_sp": ("i", "n"),
}


def needed_primes(k: int) -> set[int]:
    """The primes that can divide the order of the torsion in stem k: p <= (k + 3) / 2 (Serre)."""
    top = (k + 3) // 2
    return {p for p in range(2, top + 1) if all(p % d for d in range(2, p))}


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    here = Path(__file__).resolve()
    ap.add_argument("--repo", type=Path, default=here.parents[2])
    ap.add_argument(
        "--out",
        type=Path,
        default=here.parents[2] / "build" / "progress-counts.json",
    )
    ap.add_argument("--no-cells", action="store_true")
    args = ap.parse_args()
    K = Counting(args.repo.resolve())
    out: dict[str, Any] = {"lean_statements": K.lean_total, "atlases": {}}
    for aid, goals in GOALS.items():
        if aid not in K.A.atlases:
            continue
        cells = K.atlas(aid)
        rec: dict[str, Any] = {
            goal: dict(
                sorted(
                    Counter(x for c, _, x in cells if inside(c)).items(),
                    key=lambda kv: ORDER.index(kv[0]),
                )
            )
            for goal, inside in goals.items()
        }
        rec["every_prime_separately"] = sum(
            x == "p" and needed_primes(c["k"]) <= K.primes(aid, key)
            for c, key, x in cells
            if aid in ("classical_stable", "classical_unstable")
        )
        rec["lean"] = [K.lean_stated[aid], K.lean_proved[aid]]
        if not args.no_cells:
            rec["axes"] = SHOW[aid]
            rec["cells"] = [
                [*(c[a] for a in SHOW[aid]), x, int(goals["near"](c))]
                for c, _, x in cells
            ]
        out["atlases"][aid] = rec
        print(aid, {g: rec[g] for g in goals}, rec["every_prime_separately"])
    args.out.write_text(json.dumps(out, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
