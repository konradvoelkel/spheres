"""The printed tables of Guillou and Isaksen (`data/ext/c2-guillou-isaksen.json`) and the names in `data/ext/c2-2.json`, read as monomials."""

from __future__ import annotations

import json
import re
from collections import Counter, defaultdict
from typing import Any

import ext_c2 as C2
import ext_motivic_r as R

DOC = json.loads(C2.FILE.read_text(encoding="utf-8"))
FILE = R.ROOT / "data" / "ext" / "c2-guillou-isaksen.json"
PRINTED: dict[str, dict[str, Any]] = {
    t["table"]: t
    for t in json.loads(FILE.read_text(encoding="utf-8"))["tables"]
}
ROWS: dict[tuple[int, int, int], list[list[Any]]] = defaultdict(list)
for row in DOC["rows"]:
    ROWS[row[1], row[2], row[0]].append(row)

# stem, filtration, weight of the letters
LETTERS = {
    "h_0": (0, 1, 0),
    "h_1": (1, 1, 1),
    "h_2": (3, 1, 2),
    "h_3": (7, 1, 4),
    "h_4": (15, 1, 8),
    "h_5": (31, 1, 16),
    "P": (8, 4, 4),
    "c_0": (8, 3, 5),
    "c_1": (19, 3, 11),
    "d_0": (14, 4, 8),
    "e_0": (17, 4, 10),
    "f_0": (18, 4, 10),
    "g": (20, 4, 12),
    "i": (23, 7, 12),
    "j": (26, 7, 14),
    "k": (29, 7, 16),
    "r": (30, 6, 16),
    r"\rho": (-1, 0, -1),
    r"\tau": (0, 0, -1),
}


class Term:
    """A printed monomial: 'g' (gamma), 'Q' or '' (no negative cone), the powers of rho and tau below it, and the letters."""

    def __init__(self, tex: str) -> None:
        kind = re.search(r"\\gamma|Q", tex)
        self.kind = "" if kind is None else "Q" if kind[0] == "Q" else "g"
        below = re.search(r"\\frac\{[^}]*\}\{((?:[^{}]|\{\d+\})*)\}", tex)
        den = below[1] if below else ""
        self.rho, self.tau = (
            int(m[1] or 1)
            if (m := re.search(x + r"(?:\^\{(\d+)\})?", den))
            else 0
            for x in (r"\\rho", r"\\tau")
        )
        rest = re.sub(
            r"\\frac\{[^}]*\}\{(?:[^{}]|\{\d+\})*\}|\\gamma|\\cdot|Q", "", tex
        )
        self.letters: Counter[str] = Counter()
        for word in rest.split():
            letter, _, power = word.partition("^")
            self.letters[letter] += int(power.strip("{}") or 1)

    def place(self) -> tuple[int, int, int]:
        """Stem, filtration, coweight."""
        s, f, w = (
            sum(LETTERS[x][i] * n for x, n in self.letters.items())
            for i in range(3)
        )
        c = s - w - (1 + self.tau if self.kind == "g" else 0)
        q = self.kind == "Q"
        return s + self.rho + q, f - q, c


def name_of(name: str) -> tuple[str, int, Counter[str]]:
    """A name of the file in the same form, tau^a x under gamma cleared."""
    kind, tau, rest = "Q", 0, name[2:-1]
    if m := re.match(r"g/t(?:\^(\d+))? ?(.*)", name):
        kind, tau, rest = "g", int(m[1] or 1), m[2]
    out: Counter[str] = Counter()
    for word in rest.split():
        letter, _, power = word.partition("^")
        out[re.sub(r"(\w)(\d)", r"\1_\2", letter)] += int(power or 1)
    if kind == "g" and (a := out.pop("t", 0)):
        tau -= a
    return kind, tau, out


# the same class over C under another name: Isaksen-Wang-Xu write Delta h_2^2 for r, and h_0^2 g = h_0 h_2 e_0
SAME = {
    "r": "D h_2^2",
    "h_0 g": "h_2 e_0",
    "h_0^2 g": "h_0 h_2 e_0",
}


def terms(tex: str) -> list[Term]:
    return [Term(x) for x in tex.split(" + ")]


def named(x: Term, names: list[str]) -> bool:
    for theirs, ours in SAME.items():
        if x.letters == Term(theirs).letters:
            x.letters = Term(ours).letters
    return any(
        name_of(part) == (x.kind, x.tau if x.kind == "g" else 0, x.letters)
        for n in names
        for part in n.split(" or ")
    )


def rows_with(x: Term, place: tuple[int, int, int]) -> list[list[Any]]:
    """The towers that have a printed class: rho kills its multiple by rho^j."""
    s, f, c = place
    return [
        r
        for r in ROWS[s - x.rho, f, c]
        if named(x, r[5]) and (r[4] is None or r[4] > x.rho)
    ]
