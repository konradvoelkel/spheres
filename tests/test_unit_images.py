"""`unit_images` of the generators of the stable stems (SPEC §6.4) against the image of the unit maps to ko and tmf
(Bruner and Rognes, Table 9.4, pp. 338-339, Theorem 11.89, p. 501, and Proposition 13.29, p. 594)."""

from __future__ import annotations

import re
from collections import defaultdict

from conftest import real_plain

# Table 9.4 to degree 92: the B-power torsion of pi_n(tmf) at 2 that has a lift to the sphere: n -> generators.
# Without a lift, "-" in the table: 27, 51, 75.
TWO: dict[int, set[str]] = {
    3: {r"\nu"},
    6: {r"\nu^2"},
    8: {r"\epsilon"},
    9: {r"\eta\epsilon"},
    14: {r"\kappa"},
    15: {r"\eta\kappa"},
    17: {r"\nu\kappa"},
    20: {r"\bar\kappa"},
    21: {r"\eta\bar\kappa"},
    22: {r"\eta^2\bar\kappa"},
    28: {r"\eta\nu_1"},
    32: {r"\epsilon_1"},
    33: {r"\eta\epsilon_1"},
    34: {r"\kappa\bar\kappa"},
    35: {r"\eta\kappa\bar\kappa"},
    39: {r"\eta_1\kappa"},
    40: {r"\bar\kappa^2"},
    41: {r"\eta\bar\kappa^2"},
    42: {r"\eta^2\bar\kappa^2"},
    45: {r"\eta_1\bar\kappa"},
    46: {r"\eta\eta_1\bar\kappa"},
    52: {r"\eta\nu_2"},
    53: {r"\eta^2\nu_2"},
    54: {r"\nu\nu_2"},
    57: {r"\nu^2\nu_2"},
    59: {r"\nu_2B"},
    60: {r"\bar\kappa^3"},
    65: {r"\eta_1\bar\kappa^2", r"\nu_2\kappa"},
    66: {r"\eta\nu_2\kappa"},
    68: {r"\nu\nu_2\kappa"},
    70: {r"\eta_1^2\bar\kappa"},
    80: {r"\bar\kappa^4"},
    85: {r"\eta_1\bar\kappa^3"},
    90: {r"\eta_1^2\bar\kappa^2"},
}
NO_GENERATORS = {85, 86}
# the torsion at 3 in degrees not congruent to 3 modulo 24, each a Z/3, and nu in degree 3
THREE = {
    3: r"\nu",
    10: r"\beta",
    13: r"\nu\beta",
    20: r"\beta^2",
    30: r"\beta^3",
    37: r"\nu_1\beta",
    40: r"\beta^4",
    82: r"\beta H",
    85: r"\nu\beta H",
    92: r"\beta^2H",
}


def bott(j: int) -> str:
    return ["", "B"][j] if j < 2 else f"B^{j}" if j < 10 else f"B^{{{j}}}"


def same(tex: str) -> str:
    """Without spaces, and with one spelling of an exponent."""
    return re.sub(r"\^\{(\w)\}", r"^\1", tex.replace(" ", ""))


def marks() -> dict[tuple[int, int, str], set[str]]:
    """(stem, prime or 0, spectrum) -> images."""
    out: defaultdict[tuple[int, int, str], set[str]] = defaultdict(set)
    for t in real_plain()["element_tables"]:
        if t["atlas"] != "classical_stable":
            continue
        for e in t["elements"]:
            for spectrum, image in e.get("unit_images", {}).items():
                assert e["basis"], e["name"]
                order = e["order"]
                p = 0 if order == "infinite" else 3 if order % 3 == 0 else 2
                out[e["source"]["k"], p, spectrum].add(image)
    return dict(out)


def test_ko() -> None:
    """Exactly mu_{8j+1} and eta mu_{8j+1}, with eta and eta^2, and tmf sees what ko sees."""
    got = {(k, p): v for (k, p, x), v in marks().items() if x == "ko"}
    want = {(0, 0): {"1"}}
    for j in range(12):
        want[8 * j + 1, 2] = {rf"\eta {bott(j)}".strip()}
        want[8 * j + 2, 2] = {rf"\eta^2{bott(j)}"}
    assert got == want
    seen = marks()
    assert all(v <= seen[k, p, "tmf"] for (k, p), v in got.items())


def test_tmf() -> None:
    seen = marks()
    ko = {(k, p): v for (k, p, x), v in seen.items() if x == "ko"}
    got = {
        (k, p): v - ko.get((k, p), set())
        for (k, p, x), v in seen.items()
        if x == "tmf"
    }
    got = {key: v for key, v in got.items() if v}
    want = {(k, 2): g for k, g in TWO.items()}
    want |= {(k, 3): {g} for k, g in THREE.items()}
    assert got == {
        key: v for key, v in want.items() if key[0] not in NO_GENERATORS
    }


def test_the_groups_of_tmf_have_these_generators() -> None:
    """Every image is a generator of the group of tmf in the atlas."""
    tables = {t["id"]: t for t in real_plain()["tables"]}
    names = {
        p: {
            c["source"]["k"]: {
                same(g["latex"]) for g in c["value"].get("generators", [])
            }
            for c in tables[f"tmf_{word}_primary"]["cells"]
        }
        for p, word in ((2, "two"), (3, "three"))
    }
    for (k, p, x), images in marks().items():
        if x == "tmf":
            for q in (2, 3) if p == 0 else (p,):
                got = {same(i) for i in images}
                assert got <= names[q][k], (k, q, got, names[q][k])
