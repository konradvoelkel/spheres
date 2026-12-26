"""The generators of the C-motivic stable stems 0 to 20 (`c_motivic_elements_to_20`) against Ext over C with its Adams differentials, the
values of the atlas and the classical generators (SPEC §13.39)."""

from __future__ import annotations

import json
from collections import defaultdict
from math import prod
from pathlib import Path
from typing import Any

import pytest
from atlas.checks_elements import combination
from atlas.loader import load_plain

ROOT = Path(__file__).resolve().parent.parent
LAST = 20
# Isaksen, Stable stems, Tables 8 and 20: source and target as (stem, filtration, weight); with their multiples by h_0 and h_1
DIFFERENTIALS = {
    (15, 1, 8): (14, 3, 8),  # h4 -> h0 h3^2
    (15, 2, 8): (14, 5, 8),  # h0 h4 -> h0 d0
    (15, 3, 8): (14, 6, 8),  # h0^2 h4 -> h0^2 d0
    (18, 4, 10): (17, 6, 10),  # f0 -> h0^2 e0
} | {
    (17 + k, 4 + k, 10 + k): (16 + k, 6 + k, 10 + k)  # h1^k (e0 -> h1^2 d0)
    for k in range(5)
}
Rows = list[dict[str, Any]]
Cells = dict[tuple[int, int], Rows]


@pytest.fixture(scope="module")
def data() -> dict[str, Any]:
    d: dict[str, Any] = load_plain(ROOT / "data" / "atlas.yaml")
    return d


@pytest.fixture(scope="module")
def rows(data: dict[str, Any]) -> Rows:
    out: Rows = next(
        t["elements"]
        for t in data["element_tables"]
        if t["id"] == "c_motivic_elements_to_20"
    )
    return out


@pytest.fixture(scope="module")
def classical(data: dict[str, Any]) -> dict[str, dict[str, Any]]:
    return {
        n: e
        for t in data["element_tables"]
        if t["id"] == "stable_elements_to_20"
        for e in t["elements"]
        for n in (e["name"], *e.get("aliases", []))
    }


@pytest.fixture(scope="module")
def bases(rows: Rows, classical: dict[str, dict[str, Any]]) -> Cells:
    """The basis of each cell with weight >= -6: its own rows, and the multiples by tau of those above."""
    out = defaultdict(list)
    for e in rows:
        if e.get("basis"):
            s, w = e["source"]["s"], e["source"]["w"]
            out[s, w].append(e)
            if classical.get(e["realizes_to"], {}).get("basis"):
                for v in range(-6, w):
                    out[s, v].append(e)
    return out


def survivors() -> list[tuple[int, int, int, int | None]]:
    """The classes left: stem, filtration, weight, and the power of tau that kills the class."""
    d = json.loads((ROOT / "data" / "ext" / "motivic-c-2.json").read_text())
    at = {tuple(r[:3]): r[3] for r in d["rows"] if r[0] <= LAST + 1}
    assert len(at) == sum(r[0] <= LAST + 1 for r in d["rows"])
    for x, y in DIFFERENTIALS.items():
        assert at[x] == at[y], x
    gone = {*DIFFERENTIALS, *DIFFERENTIALS.values()}
    return [(*x, k) for x, k in at.items() if x not in gone and x[0] <= LAST]


def test_orders_are_the_classes_left(bases: Cells) -> None:
    left: dict[tuple[int, int], int] = defaultdict(int)
    for s, _, w, kill in survivors():
        for v in (
            range(-6, w + 1) if kill is None else range(w - kill + 1, w + 1)
        ):
            left[s, v] += s > 0
    for s in range(1, LAST + 1):
        for w in range(-6, LAST + 3):
            assert prod(e["order"] for e in bases[s, w]) == 2 ** left[s, w], (
                s,
                w,
            )


def test_every_class_left_is_named_or_a_multiple(rows: Rows) -> None:
    """A basis element of order 2^n stands on a class; the filtration and the tau-torsion of that class are the element's."""
    classes = {x[:3]: x[3] for x in survivors()}
    for e in rows:
        s, w = e["source"]["s"], e["source"]["w"]
        if not e.get("basis") or s == 0:
            continue
        assert (s, e["filtration"], w) in classes, e["name"]
        kill = classes[s, e["filtration"], w]
        # otherwise tau would have a hidden extension here
        assert (e["realizes_to"] == "0") == (kill == 1), e["name"]


def test_inverting_tau_gives_the_classical_generators(
    bases: Cells, classical: dict[str, dict[str, Any]]
) -> None:
    for s in range(LAST + 1):
        want = {
            e["name"]
            for e in classical.values()
            if e["source"]["k"] == s
            and e.get("basis")
            and (e["order"] == "infinite" or e["order"] % 2 == 0)
        }
        for w in range(-6, (s // 2 + 1 if s else 0) + 1):
            mine = [classical[e["realizes_to"]] for e in bases[s, w]]
            assert len(mine) == len(want), (s, w)
            assert {c["name"] for c in mine} == want, (s, w)
            for e, c in zip(bases[s, w], mine, strict=True):
                assert e["order"] == c["order"], e["name"]
                assert e.get("filtration") == c.get("filtration"), e["name"]


def test_realization_is_a_homomorphism(
    rows: Rows, classical: dict[str, dict[str, Any]]
) -> None:
    for e in rows:
        for c, name in combination(e["realizes_to"], classical):
            x = classical[name]
            assert x["source"]["k"] == e["source"]["s"], e["name"]
            if e["order"] != "infinite":
                assert e["order"] * c % x["order"] == 0, e["name"]


def test_generators_named_in_the_cells(
    data: dict[str, Any], bases: Cells
) -> None:
    """The table of the Milnor-Witt stems 3 and 4 names generators; ours are the same, but for nu^3 in place of eta^2 sigma."""
    table = next(
        t
        for t in data["tables"]
        if t["id"] == "dugger_isaksen_c_motivic_mw_stems_3_4"
    )
    seen = 0
    for c in table["cells"]:
        s, w = c["source"]["s"], c["source"]["w"]
        mine = set()
        for e in bases[s, w]:
            k = e["source"]["w"] - w
            tau = "" if k == 0 else "\\tau" if k == 1 else f"\\tau^{k}"
            name = e["name"].replace("\\nu^3", "\\eta^2\\sigma")
            name = name.replace("\\varepsilon", "\\epsilon")
            mine.add(tau if tau and name == "\\iota" else tau + name)
        theirs = {g["latex"] for g in c["value"].get("generators", [])}
        assert mine == theirs, (s, w)
        seen += len(mine)
    assert seen > 15


def test_the_validator_sees_a_wrong_order_below_a_generator(
    data: dict[str, Any],
) -> None:
    """E098 reads the multiples by tau: a generator dropped from the basis is missed in the lower weights."""
    from atlas.checks_elements import _bases_against_values
    from atlas.model import Atlas

    d = {**data}
    d["element_tables"] = [
        t
        if t["id"] != "c_motivic_elements_to_20"
        else {
            **t,
            "elements": [e for e in t["elements"] if e["name"] != "\\kappa"],
        }
        for t in data["element_tables"]
        if t["atlas"] in ("classical_stable", "motivic_stable")
    ]
    found = [f for f in _bases_against_values(Atlas(d), d) if f.code == "E098"]
    assert found
    assert all("14" in f.message for f in found)


def test_a_wrong_realization_is_found(data: dict[str, Any]) -> None:
    from atlas.checks_elements import _index, _realizations
    from atlas.model import Atlas

    def codes(name: str) -> list[str]:
        tables = [
            {**t, "elements": [{**t["elements"][0], "realizes_to": name}]}
            if t["id"] == "c_motivic_elements_to_20"
            else t
            for t in data["element_tables"]
        ]
        d = {**data, "element_tables": tables}
        A = Atlas(d)
        findings = _index(A, d)
        try:
            while True:
                next(findings)
        except StopIteration as stop:
            return [f.code for f in _realizations(A, d, stop.value)]

    first = "\\iota"
    assert codes(first) == codes("0") == []
    assert codes("\\eta") == ["E101"]
    assert codes("\\nowhere") == ["E100"]
