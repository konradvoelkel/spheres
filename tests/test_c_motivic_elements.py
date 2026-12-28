"""The generators of the C-motivic stable stems 0 to 40 (`c_motivic_elements_to_20`, `c_motivic_elements_21_to_30`,
`c_motivic_elements_31_to_40`) against the last page of the
Adams spectral sequence over C, the values of the atlas and the classical generators (SPEC §13.39)."""

from __future__ import annotations

import json
from collections import defaultdict
from math import gcd, prod
from pathlib import Path
from typing import Any

import ext_motivic_c_adams as C
import pytest
from atlas.checks_elements import combination
from atlas.loader import load_plain

ROOT = Path(__file__).resolve().parent.parent
LAST = 40
TABLES = (
    "c_motivic_elements_to_20",
    "c_motivic_elements_21_to_30",
    "c_motivic_elements_31_to_40",
)
# the place of a class -> the stem and the filtration of the class that detects tau times its element
HIDDEN_BY_TAU = {
    (s, f, w): (target[0], target[1])
    for by, s, f, w, _, _, _, target in json.loads(C.FILE.read_text())[
        "hidden_extensions"
    ]
    if by == "tau"
}
Rows = list[dict[str, Any]]
Cells = dict[tuple[int, int], Rows]


@pytest.fixture(scope="module")
def data() -> dict[str, Any]:
    d: dict[str, Any] = load_plain(ROOT / "data" / "atlas.yaml")
    return d


@pytest.fixture(scope="module")
def rows(data: dict[str, Any]) -> Rows:
    out: Rows = [
        e
        for t in data["element_tables"]
        if t["id"] in TABLES
        for e in t["elements"]
    ]
    return out


@pytest.fixture(scope="module")
def classical(data: dict[str, Any]) -> dict[str, dict[str, Any]]:
    return {
        n: e
        for t in data["element_tables"]
        if t["atlas"] == "classical_stable"
        for e in t["elements"]
        for n in (e["name"], *e.get("aliases", []))
    }


@pytest.fixture(scope="module")
def bases(rows: Rows, classical: dict[str, dict[str, Any]]) -> Cells:
    """The basis of each cell with weight >= -6: its own rows, and the multiples by tau of those above. A multiple of an element that realizes to
    0 has the realization 0 too."""
    out = defaultdict(list)
    for e in rows:
        if e.get("basis"):
            s, w = e["source"]["s"], e["source"]["w"]
            out[s, w].append(e)
            c = classical.get(e["realizes_to"], {})
            if c.get("basis"):
                # {tau g^2} has order 8, its multiple bar kappa^2 has order 4
                n = e["order"], c["order"]
                below = e if "infinite" in n else {**e, "order": gcd(*n)}
                for v in range(-6, w):
                    out[s, v].append(below)
            for v in range(w - e.get("tau_torsion", 1) + 1, w):
                out[s, v].append(e)
    return out


@pytest.fixture(scope="module")
def survivors() -> list[tuple[C.Class, int, int | None]]:
    """The classes left on the last page, with their highest and lowest weight (None: all below)."""
    t = C.Table()
    last = C.pages(t)[0][-1]
    return [x for s in range(1, LAST + 1) for x in C.weights(t, last, s)]


def test_orders_are_the_classes_left(
    bases: Cells, survivors: list[tuple[C.Class, int, int | None]]
) -> None:
    left: dict[tuple[int, int], int] = defaultdict(int)
    for x, high, low in survivors:
        for v in range(-6 if low is None else low, high + 1):
            left[x[0], v] += 1
    for s in range(1, LAST + 1):
        for w in range(-6, LAST + 3):
            assert prod(e["order"] for e in bases[s, w]) == 2 ** left[s, w], (
                s,
                w,
            )


def test_the_orders_are_those_of_the_groups(bases: Cells) -> None:
    """Not only their product: with the extensions by 2 the last page gives the cyclic summands."""
    groups = dict(json.loads(C.FILE.read_text())["rows"])
    for s in range(1, LAST + 1):
        for w in range(-6, s + 1):
            want: list[int] = next(
                (
                    g
                    for high, low, g in groups[s]
                    if w <= high and (low is None or w >= low)
                ),
                [],
            )
            mine = sorted((e["order"] for e in bases[s, w]), reverse=True)
            assert mine == [2**n for n in want], (s, w)


def test_every_class_left_is_named_or_a_multiple(
    rows: Rows, survivors: list[tuple[C.Class, int, int | None]]
) -> None:
    """A basis element stands on a class of its filtration that is left in its weight and in no higher one. The class is left in all lower weights
    if the element has all its multiples by tau there, and only in this one if tau kills the element; the exceptions are the hidden extensions
    by tau, where the multiple is detected by a class of higher filtration."""
    classes = {(x[0], x[1], high): low for x, high, low in survivors}
    # two classes of one place: h_2 d_1, which stays in all lower weights, and h_1^4 h_5; f_1 and h_1^2 h_3 h_5, which both stay
    assert len(survivors) == len(classes) + 2
    only_there = {(x[0], x[1], high) for x, high, low in survivors if low}
    forever_there = {
        (x[0], x[1], high) for x, high, low in survivors if not low
    }
    assert only_there & forever_there == {(35, 5, 20)}
    hidden = HIDDEN_BY_TAU
    seen = set()
    for e in rows:
        s, w = e["source"]["s"], e["source"]["w"]
        if not e.get("basis") or s == 0:
            continue
        at = (s, e["filtration"], w)
        assert at in classes, e["name"]
        if at in hidden:
            seen.add(at)
            assert classes[at] == w
            assert (*hidden[at], w - 1) in classes, e["name"]
            # tau^k x is left as long as the class it goes to
            forever = classes[(*hidden[at], w - 1)] is None
            assert forever == (e["realizes_to"] != "0"), e["name"]
            assert ("tau_torsion" in e) == (not forever), e["name"]
        else:
            # {h_2 e_0 g}: a hidden extension by tau starts at the last multiple of its class
            goes_on = at in forever_there or (*at[:2], w - 1) in hidden
            assert at in only_there or goes_on
            if at != (35, 5, 20):
                assert goes_on == (e["realizes_to"] != "0"), e["name"]
            # nu{e_0^2} has a multiple by tau on the last page, but realizes to 0
            assert ("tau_torsion" in e) == (at == (37, 9, 22)), e["name"]
    # no generators: h_1 c_0 d_0 in the degree (23, 8, 14) detects 4{h_2 g}, and tau h_0 g^2 in (40, 9, 23) twice {tau g^2}
    assert hidden.keys() - seen == {(23, 8, 14), (40, 9, 23)}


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
                # a hidden extension by tau raises the filtration
                at = (s, e.get("filtration"), e["source"]["w"])
                f = HIDDEN_BY_TAU.get(at, at)[1]
                assert f == c.get("filtration"), e["name"]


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
        if t["id"] not in TABLES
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


def test_the_multiples_of_an_element_that_realizes_to_0(
    data: dict[str, Any],
) -> None:
    """tau nu^2 {h_2 g} = eta kappa^2 is not 0 (`tau_torsion`): without it E098 misses a generator, and with a realization E101 speaks."""
    from atlas.checks_elements import _bases_against_values, _tau_multiples
    from atlas.model import Atlas

    table = next(t for t in data["element_tables"] if t["id"] == TABLES[1])
    row = next(e for e in table["elements"] if "tau_torsion" in e)
    A = Atlas(data)
    assert _tau_multiples(A, data, table, row) == [{"s": 29, "w": 17}]
    less = {k: v for k, v in row.items() if k != "tau_torsion"}
    d = {
        **data,
        "element_tables": [
            {**table, "elements": [less]},
            *(
                t
                for t in data["element_tables"]
                if t["atlas"] == "classical_stable"
            ),
        ],
    }
    assert _tau_multiples(A, d, table, less) == []
    rest = [
        {
            **table,
            "elements": [
                less if e is row else e
                for e in table["elements"]
                if e["source"]["s"] == 29
            ],
        }
    ]
    found = list(_bases_against_values(A, {**d, "element_tables": rest}))
    assert [f.code for f in found] == ["E098"]
    assert "17" in found[0].message


def test_a_wrong_tau_torsion_is_found(data: dict[str, Any]) -> None:
    from atlas.checks_elements import _realized_in, _tau_torsion
    from atlas.model import Atlas

    table = next(t for t in data["element_tables"] if t["id"] == TABLES[1])
    row = next(e for e in table["elements"] if "tau_torsion" in e)
    A = Atlas(data)
    to = _realized_in(A, "motivic_stable")
    assert to == "classical_stable"
    assert _realized_in(A, "classical_stable") == ""

    def messages(to: str, **kw: Any) -> list[str]:
        found = list(_tau_torsion(to, {**row, **kw}, ()))
        assert all(f.code == "E101" for f in found)
        return [f.message for f in found]

    assert messages(to) == []
    assert len(messages(to, basis=False)) == 1
    assert "no basis" in messages(to, basis=False)[0]
    assert "no realization" in messages("")[0]
    assert "realizes to 0" in messages(to, realizes_to="\\kappa")[0]
    # in stem 29 realization is injective in the weights up to 15: the multiple in weight 16 may be one that is not 0
    assert messages(to, tau_torsion=3) == []
    assert "weight 15" in messages(to, tau_torsion=4)[0]
