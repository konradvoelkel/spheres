"""The Adams spectral sequence over C to stem 22 (scripts/tables/ext_motivic_c_adams.py): the printed names against the classes of our table, and the
groups it gives against those of the atlas (SPEC §13.38)."""

from __future__ import annotations

import json
import re
from pathlib import Path

import ext_motivic_c_adams as C
import pytest
from atlas import checks_ext
from atlas import terms as T
from atlas.compare import cell_resolver
from conftest import real_atlas, real_table

DOC = json.loads(C.FILE.read_text())
EXT = Path(C.EXT)


@pytest.fixture(scope="module")
def table() -> C.Table:
    return C.Table()


def exponents(nf: T.NF) -> list[int]:
    return sorted(
        (q.bit_length() - 1 for q in nf.torsion if q & (q - 1) == 0),
        reverse=True,
    )


def given(stem: int, w: int) -> list[int]:
    """The exponents of the group that the file has."""
    for high, low, group in dict(DOC["rows"])[stem]:
        if w <= high and (low is None or w >= low):
            out: list[int] = group
            return out
    return []


def test_the_file_is_what_the_program_writes() -> None:
    assert C.FILE.read_text() == C.dump(C.table())


def test_every_printed_name_has_the_degree_of_its_class(
    table: C.Table,
) -> None:
    """Stem, filtration and weight of the name, of the printed place and of the class; the target is where d_r or the extension leads."""
    for r, s, f, w, name, x, value, y in DOC["differentials"]:
        assert C.degree(name) == (s, f, w) == (*x[:2], table.weight[tuple(x)])
        u = (s - 1, f + r, w)
        assert C.degree(value) == u == (*y[:2], table.weight[tuple(y)])
    shift = {"tau": (0, 0, -1), "eta": (1, 1, 1), "nu": (3, 1, 2)}
    for by, s, f, w, name, x, target, y in DOC["hidden_extensions"]:
        assert C.degree(name) == (s, f, w)
        ds, df, dw = shift[by]
        t = C.degree(target)
        assert (t[0], t[2]) == (s + ds, w + dw) and t[1] > f + df
        for d, z in ((C.degree(name), tuple(x)), (t, tuple(y))):
            assert z[:2] == d[:2] and z in table.basis(d)
            if d not in C.AMBIGUOUS:
                assert table.basis(d) == [z]


def test_the_generators_are_those_of_table_8() -> None:
    """The list typed from Isaksen-Wang-Xu, Table 4, against the file of Table 8 of Stable stems."""
    rows = json.loads((EXT / "stable-stems-table8.json").read_text())["rows"]
    first = {
        ((r["stem"], r["f"], r["w"]), r["name"].replace("τ", "t "))
        for r in rows
        if r["stem"] <= C.LAST + 1
    }
    assert first == {(d, name) for d, name, _ in C.GENERATORS}


def test_the_ambiguous_name_does_not_matter(table: C.Table) -> None:
    """f_0 is one of two classes, f_0 and f_0 + tau h_1^3 h_4; d_2 is the same on both."""
    (d,) = C.AMBIGUOUS
    other = (18, 4, 0)
    assert table.basis(d) == [other, C.AMBIGUOUS[d]]
    maps = C.pages(table)[1][0]
    assert maps[d].rest(table.vector([other], d)) == (0, 0)


def test_the_differentials_that_follow() -> None:
    moved = {(tuple(x), r): tuple(y) for x, r, y in DOC["moved"]}
    assert moved[(18, 5, 0), 2] == (17, 7, 0)  # h_1 e_0
    assert moved[(23, 8, 1), 2] == (22, 10, 0)  # h_0 i
    assert moved[(15, 3, 0), 3] == (14, 6, 0)  # h_0^2 h_4
    for (x, r), y in moved.items():
        assert (x[0] - 1, x[1] + r) == y[:2]


def test_e_infinity_gives_the_groups_of_the_atlas() -> None:
    """The group over C that the atlas shows in each cell of the stems 1 to 22, integral or completed at 2: its 2-primary part is the one of the
    file. The values come from the classical stems, from vanishing and from papers, not from this file."""
    A, cells = real_atlas(), real_table()
    seen, skipped = {}, []
    for aid, key, level in cells:
        if A.kind(aid) != "motivic_stable" or level != "sections":
            continue
        value = A.group_value(cells, aid, key, "C")
        if not value or not (c := value["cand"]):
            continue
        if not 1 <= (stem := c.source["s"]) <= C.LAST:
            continue
        cell, loc = (stem, c.source["w"]), c.localization
        if loc and not (loc.get("kind") == "completion" and loc["at"] == 2):
            continue
        # C is algebraically closed, so K^M_n(C) is divisible for n > 0
        plain = re.sub(r"K\^M_[1-9]/\d+", "0", str(value["plain"]))
        term = A.plain_term(plain)
        nf = term and T.normalize(term, A.voc, cell_resolver(A, cells, "C"))
        if not isinstance(nf, T.NF) or checks_ext.two_length(nf) is None:
            skipped.append((cell, value["plain"]))
            continue
        assert exponents(nf) == given(*cell), (cell, c.origin_id)
        seen[cell] = nf
    assert not skipped
    assert {s for s, _ in seen} == set(range(1, C.LAST + 1))
    assert len(seen) >= 250
    # the check sees a wrong page: on E_2 stem 14 has five classes in the weight 8, and two are left
    assert given(14, 8) == [1, 1] and checks_ext.large_bound(14, 8) == 5
