"""The Adams spectral sequence over C to stem 40 (scripts/tables/ext_motivic_c_adams.py): the printed names against the classes of our table, and the
groups it gives against those of the atlas (SPEC §6.1)."""

from __future__ import annotations

import json
import re
from collections import Counter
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
    for r, s, f, w, name, xs, value, y in DOC["differentials"]:
        assert C.degree(name) == (s, f, w)
        assert len(xs) == len(name.split(" + "))
        u = (s - 1, f + r, w)
        assert C.degree(value) == u
        for d, z in (*(((s, f, w), x) for x in xs), (u, y)):
            assert tuple(z[:2]) == d[:2] and tuple(z) in table.basis(d)
    shift = {
        "tau": (0, 0, -1),
        "2": (0, 1, 0),
        "eta": (1, 1, 1),
        "nu": (3, 1, 2),
    }
    for by, s, f, w, name, x, target, y in DOC["hidden_extensions"]:
        assert C.degree(name) == (s, f, w)
        ds, df, dw = shift[by]
        t = C.degree(target)
        assert (t[0], t[2]) == (s + ds, w + dw) and t[1] > f + df
        for n, d, z in ((name, (s, f, w), x), (target, t, y)):
            assert tuple(z[:2]) == d[:2] and tuple(z) in table.basis(d)
            if n not in C.AMBIGUOUS:
                assert table.basis(d) == [tuple(z)]


def test_the_generators_are_those_of_table_8() -> None:
    """The list typed from Isaksen-Wang-Xu, Table 4, against the file of Table 8 of Stable stems."""
    rows = json.loads((EXT / "stable-stems-table8.json").read_text())["rows"]
    # what the older source calls otherwise; "t" would be tau in our file
    other = {
        "r": "D h2^2",
        "q": "D h1 h3",
        "Pj": "P j",
        "t": "T",
        "y": "D h3^2",
        "u": "D h1 d0",
        "z": "D h0^2 e0",
    }
    first = {
        (
            (r["stem"], r["f"], r["w"]),
            other.get(
                " ".join(r["name"].replace("τ", "t ").split()),
                " ".join(r["name"].replace("τ", "t ").split()),
            ),
        )
        for r in rows
        if r["stem"] <= C.LAST + 1
    }
    assert first == {(d, name) for d, name, _ in C.GENERATORS}


def test_the_names_with_two_classes(table: C.Table) -> None:
    """f_0 is one of two classes, f_0 and f_0 + tau h_1^3 h_4; d_2 is the same on both. The others are products that the table has."""
    d = (18, 4, 10)
    other = (18, 4, 0)
    assert table.basis(d) == [other, C.AMBIGUOUS["f0"]]
    maps = C.pages(table)[1][0]
    assert maps[d].rest(table.vector([other], d)) == (0, 0)

    def times_h0(x: C.Class, n: int) -> C.Class:
        for _ in range(n):
            (x,) = table.by[x, 0]
        return x

    assert times_h0((23, 7, 0), 2) == C.AMBIGUOUS["h0^2 i"]
    assert times_h0((31, 1, 0), 7) == C.AMBIGUOUS["h0^7 h5"]
    # d_0 e_0 is the only class of its place in the weight 17, so tau^2 d_0 e_0 is tau times it
    assert table.basis((31, 8, 17)) == [C.AMBIGUOUS["t^2 d0 e0"]]


def test_the_differentials_that_follow(table: C.Table) -> None:
    moved = {
        (tuple(map(tuple, xs)), r): (tuple(y), w)
        for xs, r, y, w in DOC["moved"]
    }
    assert moved[((18, 5, 0),), 2] == ((17, 7, 0), 11)  # h_1 e_0
    assert moved[((23, 8, 1),), 2] == ((22, 10, 0), 12)  # h_0 i
    assert moved[((15, 3, 0),), 3] == ((14, 6, 0), 8)  # h_0^2 h_4
    assert moved[((31, 8, 0),), 2] == ((30, 10, 0), 18)  # d_0 e_0
    assert moved[((31, 9, 1),), 4] == ((30, 13, 1), 16)  # h_0^8 h_5
    for (xs, r), (y, w) in moved.items():
        for x in xs:
            assert (x[0] - 1, x[1] + r) == y[:2]
            assert w <= table.weight[x] and w <= table.weight[y]
    # h_1 d_0^2, h_1 d_1, h_0 e_0 g and h_1^2 e_1 are on the last page in some of their weights only
    assert DOC["stays_partly"] == [
        [[29, 9, 0], 17, 17],
        [[33, 5, 0], 19, 19],
        [[37, 9, 0], 22, 21],
        [[40, 6, 0], 23, 23],
    ]


def tau_rank(
    stays: list[tuple[C.Class, int, int | None]], stem: int, w: int
) -> int:
    """The length of the image of tau from the weight w + 1 to w: the multiples on the last page, and the hidden extensions."""
    hidden = {
        (tuple(x), v)
        for by, _, _, v, _, x, _, _ in DOC["hidden_extensions"]
        if by == "tau"
    }
    return sum(
        high > w
        and (low is None or w >= low or (w + 1 == low and (x, low) in hidden))
        for x, high, low in stays
        if x[0] == stem
    )


def test_the_orders_fit_the_cofibre_of_tau(table: C.Table) -> None:
    """The exact sequence pi_{s,w+1} -> pi_{s,w} -> pi_{s,w}(S/tau) -> pi_{s-1,w+1} -> pi_{s-1,w} with tau at both ends: the lengths fit
    in every degree. The differentials for S/tau come from the algebraic Novikov spectral sequence (`mod-tau-2.json`), from another
    program and not from the tables printed for the sphere."""
    doc = json.loads((EXT / "mod-tau-2.json").read_text())
    length: Counter[tuple[int, int]] = Counter()
    for row in doc["rows"]:
        r = dict(zip(doc["columns"], row, strict=True))
        # an h_1-tower is listed by its first class; its multiples have the same differential
        for k in range(C.LAST - r["stem"] + 2 if r["goes_on"] else 1):
            s, w = r["stem"] + k, r["weight"] + k
            length[s, w] += 0 if r["page"] else 1
            length[s - 1, w] -= bool(r["page"])
    last = C.pages(table)[0][-1]
    stays = [x for s in range(1, C.LAST + 1) for x in C.weights(table, last, s)]
    seen = 0
    for s in range(2, C.LAST + 1):
        for w in range(s + 2):
            cokernel = sum(given(s, w)) - tau_rank(stays, s, w)
            kernel = sum(given(s - 1, w + 1)) - tau_rank(stays, s - 1, w)
            assert cokernel + kernel == length[s, w], (s, w)
            seen += length[s, w] > 0
    assert seen > 100


def test_a_hidden_extension_by_2_is_counted_in_every_weight(
    table: C.Table,
) -> None:
    """Stem 23: h_0 h_2 g goes to h_1 c_0 d_0 in the weight 14, tau h_0 h_2 g to P h_1 d_0 below it."""
    assert [given(23, w) for w in (15, 14, 13, 12, 0)] == [
        [1],
        [3],
        [3, 1],
        [4, 3, 1],
        [4, 3, 1],
    ]


# the items that enter groups from this last page: compared too, but no confirmation of it
OURS = {
    "c_motivic_stems_10_to_22_high_weights",
    "c_motivic_stems_23_to_30_high_weights",
    "c_motivic_stems_31_to_33_high_weights",
    "c_motivic_stems_30_to_40_higher_weights",
}


def test_e_infinity_gives_the_groups_of_the_atlas() -> None:
    """The group over C that the atlas shows in each cell of the stems 1 to 40, integral or completed at 2: its 2-primary part is the one of the
    file. The values come from the classical stems, from vanishing and from papers, not from this file; those of `OURS`
    are not counted."""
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
        if c.origin_id not in OURS:
            seen[cell] = nf
    assert not skipped
    assert {s for s, _ in seen} == set(range(1, C.LAST + 1))
    assert len(seen) >= 350
    # the check sees a wrong page: on E_2 stem 14 has five classes in the weight 8, and two are left
    assert given(14, 8) == [1, 1] and checks_ext.large_bound(14, 8) == 5
