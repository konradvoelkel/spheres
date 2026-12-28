"""The hypotheses of Moss's theorem on a made-up sphere in which every differential is written down.

The product a b lies in stem 10 and filtration 6; a differential that crosses starts in stem 11. All weights are 0 unless said.
"""

from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path
from types import SimpleNamespace
from typing import cast

import pytest
from cofibre_transport import Ext
from moss import (
    FAILS,
    HOLDS,
    OPEN,
    Answer,
    Moss,
    read_facts,
    summary,
    tell,
    weights,
    worst,
)
from spectra_engine import INF, Deg, Engine, Fact

A, B, C = (4, 3, 0), (6, 3, 0), (5, 2, 0)
AB = 10, 6, 0
BC = 11, 5, 0


def fact(kind: str, deg: Deg, x: int, page: int, value: int = 0) -> Fact:
    return Fact(1, kind, "S", deg, x, page, value, "", (), ())


ENTRIES = [fact("life", d, 1, INF) for d in (A, B, C)]


def moss(
    dims: dict[Deg, int],
    facts: Sequence[Fact] = (),
    last: int = 20,
    studied: Sequence[int] = (0,),
) -> Moss:
    en = Engine()
    known = {A: 1, B: 1, C: 1} | dims
    s = en.spectrum("S", lambda d: known.get(d, 0))
    tell(en, [*ENTRIES, *facts], len(ENTRIES) + len(facts))
    return Moss(en, s, {n: list(studied) for n in range(last + 1)}, last)


def crossing(m: Moss, r: int = 2) -> str:
    return worst(v for v, _ in m.crossing(AB, r))


def dies(deg: Deg, page: int) -> list[Fact]:
    """d_page is not zero on the class of this degree, and it survives until then; the target is the one class there is."""
    return [
        fact("life", deg, 1, page),
        fact("end", deg, 1, page),
        fact("cell", deg, 1, page, 0b10),
    ]


def test_nothing_there() -> None:
    m = moss({})
    got = m.check(((A, 1), (B, 1), (C, 1)), 0, 0, 2)
    assert got == Answer(2, HOLDS, ())


@pytest.mark.parametrize(
    ("source", "page", "r", "verdict"),
    [
        ((11, 4, 0), 3, 2, FAILS),  # from 4 to 7: over 6
        ((11, 4, 0), 2, 2, HOLDS),  # to 6: gone before E_3
        ((11, 5, 0), 2, 2, HOLDS),  # to 7, but it starts only 1 below
        ((11, 3, 0), 4, 3, FAILS),  # exactly r below
        ((11, 4, 0), 3, 3, HOLDS),  # less than r below
        ((11, 0, 0), 9, 2, FAILS),
        ((11, 0, 0), 9, 6, FAILS),
        ((11, 0, 0), 9, 7, HOLDS),
        ((10, 4, 0), 3, 2, HOLDS),  # another stem
    ],
)
def test_what_crosses(source: Deg, page: int, r: int, verdict: str) -> None:
    to = source[0] - 1, source[1] + page, 0
    m = moss({source: 1, to: 1}, dies(source, page))
    assert crossing(m, r) == verdict


def test_a_differential_that_is_not_known() -> None:
    x, below, above = (11, 4, 0), (10, 6, 0), (10, 7, 0)
    assert crossing(moss({x: 1, above: 1})) == OPEN
    assert crossing(moss({x: 1, below: 1})) == HOLDS  # nothing above to hit
    assert crossing(moss({x: 1, above: 1}, [fact("life", x, 1, INF)])) == HOLDS
    # it dies, by d_2 or by d_3
    both = {x: 1, below: 1, above: 1}
    assert crossing(moss(both, [fact("end", x, 1, 3)])) == OPEN
    assert crossing(moss(both, [fact("end", x, 1, 2)])) == HOLDS
    late = [fact("end", x, 1, 3), fact("life", x, 1, 3)]
    assert crossing(moss(both, late)) == FAILS


def test_a_target_that_is_hit_before_is_no_target() -> None:
    x, above = (11, 4, 0), (10, 7, 0)
    assert crossing(moss({x: 1, above: 1}, [fact("hit", above, 1, 3)])) == HOLDS


def test_every_vector_is_asked() -> None:
    """The basis elements die early, their sum lives and crosses."""
    x, below, above = (11, 4, 0), (10, 6, 0), (10, 7, 0)
    facts = [
        *(fact("end", x, v, 2) for v in (1, 2)),
        *(fact("cell", x, v, 2, 0b10) for v in (1, 2)),
        fact("life", x, 3, 3),
        fact("end", x, 3, 3),
    ]
    assert crossing(moss({x: 2, below: 1, above: 1}, facts)) == FAILS


def test_a_degree_that_is_not_known_or_not_studied() -> None:
    x = 11, 4, 0
    m = moss({})
    m.s._dim = lambda d: None if d == x else 0
    m.s.dims.clear()
    assert crossing(m) == OPEN
    assert crossing(moss({}, last=10)) == OPEN
    assert crossing(moss({}, last=11)) == HOLDS


def test_the_product_is_zero_on_a_page() -> None:
    x = 11, 4, 0
    known = moss({x: 1, AB: 1}, [*dies(x, 2), fact("hit", AB, 1, 3)])
    assert [known.zero(AB, 1, r) for r in (2, 3)] == [FAILS, HOLDS]
    unknown = moss({x: 1, AB: 1})
    assert [unknown.zero(AB, 1, r) for r in (2, 3)] == [FAILS, OPEN]
    permanent = moss({x: 1, AB: 1}, [fact("life", x, 1, INF)])
    assert permanent.zero(AB, 1, 3) == FAILS


def test_the_entries() -> None:
    m = moss({(5, 3, 0): 1, (3, 9, 0): 1})
    top = 3, 9, 0
    m.engine.spectra["S"].dims.clear()
    a = 4, 5, 0
    m.s._dim = lambda d: int(d in (a, top, B, C))
    assert m.check(((a, 1), (B, 1), (C, 1)), 0, 0, 2).verdict == OPEN
    m.given = {(a, 1)}
    assert m.check(((a, 1), (B, 1), (C, 1)), 0, 0, 2).verdict == HOLDS
    m.given = set()
    m.s.state(a, 1).end = 4
    assert m.check(((a, 1), (B, 1), (C, 1)), 0, 0, 2).verdict == FAILS


def test_both_products_count() -> None:
    triple = (A, 1), (B, 1), (C, 1)
    x = 12, 3, 0  # over b c, in stem 11 and filtration 5
    m = moss({x: 1, (11, 6, 0): 1}, dies(x, 3))
    assert m.check(triple, 0, 0, 2).verdict == FAILS
    assert m.check(triple, 0, 0, 3).verdict == HOLDS
    assert m.check(triple, None, 0, 3).verdict == OPEN
    assert m.check(triple, 0, None, 3).verdict == OPEN


def test_the_first_page_with_both_products_zero() -> None:
    x = 11, 4, 0
    triple = (A, 1), (B, 1), (C, 1)
    m = moss({x: 1, AB: 1}, [*dies(x, 2), fact("hit", AB, 1, 3)])
    verdict, answer = summary(m.pages(triple, 1, 0))
    assert (verdict, answer.page) == (HOLDS, 3)
    never = moss({AB: 1})
    assert summary(never.pages(triple, 1, 0))[0] == FAILS


def test_only_the_weight_of_the_product() -> None:
    """The differential lies in weight 1, and tau is no isomorphism from there to weight 0."""
    x, to = (11, 4, 1), (10, 7, 1)
    m = moss({x: 1, to: 1}, dies(x, 3), studied=(0, 1))
    assert crossing(m) == HOLDS
    assert worst(v for v, _ in m.crossing((10, 6, 1), 2)) == FAILS
    # if weight 0 is not on the list it is that of the next one
    m = moss({x: 1, to: 1}, dies(x, 3), studied=(1,))
    assert crossing(m) == FAILS


def test_the_weights_where_something_begins_or_ends() -> None:
    ext = SimpleNamespace(
        weight={(5, 1, 0): 3, (6, 1, 0): 9, (9, 1, 0): 7},
        torsion={(5, 1, 0): None, (6, 1, 0): 4, (9, 1, 0): 1},
    )
    got = weights(cast(Ext, ext), 9)
    assert got[5] == got[6] == [2, 3, 5, 6, 8, 9]
    assert got[7] == [5, 6, 8, 9]
    assert got[9] == [6, 7]


def test_worst() -> None:
    assert worst([]) == HOLDS
    assert worst([HOLDS, OPEN]) == OPEN
    assert worst([OPEN, FAILS, HOLDS]) == FAILS


HEAD = "id,kind,spectrum,stem,filtration,weight,vector,page,value,rule,args,premises\n"


def test_the_full_leibniz_rule_is_refused(tmp_path: Path) -> None:
    path = tmp_path / "facts.csv"
    fine = '1,life,S,4,3,0,1,5,0x0,page,"[]",\n2,life,C2,4,3,0,1,5,0x0,pull,"[]",1\n'
    path.write_text(HEAD + fine)
    facts, last = read_facts(path)
    assert (len(facts), last) == (1, 2)
    path.write_text(HEAD + fine + '3,life,C2,4,3,0,1,6,0x0,product,"[]",1\n')
    with pytest.raises(SystemExit, match="Leibniz"):
        read_facts(path)
