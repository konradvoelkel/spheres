"""Verdicts on sums (`vector_verdicts.py`) on a made-up sphere.

x, y in (10, 2) and z in (10, 1); s, t in (9, 4), a possible d_2 of x and y; u in (9, 5), a possible d_3 of them, and w in (9, 6).
"""

from __future__ import annotations

import csv
from pathlib import Path

import cofibre_transport as ct
import pytest
import replay_proofs as rp
import replay_vectors as rv
import spectra_blind_test as sbt
import vector_blind_test as bt
import vector_verdicts as vv
from proof_trace import Fact, Ledger, disputed

X, Y, S, T = (10, 2, 0), (10, 2, 1), (9, 4, 0), (9, 4, 1)
U, W = (9, 5, 0), (9, 6, 0)
DEG = (10, 2, 5)


def dies(target: str) -> ct.Verdict:
    return ct.Verdict("dies", "B1!", f"d_{target}")


CYCLE = ct.Verdict("survives", "B2")


def setting(
    x: str,
    y: str,
    gens: tuple[ct.Gen, ...] = (X, Y, S, T, U),
    free: tuple[ct.Gen, ...] = (),
    gone: ct.Gone | None = None,
    image: tuple[int, int] | None = None,
    **more: ct.Verdict,
) -> tuple[vv.VectorRule, Ledger]:
    ext, co, maps = ct.Ext(), ct.Cofibre(), ct.Maps()
    for g in gens:
        ext.weight[g] = 5
        ext.torsion[g] = None if g in free else 1
        ext.by_bidegree[g[0], g[1]].append(g)
        ext.index[g, 0] = (g[0], g[1], 5), len(ext.basis[g[0], g[1], 5])
        ext.basis[g[0], g[1], 5].append((g, 0))
    if image:  # x and y go to classes of the cofibre with this vector each
        co.basis[DEG] = ["0", "1"]
        co.basis[9, 5, 5] = ["0"]
        co.diff[3][DEG].append((1, 1, (9, 5, 5)))
        co.top_page = 3
        co.permanent[DEG].add(2)
        co.proved_span[DEG].add(2)
        ct.collect_boundaries(co)
        maps.bottom = {X: (DEG, image[0]), Y: (DEG, image[1])}
        maps.bottom[U] = (9, 5, 5), 1
    rule = vv.VectorRule(None, ext, co, maps, gone=gone)
    out = Ledger()
    out[X, 0], out[Y, 0] = dies(x), dies(y)
    for name, v in more.items():
        out[{"s": S, "t": T, "u": U, "w": W}[name], 0] = v
    return rule, out


def the_sum(rule: vv.VectorRule) -> vv.Sum:
    (found,) = rule.sphere.sums[DEG]
    assert found.v == 3
    return found


def test_equal_values_make_a_sum_that_lives_longer() -> None:
    rule, out = setting("2(x) = 9.4.0", "2(x) = 9.4.0")
    rule.study_sums(out, 20)
    s = the_sum(rule)
    assert (s.verdict.status, s.verdict.pages) == ("open", "3")
    fact = out.facts[-1]
    assert fact.kind == "sum:10.2.0+10.2.1"
    assert fact.premises == (1, 2)


def test_without_a_later_target_the_sum_is_a_permanent_cycle() -> None:
    rule, out = setting("2(x) = 9.4.0", "2(x) = 9.4.0", (X, Y, S, T))
    rule.study_sums(out, 20)
    assert the_sum(rule).verdict.status == "survives"


@pytest.mark.parametrize("y", ["2(x) = 9.4.1", "2(x) = 9.4.0 + 9.4.1"])
def test_different_values_make_none(y: str) -> None:
    rule, out = setting("2(x) = 9.4.0", y)
    rule.study_sums(out, 20)
    assert not rule.sphere.sums[DEG]


def test_different_pages_make_none() -> None:
    rule, out = setting("2(x) = 9.4.0", "3(x) = 9.5.0")
    rule.study_sums(out, 20)
    assert not rule.sphere.sums[DEG]


HIT = (10, 3, 0)  # its d_2 hits u, where a d_3 of x lies


@pytest.mark.parametrize("known", [True, False])
def test_values_cancel_only_up_to_what_is_proved_to_be_hit(
    known: bool,
) -> None:
    """d_3(x) = u and d_3(y) = u + u'; u' is hit by a d_2, or may be."""
    other = (9, 5, 1)
    rule, out = setting(
        "3(x) = 9.5.0", "3(x) = 9.5.0 + 9.5.1", (X, Y, U, other, HIT)
    )
    out[HIT, 0] = dies("2(x) = 9.5.1") if known else ct.Verdict("open", "-")
    rule.study_sums(out, 20)
    assert len(rule.sphere.sums[DEG]) == known
    if known:
        assert the_sum(rule).ids and out.facts[-1].premises == (1, 2, 3)


def test_a_sum_is_found_once() -> None:
    rule, out = setting("2(x) = 9.4.0", "2(x) = 9.4.0")
    assert rule.study_sums(out, 20) == 1
    assert rule.study_sums(out, 20) == 0


def test_a_value_that_is_no_cycle_is_excluded_for_a_sum_too() -> None:
    """u itself supports a differential, so d_3(x + y) = 0: rule K."""
    v = (8, 7, 0)
    rule, out = setting(
        "2(x) = 9.4.0", "2(x) = 9.4.0", (X, Y, S, U, v), u=dies("2(x) = 8.7.0")
    )
    rule.study_sums(out, 20)
    s = the_sum(rule)
    assert (s.verdict.status, s.verdict.rule) == ("survives", "K")


def test_the_image_in_the_cofibre_decides() -> None:
    """i(x + y) supports a d_3, so x + y does; and it is a cycle if i(x + y) is, as u is not in ker i."""
    rule, out = setting(
        "2(x) = 9.4.0", "2(x) = 9.4.0", (X, Y, S, U, W), image=(3, 2)
    )
    rule.study_sums(out, 20)
    s = the_sum(rule)
    assert s.must.startswith("B1") and s.known == (3, 1)
    rule, out = setting(
        "2(x) = 9.4.0", "2(x) = 9.4.0", (X, Y, S, U), image=(3, 1)
    )
    rule.study_sums(out, 20)
    assert the_sum(rule).verdict.status == "survives"


@pytest.mark.parametrize("free", [(X,), ()])
def test_classical_data_speak_about_sums_with_a_free_summand(
    free: tuple[ct.Gen, ...],
) -> None:
    rule, out = setting(
        "2(x) = 9.4.0",
        "2(x) = 9.4.0",
        (X, Y, S, U, W),
        free=free,
        gone={(10, 2): 3},
    )
    rule.study_sums(out, 20)
    s = the_sum(rule)
    assert bool(s.must) == bool(free)
    assert (s.known == (3, 1)) == bool(free)


def test_a_sum_that_must_die_and_cannot_is_a_contradiction() -> None:
    rule, out = setting(
        "2(x) = 9.4.0",
        "2(x) = 9.4.0",
        (X, Y, S, W),
        gone={(10, 2): 3},
        free=(X,),
    )
    rule.study_sums(out, 20)
    assert len(out.disputes) == 1
    assert {1, 2} <= {p for f in out.facts for p in f.premises}
    assert disputed(out)


def test_a_lift_that_lives_against_classical_data_is_a_contradiction(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """A page is left, so only the check on the verdict itself can see it."""
    rule, out = setting(
        "2(x) = 9.4.0",
        "2(x) = 9.4.0",
        (X, Y, S, U),
        gone={(10, 2): 3},
        free=(X,),
    )
    monkeypatch.setattr(rule, "by_lift", lambda s, pages: CYCLE)
    rule.study_sums(out, 20)
    assert len(out.disputes) == 1
    assert "yet C" in out.disputes[0].text


def test_what_may_be_hit_is_known_once_the_sum_is() -> None:
    """d_3 into (9, 5) can come from x + y only, which is open or a permanent cycle."""
    rule, out = setting("2(x) = 9.4.0", "2(x) = 9.4.0", (X, Y, S, U, W))
    rule.know(out, 20)
    assert len(rule.sphere.targets((9, 5, 5), 4)) == 1
    rule.study_sums(out, 20)
    s = the_sum(rule)
    assert len(rule.sphere.targets((9, 5, 5), 4)) == 1  # open
    s.verdict = ct.Verdict("survives", "K")
    rule.know(out, 20)
    assert len(rule.sphere.targets((9, 5, 5), 4)) == 0
    s.verdict, s.known = dies("3(x) = 9.5.0"), (3, 1)
    rule.know(out, 20)
    assert len(rule.sphere.proved((9, 5, 5), 4)) == 1


def test_two_early_deaths_with_independent_values_leave_nothing() -> None:
    rule, out = setting("2(x) = 9.4.0", "2(x) = 9.4.1")
    rule.know(out, 20)
    assert len(rule.sphere.targets((9, 5, 5), 4)) == 0


def test_the_value_on_a_vector_needs_parts_that_live() -> None:
    rule, out = setting("2(x) = 9.4.0", "2(x) = 9.4.0")
    rule.study_sums(out, 20)
    sphere = rule.sphere
    assert sphere.value_on(DEG, 3, 2) == 0
    assert sphere.value_on(DEG, 1, 2) == 1
    assert sphere.value_on(DEG, 1, 3) is None
    assert sphere.value_on(DEG, 3, 3) is None  # open
    the_sum(rule).known = 3, 1
    assert sphere.value_on(DEG, 3, 3) == 1


def test_facts_on_sums_follow_from_their_premises_only() -> None:
    v = (8, 7, 0)
    rule, out = setting(
        "2(x) = 9.4.0", "2(x) = 9.4.0", (X, Y, S, U, v), u=dies("2(x) = 8.7.0")
    )
    rule.study_sums(out, 20)
    replay = rv.Replay(out.facts, rule.sphere.rules, 20, {}, rule)
    about = [f for f in out.facts if f.kind.startswith("sum:")]
    assert len(about) == 2
    assert [replay.check(f) for f in about] == ["", ""]
    first, last = about
    lost = Fact(
        last.id, last.elt, last.verdict, last.rule, (first.id,), last.kind
    )
    assert "the premises give None" in replay.check(lost)
    alone = Fact(first.id, X_, first.verdict, "S", (1,), first.kind)
    assert "the premises give None" in replay.check(alone)
    assert rp.follows(rule.sphere.ext, first.verdict, last.verdict)


X_ = (X, 0)


def chart(folder: Path, rows: dict[str, list[list[object]]]) -> Path:
    head = ["name", "stem", "Adams filtration", "weight", "tautorsion"]
    for page in bt.PAGES:
        with (folder / f"Adams-motivic-{page}.csv").open("w", newline="") as fh:
            w = csv.writer(fh)
            w.writerow([*head, "drinfo", "drtarget"])
            w.writerows(rows.get(page, []))
    return folder


def test_two_printed_sources_with_one_target_count_once(
    tmp_path: Path,
) -> None:
    rows: list[list[object]] = [
        ["x", 10, 2, 5, 1, "", "s"],
        ["y", 10, 2, 5, 1, "", "s"],
        ["s", 9, 4, 5, 1, "", ""],
    ]
    printed = bt.Printed(chart(tmp_path, {"E2": rows}), 20)
    assert printed.least[DEG] == printed.most[DEG] == 1
    table = {X: (5, 1), Y: (5, 1)}
    ledger = {
        (*X, 0): ("dies", "P", "d_2(x) = 9.4.0"),
        (*Y, 0): ("dies", "P", "d_2(x) = 9.4.0"),
    }
    one = {"stem": "10", "filtration": "2", "weight": "5"}
    lives = one | {"status": "survives", "not_permanent": ""}
    for sums, bad in (
        ([], [0, 1]),
        ([lives], [0, 0]),
        ([lives, lives], [1, 0]),
    ):
        found = bt.from_ledger(ledger, table, sums).violations(printed, 20)
        assert [len(x) for x in found.values()] == bad


def test_a_target_without_a_name_is_only_possible(tmp_path: Path) -> None:
    rows: list[list[object]] = [["x", 10, 2, 5, 1, "", "a + b"]]
    printed = bt.Printed(chart(tmp_path, {"E3": rows}), 20)
    assert (printed.least[DEG], printed.most[DEG]) == (0, 1)


def test_the_second_row_of_a_class_is_a_second_summand(tmp_path: Path) -> None:
    """As t D^2 h1 e0 g in the charts: d_3(x) = a + t b, and tau a = 0; so d_3(tau^j x) is not zero either."""
    rows: list[list[object]] = [
        ["x", 10, 2, 5, 0, "", "a"],
        ["x again", 10, 2, 5, 0, "t", "b"],
        ["a", 9, 5, 5, 1, "", ""],
        ["b", 9, 5, 6, 0, "", ""],
    ]
    printed = bt.Printed(chart(tmp_path, {"E3": rows}), 20)
    for j in range(4):
        deg = 10, 2, 5 - j
        assert (printed.least[deg], printed.most[deg]) == (1, 1)


def test_the_second_row_may_be_a_longer_differential(tmp_path: Path) -> None:
    """As h2^2 H1: d_3(x) = a with tau a = 0, and d_4(tau x) = tau b."""
    rows: list[list[object]] = [
        ["x", 10, 2, 5, 0, "", "a"],
        ["x again", 10, 2, 5, 0, "", "b"],
        ["a", 9, 5, 5, 1, "", ""],
        ["b", 9, 6, 5, 0, "", ""],
    ]
    printed = sbt.ByPage(chart(tmp_path, {"E3": rows}), 20)
    assert [printed.rank((10, 2, 5), r) for r in (2, 3, 4)] == [
        *((0, 0), (1, 1), (1, 1))
    ]
    assert [printed.rank((10, 2, 4), r) for r in (2, 3, 4)] == [
        *((0, 0), (0, 0), (1, 1))
    ]


def test_the_last_file_has_the_longer_differentials_too(
    tmp_path: Path,
) -> None:
    """d_10 in the file of the page E_6, and `p`: only possible, as h1 f2 in the charts."""
    rows: list[list[object]] = [
        ["x", 10, 2, 5, 0, "", "a"],
        ["y", 20, 2, 5, 0, "p t", "b"],
        ["a", 9, 12, 5, 0, "", ""],
        ["b", 19, 12, 6, 0, "", ""],
    ]
    printed = sbt.ByPage(chart(tmp_path, {"E6": rows}), 20)
    assert [printed.rank((10, 2, 5), r) for r in (9, 10)] == [(0, 0), (1, 1)]
    assert [printed.rank((20, 2, 5), r) for r in (9, 10)] == [(0, 0), (0, 1)]
    assert bt.power_of_tau("p t") == 1
