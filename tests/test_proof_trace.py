"""The proof trees of the ledger (`proof_trace.py`) and their check (`replay_proofs.py`)."""

from __future__ import annotations

import csv
from dataclasses import replace
from pathlib import Path

import cofibre_transport as ct
import proof_trace as pt
import pytest
import replay_proofs as rp
from test_cofibre_transport import Y1, Y2, X, hidden, small_ext
from test_product_transport import CYCLE, INJECTIVE, E, T, setting
from test_product_transport import A as PA

OPEN = ct.Verdict("open", "-")
A, B, C, D = (((n, 1, 0), 0) for n in (5, 6, 7, 8))


def cycle(rule: str) -> ct.Verdict:
    return ct.Verdict("survives", rule)


def chain() -> pt.Ledger:
    """B from A, C from B; D alone."""
    out = pt.Ledger()
    out[A] = cycle("B2")
    for e, premise in ((B, A), (C, B)):
        pt.fresh(out, premise)
        out[e] = cycle("L")
    pt.fresh(out)
    out[D] = cycle("Z")
    return out


def test_a_tree_holds_what_its_premises_reach() -> None:
    out = chain()
    assert pt.tree(out.facts, out.at[C]) == [1, 2, 3]
    assert pt.tree(out.facts, out.at[D]) == [4]


def test_the_same_verdict_is_no_new_fact_and_an_open_class_no_premise() -> None:
    out = chain()
    out[D] = cycle("Z")
    assert len(out.facts) == 4
    out[A] = OPEN
    assert out.ids(A) == frozenset()
    out[A] = replace(OPEN, pages="3")
    assert out.ids(A) == {6}


def test_a_contradiction_marks_what_rests_on_it_and_stops_nothing() -> None:
    out = chain()
    pt.fresh(out, A)
    out[B] = ct.Verdict("contradiction", "D/L", "a target")
    assert [d.elt for d in out.disputes] == [B]
    assert out.disputes[0].premises == {1, 2}
    assert pt.disputed(out) == {1, 2, 3, 5}  # not D


def test_a_remembered_value_is_read_again_and_a_silent_part_is_not() -> None:
    out = chain()

    def look(e: ct.Elt) -> str:
        pt.note(out, e)
        return out[e].status

    f = pt.Remembered(look, lambda: out)
    for _ in range(2):
        pt.fresh(out)
        assert f(A) == "survives"
        assert pt.reads(out) == {1}
    outer = pt.begin(out)
    f(B)
    assert pt.end(out, outer, keep=False) == {2}
    assert pt.reads(out) == {1}


def test_a_span_knows_what_a_sum_rests_on() -> None:
    span = pt.Span()
    assert span.add(0b011, frozenset({1})) and span.add(0b110, frozenset({2}))
    assert not span.add(0b101, frozenset({3}))
    assert span.why(0b101) == frozenset({1, 2})
    assert span.why(0b011) == frozenset({1})
    assert span.why(0b100) is None


def rules(ext: ct.Ext) -> ct.Rules:
    return ct.Rules(ext, ct.Cofibre(), ct.Maps())


def replayed(
    ext: ct.Ext, out: pt.Ledger, more: ct.Rules | None = None
) -> rp.Replay:
    return rp.Replay(out.facts, more or rules(ext), 20, {}, None)


def test_a_fact_follows_from_its_premises_and_not_without_them() -> None:
    ext = small_ext((X, 5, None), (Y1, 5, 2), (Y2, 5, None))
    out = pt.Ledger()
    for e in ext.index:
        out[e] = OPEN
    out[X, 0] = ct.Verdict("dies", "B1!", "d_2(x) = 9.4.0")
    ct.apply_targets(ext, out, 20)
    replay = replayed(ext, out)
    found = [f for f in out.facts if f.premises]
    assert [f.elt for f in found] == [(Y1, 0), (Y1, 1)]
    for f in found:
        assert replay.check(f) == ""
        assert "the premises give" in replay.check(replace(f, premises=()))
        assert "not older" in replay.check(replace(f, premises=(f.id,)))


def test_rule_h_names_the_differential_it_starts_from() -> None:
    h = hidden()
    out = pt.Ledger()
    for e, v in h.out.items():
        out[e] = v
    h = ct.HiddenTau(ct.Rules(h.ext, h.co, h.maps), out, 20)
    h.apply()
    new, lasts = out.facts[1:]
    assert (new.premises, new.rule) == ((1,), "H")
    assert lasts.verdict.lasts and lasts.premises == (2,)
    replay = replayed(h.ext, out, ct.Rules(h.ext, h.co, h.maps))
    assert replay.check(new) == replay.check(lasts) == ""
    assert replay.check(replace(new, premises=()))


@pytest.mark.parametrize(
    ("want", "got", "ok"),
    [
        (("open", "2,3"), ("open", "3"), True),
        (("open", "2,3"), ("open", "3,4"), False),
        (("open", "2,3"), ("open", "all"), False),
        (("open", "2,3"), ("survives", ""), True),
        (("survives", ""), ("open", "2"), False),
        (("dies", ""), ("survives", ""), False),
    ],
)
def test_only_the_same_or_more_counts_as_following(
    want: tuple[str, str], got: tuple[str, str], ok: bool
) -> None:
    a, b = (ct.Verdict(s, "K", "", pages) for s, pages in (want, got))
    assert rp.follows(small_ext(), a, b) is ok
    assert not rp.follows(small_ext(), a, None)


def test_another_target_or_no_target_does_not_follow() -> None:
    ext = small_ext((Y1, 5, None), (Y2, 5, None))
    a, b, none = (
        ct.Verdict("dies", "P", f"d_2(x) {x}")
        for x in ("= 9.4.0", "= 9.4.1", "is not zero")
    )
    assert rp.follows(ext, none, a) and rp.follows(ext, a, a)
    assert not rp.follows(ext, a, b) and not rp.follows(ext, a, none)


def test_the_files_are_read_back_as_they_were(tmp_path: Path) -> None:
    out = chain()
    pt.fresh(out, D, by="M")
    out[D] = ct.Verdict("open", "B2-", "", "2,3", lasts=True)
    pt.fresh(out, A)
    out.remark(B, ct.Verdict("dies", "E", "why"))
    out.dispute(B, "both")
    pt.write(tmp_path, out, pt.inputs(out.facts, ct.inputs_of_rule))
    assert rp.read_facts(tmp_path / "facts.csv") == out.facts
    with (tmp_path / "contradictions.csv").open() as fh:
        assert [r["class"] for r in csv.DictReader(fh)] == ["6.1.0"]


def test_facts_from_the_tables_must_come_out_again() -> None:
    facts = chain().facts
    assert rp.from_tables(facts, facts) == []
    assert [f.id for f, _ in rp.from_tables(facts, facts[1:])] == [1]


def test_a_rule_with_values_names_what_it_read(tmp_path: Path) -> None:
    """a t is not zero and a e is, a a permanent cycle: so t is not the target of e."""
    rule, verdicts = setting(tmp_path, INJECTIVE, {})
    out = pt.Ledger()
    for e, v in verdicts.items():
        out[e] = v
    rule.apply(out, 50)
    found = out.facts[-1]
    assert (found.elt, found.verdict.status, found.rule) == (
        (E, 0),
        "survives",
        "P",
    )
    assert [out.facts[p - 1].elt for p in found.premises] == [
        (PA, 0),
        (E, 0),  # its open pages
    ]
    replay = rp.Replay(out.facts, rule.sphere.rules, 50, {}, rule)
    assert replay.check(found) == ""
    assert replay.check(replace(found, premises=()))


def test_a_ledger_keeps_a_contradiction_where_a_dictionary_stops(
    tmp_path: Path,
) -> None:
    out = pt.Ledger()
    rule, verdicts = setting(tmp_path, {}, {(E, 0): OPEN, (T, 0): CYCLE})
    for e, v in verdicts.items():
        out[e] = v
    pt.fresh(out)
    out[E, 0] = CYCLE
    rule.mortal[E, 0] = "a reason"
    rule.finish(out)
    assert [d.elt for d in out.disputes] == [(E, 0)]
    assert pt.disputed(out) == {out.at[E, 0]}
