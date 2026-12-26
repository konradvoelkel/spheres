"""The ledger as a list of facts, each with the facts it was derived from: proof trees.

It is used by `cofibre_transport.py`, `complex_transport.py` and the modules of their rules, and by `replay_proofs.py`, which checks it.

A `Ledger` is the dictionary of verdicts that the rules read and write. Beside it stands a list of facts. Every change of a verdict is a
new fact; its number is larger than the numbers of its premises, so no argument goes in a circle. A rule says what it reads:

    fresh(out, e1, e2)   a new argument begins; it uses the verdicts on e1 and e2
    note(out, e)         it also uses the verdict on e
    out[e] = verdict     its conclusion; the premises are what was noted since `fresh`

All of these also take a plain dictionary, and then do nothing: the rules can be tested without a ledger. A premise that a rule forgets
to note is found by `replay_proofs.py`, which gives a rule the noted premises only.

A contradiction is not resolved and stops nothing: `Ledger.disputes` has it with its premises, and `disputed` finds the facts it touches.
"""

from __future__ import annotations

import csv
from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from cofibre_transport import Elt, Verdict

type Ids = frozenset[int]
NONE: Ids = frozenset()


@dataclass(frozen=True)
class Fact:
    id: int
    elt: Elt
    verdict: Verdict
    rule: str  # the rule that made it; an open verdict keeps the name of the rule that left it open
    premises: tuple[int, ...]
    kind: str = (
        "verdict"  # or "mortal": not a permanent cycle, the page not known
    )


@dataclass(frozen=True)
class Dispute:
    elt: Elt
    text: str
    premises: Ids


class Ledger(dict["Elt", "Verdict"]):
    def __init__(self) -> None:
        super().__init__()
        self.facts: list[Fact] = []
        self.at: dict[Elt, int] = {}  # the fact that holds now
        self.mortal: dict[Elt, int] = {}
        self.reads: set[int] = set()
        self.by = ""
        self.disputes: list[Dispute] = []

    def ids(self, e: Elt) -> Ids:
        """The facts that hold about e, none where the verdict says nothing."""
        out = set()
        if e in self.at:
            v = self[e]
            if v.status != "open" or v.pages not in ("", "all"):
                out.add(self.at[e])
        if e in self.mortal:
            out.add(self.mortal[e])
        return frozenset(out)

    def _add(self, e: Elt, v: Verdict, kind: str) -> int:
        n = len(self.facts) + 1
        self.facts.append(
            Fact(n, e, v, self.by or v.rule, tuple(sorted(self.reads)), kind)
        )
        return n

    def __setitem__(self, e: Elt, v: Verdict) -> None:
        if self.get(e) == v:
            return
        if v.status == "contradiction":
            self.reads |= self.ids(e)
            self.dispute(e, f"{v.rule}: {v.detail}")
        self.at[e] = self._add(e, v, "verdict")
        super().__setitem__(e, v)

    def remark(self, e: Elt, v: Verdict) -> None:
        """e is not a permanent cycle, though the verdict on it stays open."""
        self.mortal[e] = self._add(e, v, "mortal")

    def dispute(self, e: Elt, text: str) -> None:
        found = Dispute(e, text, frozenset(self.reads) | self.ids(e))
        if all((d.elt, d.text) != (e, text) for d in self.disputes):
            self.disputes.append(found)


def ids_of(out: Mapping[Elt, Verdict], e: Elt) -> Ids:
    return out.ids(e) if isinstance(out, Ledger) else NONE


def fresh(out: Mapping[Elt, Verdict], *premises: Elt, by: str = "") -> None:
    if isinstance(out, Ledger):
        out.reads, out.by = set(), by
        for e in premises:
            out.reads |= out.ids(e)


def note(out: Mapping[Elt, Verdict], e: Elt) -> None:
    if isinstance(out, Ledger):
        out.reads |= out.ids(e)


def note_ids(out: Mapping[Elt, Verdict], ids: Iterable[int]) -> None:
    if isinstance(out, Ledger):
        out.reads.update(ids)


def begin(out: Mapping[Elt, Verdict]) -> set[int]:
    """A part of an argument that may turn out to say nothing. To be ended by `end`."""
    if not isinstance(out, Ledger):
        return set()
    outer, out.reads = out.reads, set()
    return outer


def end(out: Mapping[Elt, Verdict], outer: set[int], keep: bool) -> Ids:
    """What was read since `begin`; it counts as read by the whole argument if `keep`."""
    if not isinstance(out, Ledger):
        return NONE
    inner = frozenset(out.reads)
    out.reads = outer | inner if keep else outer
    return inner


def reads(out: Mapping[Elt, Verdict]) -> Ids:
    return frozenset(out.reads) if isinstance(out, Ledger) else NONE


class Remembered[**P, T]:
    """A function whose values are kept with what was read for them; a later call counts as reading it again."""

    def __init__(
        self,
        function: Callable[P, T],
        ledger: Callable[[], Mapping[Elt, Verdict]],
    ) -> None:
        self.function, self.ledger = function, ledger
        self.values: dict[object, tuple[T, Ids]] = {}

    def __call__(self, *args: P.args, **kwargs: P.kwargs) -> T:
        out = self.ledger()
        if args not in self.values:
            outer = begin(out)
            value = self.function(*args, **kwargs)
            self.values[args] = value, end(out, outer, False)
        value, ids = self.values[args]
        note_ids(out, ids)
        return value

    def cache_clear(self) -> None:
        self.values.clear()


class Span:
    """A subspace of F2^n that knows from which facts each of its elements follows."""

    def __init__(self) -> None:
        self.rows: dict[int, tuple[int, Ids]] = {}

    def reduce(self, v: int, ids: Ids = NONE) -> tuple[int, Ids]:
        while v and (row := self.rows.get(v.bit_length())):
            v, ids = v ^ row[0], ids | row[1]
        return v, ids

    def add(self, v: int, ids: Ids) -> bool:
        v, ids = self.reduce(v, ids)
        if v:
            self.rows[v.bit_length()] = v, ids
        return bool(v)

    def why(self, v: int) -> Ids | None:
        """The facts from which v lies in the space, None if it does not."""
        rest, ids = self.reduce(v)
        return None if rest else ids

    def __contains__(self, v: int) -> bool:
        return self.why(v) is not None


def inputs(
    facts: Iterable[Fact], of_rule: Callable[[str], Iterable[str]]
) -> dict[int, frozenset[str]]:
    """For each fact the tables and theorems at the leaves of its tree: those of its rule and of its premises."""
    out: dict[int, frozenset[str]] = {}
    for f in facts:
        found = {x for part in f.rule.split("+") for x in of_rule(part)}
        out[f.id] = frozenset(found).union(*(out[p] for p in f.premises))
    return out


def tree(facts: list[Fact], root: int) -> list[int]:
    """The numbers of all facts in the proof tree of one, in the order of proof."""
    found, todo = {root}, [root]
    while todo:
        for p in facts[todo.pop() - 1].premises:
            if p not in found:
                found.add(p)
                todo.append(p)
    return sorted(found)


def disputed(ledger: Ledger) -> set[int]:
    """The premises of the contradictions, and every fact that rests on one of them."""
    out = {p for d in ledger.disputes for p in d.premises}
    for f in ledger.facts:
        if f.verdict.status == "contradiction" or not out.isdisjoint(
            f.premises
        ):
            out.add(f.id)
    return out


COLUMNS = [
    *("id", "kind", "stem", "filtration", "index", "tau_power"),
    *("status", "rule", "by", "detail", "open_pages", "lasts"),
    *("premises", "inputs", "disputed"),
]


def name(e: Elt) -> str:
    return ".".join(map(str, e[0])) + (f"*tau^{e[1]}" if e[1] else "")


def write(
    folder: Path, ledger: Ledger, rests: Mapping[int, frozenset[str]]
) -> None:
    """facts.csv and contradictions.csv."""
    bad = disputed(ledger)
    with (folder / "facts.csv").open("w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(COLUMNS)
        for f in ledger.facts:
            v = f.verdict
            w.writerow(
                [
                    *(f.id, f.kind, *f.elt[0], f.elt[1]),
                    *(v.status, v.rule, f.rule, v.detail, v.pages),
                    "yes" if v.lasts else "",
                    " ".join(map(str, f.premises)),
                    "+".join(sorted(rests[f.id])),
                    "yes" if f.id in bad else "",
                ]
            )
    with (folder / "contradictions.csv").open("w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(["class", "contradiction", "premises"])
        for d in ledger.disputes:
            w.writerow(
                [name(d.elt), d.text, " ".join(map(str, sorted(d.premises)))]
            )
