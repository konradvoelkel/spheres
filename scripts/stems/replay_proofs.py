"""Check the proof trees of a ledger: every fact is derived again from its recorded premises, and from nothing else.

    uv run python scripts/stems/replay_proofs.py --facts DIR/facts.csv [the options of the run that wrote it] [--jobs N] [--every K]

facts.csv is written by `complex_transport.py --out DIR` (`proof_trace.py`). For each fact that rests on others the program makes a ledger in
which only its premises are known and every other class is open, applies the one rule, and asks for the same conclusion or a stronger one.
A fact without premises must come out of the tables again. A premise has a smaller number than its conclusion, so there is no circle.

What this shows: the recorded premises are enough. The rules themselves are the same code, so an error in a rule is not found here.
"""

from __future__ import annotations

import csv
import multiprocessing
import re
import sys
from collections import Counter
from collections.abc import Iterable, Sequence
from pathlib import Path

import cofibre_transport as ct
from cofibre_transport import Elt, Ext, Verdict
from complex_transport import RuleM
from product_transport import Products
from proof_trace import Fact, name

OPEN = Verdict("open", "-")
TERM = r"(?<![\d.])\d+\.\d+\.\d+(?:\*tau\^\d+)?(?![\d.])"


def read_facts(path: Path) -> list[Fact]:
    out = []
    with path.open() as fh:
        for r in csv.DictReader(fh):
            g = int(r["stem"]), int(r["filtration"]), int(r["index"])
            v = Verdict(
                r["status"],
                r["rule"],
                r["detail"],
                r["open_pages"],
                r["lasts"] == "yes",
            )
            premises = tuple(int(x) for x in r["premises"].split())
            out.append(
                Fact(
                    int(r["id"]),
                    (g, int(r["tau_power"])),
                    v,
                    r["by"],
                    premises,
                    r["kind"],
                )
            )
    return out


def follows(ext: Ext, want: Verdict, got: Verdict | None) -> bool:
    """Is `got` the verdict `want`, or does it say more?"""
    if got is None:
        return False
    if want.status == "open":
        if got.status != "open":
            return got.status in ("dies", "survives")
        if want.pages in ("", "all"):
            return True
        return got.pages not in ("", "all") and set(
            got.pages.split(",")
        ) <= set(want.pages.split(","))
    if got.status != want.status:
        return False
    if want.status == "survives":
        return True
    known = ct.parse_differential(ext, want)
    if known is not None:
        return ct.parse_differential(ext, got) == known
    found = ct.parse_differential(ext, got)
    return got.detail == want.detail or (
        found is not None and want.detail == f"d_{found[0]}(x) is not zero"
    )


def list_named(facts: Iterable[Fact], rules: ct.Rules) -> None:
    """List every class that a fact names: the run lists the multiples of a free class as it needs them."""
    ext, hidden = rules.ext, ct.HiddenTau(rules, {}, 0)
    for f in facts:
        for term in (name(f.elt), *re.findall(TERM, f.verdict.detail)):
            text, _, power = term.partition("*tau^")
            g = ct.gen_of(text)
            if g in ext.weight:
                hidden.complete((*g[:2], ext.weight[g] - int(power or 0)))


class Replay:
    def __init__(
        self,
        facts: Sequence[Fact],
        rules: ct.Rules,
        max_stem: int,
        gone: ct.Gone,
        more: RuleM | None,
    ) -> None:
        self.facts, self.rules, self.ext = facts, rules, rules.ext
        self.max_stem, self.gone, self.more = max_stem, gone, more
        list_named(facts, rules)
        for m in more.complexes if more else ():
            if isinstance(m, Products):
                m.listed = {m.degree(f.elt) for f in facts}

    def world(self, f: Fact) -> tuple[dict[Elt, Verdict], dict[Elt, str]]:
        """What is known before f: its premises, a later one about the same class in the place of an earlier."""
        out: dict[Elt, Verdict] = {f.elt: OPEN}
        mortal = {}
        for p in f.premises:
            fact = self.facts[p - 1]
            if fact.kind == "mortal":
                mortal[fact.elt] = fact.verdict.detail
                out.setdefault(fact.elt, OPEN)
            else:
                out[fact.elt] = fact.verdict
        return out, mortal

    def conclusion(self, f: Fact) -> Verdict | None:
        ext, e = self.ext, f.elt
        out, mortal = self.world(f)
        if f.verdict.lasts:
            h = ct.HiddenTau(self.rules, out, self.max_stem)
            return f.verdict if e in h.known and h.lasts(h.known[e]) else None
        if f.rule == "D":
            ct.apply_targets(ext, out, self.max_stem)
        elif f.rule == "L":
            ct.apply_leibniz(ext, out, self.max_stem)
        elif f.rule == "tau":
            ct.apply_tau(ext, out)
        elif f.rule == "H":
            ct.HiddenTau(self.rules, out, self.max_stem).apply()
        elif f.rule == "C":
            ct.apply_classical(ext, out, self.gone)
        elif set(f.rule.removeprefix("E+")) <= set("FKMOP"):
            return self.by_values(e, out, mortal)
        elif f.rule == "E":
            return self.by_homotopy(f, out, mortal)
        else:
            ct.record_open_pages(self.rules, ext, out, self.max_stem)
        return out[e]

    def by_values(
        self, e: Elt, out: dict[Elt, Verdict], mortal: dict[Elt, str]
    ) -> Verdict | None:
        """The rules of `RuleM`. The factors of e must be there, though nothing be known about them."""
        rule = self.more
        assert rule is not None
        g, ext = e[0], self.ext
        for m in rule.complexes:
            for _, f in getattr(m, "factors", {}).values():
                w = ext.weight[g] - e[1] - f[2]
                for x in ext.elements((g[0] - f[0], g[1] - f[1], w)):
                    out.setdefault(x, OPEN)
        rule.mortal = mortal
        rule.know(out, self.max_stem)
        old = out[e]
        return (
            rule.name(e, old) if old.status == "dies" else rule.decide(e, old)
        )

    def by_homotopy(
        self, f: Fact, out: dict[Elt, Verdict], mortal: dict[Elt, str]
    ) -> Verdict | None:
        if f.kind == "verdict" and f.elt in mortal:  # the end of the run
            return f.verdict
        assert self.more is not None and self.more.homotopy is not None
        dead, cycles = self.more.homotopy.study(out, set(mortal))
        found = dead if f.kind == "mortal" else cycles
        return f.verdict if f.elt in found else None

    def check(self, f: Fact) -> str:
        """Empty if f follows."""
        if any(p >= f.id for p in f.premises):
            return "a premise that is not older"
        if f.verdict.status == "contradiction":
            return ""
        try:
            got = self.conclusion(f)
        except ArithmeticError as why:
            return f"from the premises alone: {why}"
        if follows(self.ext, f.verdict, got):
            return ""
        return f"wanted {f.verdict}, the premises give {got}"


def from_tables(
    facts: Sequence[Fact], again: Sequence[Fact]
) -> list[tuple[Fact, str]]:
    """The facts without premises that the tables do not give a second time."""
    found = {(f.elt, str(f.verdict)) for f in again if not f.premises}
    return [
        (f, "not in the tables")
        for f in facts
        if not f.premises and (f.elt, str(f.verdict)) not in found
    ]


REPLAY: list[Replay] = []


def one(n: int) -> tuple[int, str]:
    return n, REPLAY[0].check(REPLAY[0].facts[n - 1])


def main() -> None:
    ap = ct.arguments(RuleM)
    ap.description = (__doc__ or "").splitlines()[0]
    ap.add_argument("--facts", type=Path, required=True)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument(
        "--every", type=int, default=1, help="only each K-th fact with premises"
    )
    ap.add_argument("--show", type=int, default=40, help="failures to print")
    args = ap.parse_args()
    ext, co, maps, above = ct.read_inputs(args, True)
    gone = ct.read_gone(args.classical) if args.classical else {}
    more = ct.more_rules(RuleM, args, ext, co, maps, above)
    facts = read_facts(args.facts)
    wrong = from_tables(facts, ct.transport(ext, co, maps, args.max_stem).facts)
    REPLAY.append(
        Replay(facts, ct.Rules(ext, co, maps), args.max_stem, gone, more)
    )
    derived = [f.id for f in facts if f.premises][:: args.every]
    with multiprocessing.get_context("fork").Pool(args.jobs) as pool:
        for n, text in pool.imap_unordered(one, derived, chunksize=50):
            if text:
                wrong.append((facts[n - 1], text))
    print(f"{len(facts)} facts, {len(derived)} derived again from premises")
    print("by rule:", dict(Counter(facts[n - 1].rule for n in derived)))
    for f, text in sorted(wrong, key=lambda x: x[0].id)[: args.show]:
        print(f"fact {f.id}, {name(f.elt)}, rule {f.rule}: {text}")
    if wrong:
        print(dict(Counter(f.rule for f, _ in wrong)))
        sys.exit(f"{len(wrong)} facts do not follow")
    print("all of them follow")


if __name__ == "__main__":
    main()
