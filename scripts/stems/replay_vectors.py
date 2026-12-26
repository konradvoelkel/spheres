"""Check the proof trees of a ledger with verdicts on sums: every fact is derived again from its premises, and from nothing else.

    uv run python scripts/stems/replay_vectors.py --facts DIR/facts.csv [the options of the run that wrote it] [--jobs N] [--every K]

As `replay_proofs.py`, for the output of `vector_verdicts.py`. A fact of the kind `sum:...` is about that sum. The first fact on a sum
follows if the relation between the values of its summands comes out again; the later ones if `VectorRule.decide_sum` gives them again.
"""

from __future__ import annotations

import multiprocessing
import re
import sys
from collections import Counter
from pathlib import Path
from typing import Any

import cofibre_transport as ct
import replay_proofs as rp
from cofibre_transport import Elt, Trideg, Verdict
from complex_transport import RuleM, span
from proof_trace import Fact, name
from vector_verdicts import Sum, VectorRule, clear, reduced


class Replay(rp.Replay):
    more: VectorRule

    def vector(self, f: Fact) -> tuple[Trideg, int]:
        """The sum that a fact is about."""
        deg = self.more.degree(f.elt)
        names = {name(e): b for b, e in enumerate(self.more.sphere.basis(deg))}
        text = f.kind.removeprefix("sum:")
        # `70.14.1*tau^1+70.14.2`
        return deg, sum(1 << names[x] for x in text.split("+"))

    def world(self, f: Fact) -> tuple[dict[Elt, Verdict], dict[Elt, str]]:
        plain = [
            p
            for p in f.premises
            if not self.facts[p - 1].kind.startswith("sum:")
        ]
        out, mortal = super().world(
            Fact(f.id, f.elt, f.verdict, f.rule, tuple(plain), f.kind)
        )
        sums: dict[tuple[Trideg, int], Sum] = {}
        for p in f.premises:
            fact = self.facts[p - 1]
            if fact.kind.startswith("sum:"):
                deg, v = self.vector(fact)
                sums[deg, v] = self.as_sum(deg, v, fact)
        self.more.sphere.sums = {}
        for (deg, _), s in sums.items():
            self.more.sphere.sums.setdefault(deg, []).append(s)
            for e in self.more.sphere.basis(deg):
                out.setdefault(e, rp.OPEN)
        return out, mortal

    def as_sum(self, deg: Trideg, v: int, fact: Fact) -> Sum:
        verdict = fact.verdict
        found = (
            ct.parse_differential(self.ext, verdict)
            if verdict.status == "dies"
            else None
        )
        must = verdict.detail if "is not zero" in verdict.detail else ""
        known = (found[0], found[2]) if found else None
        return Sum(deg, v, verdict, 0, must, frozenset({fact.id}), known)

    def conclusion(self, f: Fact) -> Verdict | None:
        if not f.kind.startswith("sum:"):
            return super().conclusion(f)
        out, _ = self.world(f)
        deg, v = self.vector(f)
        rule = self.more
        sphere = rule.sphere
        for e in sphere.basis(deg):
            out.setdefault(e, rp.OPEN)
        for m in rule.complexes:
            for _, a in getattr(m, "factors", {}).values():
                low = deg[0] - a[0], deg[1] - a[1], deg[2] - a[2]
                for x in self.ext.elements(low):
                    out.setdefault(x, rp.OPEN)
        rule.mortal = {}
        rule.know(out, self.max_stem)
        here = sphere.sums.get(deg, [])
        s = next((s for s in here if s.v == v), None)
        if s is None:
            before = {t.v for t in here}
            rule.find(out, deg)
            new = [t for t in sphere.sums[deg] if t.v not in before]
            if clear(reduced(span(t.v for t in new)), v):
                return None
            # a relation of its page, and the pages after it
            return max((t.verdict for t in new), key=lambda x: len(x.pages))
        got = rule.decide_sum(s)
        return None if got is None else got.verdict


REPLAY: list[Replay] = []


def one(n: int) -> tuple[int, str]:
    return n, REPLAY[0].check(REPLAY[0].facts[n - 1])


def main() -> None:
    ap = ct.arguments(RuleM)
    ap.description = (__doc__ or "").splitlines()[0]
    ap.add_argument("--facts", type=Path, required=True)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--every", type=int, default=1)
    ap.add_argument("--show", type=int, default=40)
    args = ap.parse_args()
    ext, co, maps, above = ct.read_inputs(args, True)
    gone = ct.read_gone(args.classical) if args.classical else {}

    def rule(*inputs: Any) -> VectorRule:
        return VectorRule(*inputs, gone=gone)

    more = ct.more_rules(rule, args, ext, co, maps, above)
    facts = rp.read_facts(args.facts)
    wrong = rp.from_tables(
        facts, ct.transport(ext, co, maps, args.max_stem).facts
    )
    replay = Replay(facts, ct.Rules(ext, co, maps), args.max_stem, gone, more)
    for f in facts:
        if f.kind.startswith("sum:"):
            for x in re.split(r"\+", f.kind.removeprefix("sum:")):
                g, _, power = x.partition("*tau^")
                gen = ct.gen_of(g)
                w = ext.weight[gen] - int(power or 0)
                more.sphere.basis((*gen[:2], w))
    REPLAY.append(replay)
    derived = [f.id for f in facts if f.premises][:: args.every]
    with multiprocessing.get_context("fork").Pool(args.jobs) as pool:
        for n, text in pool.imap_unordered(one, derived, chunksize=50):
            if text:
                wrong.append((facts[n - 1], text))
    print(f"{len(facts)} facts, {len(derived)} derived again from premises")
    kinds = Counter(facts[n - 1].kind.startswith("sum:") for n in derived)
    print(f"{kinds[True]} of them on sums")
    for f, text in sorted(wrong, key=lambda x: x[0].id)[: args.show]:
        print(f"fact {f.id}, {name(f.elt)} {f.kind}, rule {f.rule}: {text}")
    if wrong:
        sys.exit(f"{len(wrong)} facts do not follow")
    print("all of them follow")


if __name__ == "__main__":
    main()
