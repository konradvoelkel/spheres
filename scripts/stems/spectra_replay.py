"""Replay of the facts of `spectra_tables.py`: does each follow from its premises alone?

    uv run python scripts/stems/spectra_replay.py --facts OUT/facts.csv [--jobs 4] [the other arguments as for the run]

For each fact the engine forgets everything, is told the premises of this fact and nothing else, and tries its rule once at the place
that the fact names. The fact is confirmed if the engine now knows at least as much. The tables are inputs and are read again; a premise that a
rule used and did not list is found, a mistake in a rule or in a table is not.
"""

from __future__ import annotations

import csv
import json
import multiprocessing
import sys
from collections import Counter
from collections.abc import Sequence
from pathlib import Path

from spectra_engine import INF, Deg, Engine, Fact, State
from spectra_tables import Data, arguments


def read_facts(path: Path) -> list[Fact]:
    def tuples(x: object) -> object:
        return tuple(map(tuples, x)) if isinstance(x, list) else x

    out = []
    with path.open() as fh:
        for r in csv.DictReader(fh):
            deg = int(r["stem"]), int(r["filtration"]), int(r["weight"])
            out.append(
                Fact(
                    int(r["id"]),
                    r["kind"],
                    r["spectrum"],
                    deg,
                    int(r["vector"]),
                    int(r["page"]),
                    int(r["value"], 16),
                    r["rule"],
                    tuple(tuples(x) for x in json.loads(r["args"])),
                    tuple(map(int, r["premises"].split())),
                )
            )
    return out


class Replay:
    def __init__(self, engine: Engine, facts: Sequence[Fact]) -> None:
        self.engine, self.facts = engine, facts
        engine.on = False

    def forget(self) -> None:
        en = self.engine
        en.facts.clear()
        en.disputes.clear()
        for sp in en.spectra.values():
            for known in (sp.states, sp.hits, sp.spans, sp.highs, sp.exact):
                known.clear()
            sp.version.clear()

    def tell(self, f: Fact) -> None:
        sp = self.engine.spectra[f.spectrum]
        if f.kind == "hit":
            sp.hits[f.deg].append((f.x, f.page, f.id))
            return
        if f.kind == "may":
            old = sp.highs.get((f.deg, f.page))
            value = f.value & old[0] if old else f.value
            sp.highs[f.deg, f.page] = value, f.id, 0
            return
        if f.kind == "exact":
            sp.exact.setdefault((f.deg, f.x), {})[f.page] = f.value, f.id
            return
        s = sp.states.setdefault((f.deg, f.x), State())
        if f.kind == "life" and f.page > s.life:
            s.life, s.life_id = f.page, f.id
        elif f.kind == "end" and f.page < s.end:
            s.end, s.end_id = f.page, f.id
        elif f.kind == "cell":
            old_cell = s.cells.get(f.page)
            value = f.value & old_cell[0] if old_cell else f.value
            s.cells[f.page] = value, f.id

    def run(self, f: Fact) -> None:
        en, args = self.engine, f.args
        if f.rule in ("pull", "push"):
            name, deg, x = args
            getattr(en, f.rule)(en.map_named(name), deg, x)  # type: ignore[arg-type]
        elif f.rule == "triangle":
            name, deg, x = args
            for t in en.triangles:
                if t.f.name == name:
                    en.triangle(t, deg, x)  # type: ignore[arg-type]
        elif f.rule == "leibniz":
            name, deg, x = args
            for t in en.cofibres:
                if t.f.name == name:
                    en.leibniz(t, deg, x)  # type: ignore[arg-type]
        elif f.rule == "product":
            en.product(*args)  # type: ignore[arg-type]
        elif f.rule == "outside":
            for argument in en.outside:
                argument()
        elif f.rule == "pairing":
            en.pairing(*args)  # type: ignore[arg-type]
        else:
            sp = en.spectra[str(args[0])]
            if f.rule == "may":
                sp.highs.pop((args[1], args[2]), None)  # type: ignore[arg-type]
                sp.high(args[1], args[2])  # type: ignore[arg-type]
            elif f.rule == "target":
                en.cycles(sp, *args[1:])  # type: ignore[arg-type]
                en.target_rule(sp, *args[1:])  # type: ignore[arg-type]
            else:
                getattr(en, f.rule)(sp, *args[1:])

    def known(self, f: Fact) -> bool:
        """Does the engine know f, or more?"""
        sp, deg = self.engine.spectra[f.spectrum], f.deg
        if f.kind == "hit":
            return f.x in sp.low(deg, f.page)
        if f.kind == "may":
            return not sp.high(deg, f.page) & ~f.value
        if f.kind == "exact":
            return sp.exact.get((deg, f.x), {}).get(f.page, (-1,))[0] == f.value
        s = sp.state(deg, f.x)
        if f.kind == "life":
            return s.life >= f.page
        if f.kind == "end":
            return s.end <= f.page
        return s.end < f.page or not (
            s.cells[f.page][0] & ~f.value if f.page in s.cells else 1
        )

    def check(self, f: Fact) -> str:
        if any(p >= f.id for p in f.premises):
            return "a premise is not older"
        self.forget()
        old = None
        for p in f.premises:
            if f.kind == "may" and self.same_place(self.facts[p - 1], f):
                old = self.facts[p - 1]
                continue
            self.tell(self.facts[p - 1])
        if f.kind != "may" and self.known(f):
            return "already among the premises"
        self.run(f)
        if old is not None:  # a set found earlier for the same group
            sp = self.engine.spectra[f.spectrum]
            both = sp.high(f.deg, f.page) & old.value
            return "" if not both & ~f.value else "does not follow"
        return "" if self.known(f) else "does not follow"

    @staticmethod
    def same_place(a: Fact, b: Fact) -> bool:
        return (a.kind, a.spectrum, a.deg, a.page) == (
            b.kind,
            b.spectrum,
            b.deg,
            b.page,
        )


REPLAY: list[Replay] = []


def part(start_step: tuple[int, int]) -> tuple[Counter[str], list[str]]:
    start, step = start_step
    count, wrong = Counter[str](), []
    replay = REPLAY[0]
    for f in replay.facts[start::step]:
        found = replay.check(f)
        count[f.rule] += 1
        if found:
            wrong.append(f"{f}: {found}")
    return count, wrong


def main() -> None:
    ap = arguments()
    ap.add_argument("--facts", type=Path, required=True)
    ap.add_argument("--jobs", type=int, default=1)
    args = ap.parse_args()
    facts = read_facts(args.facts)
    REPLAY.append(Replay(Data(args).engine, facts))
    parts = [(k, args.jobs) for k in range(args.jobs)]
    with multiprocessing.get_context("fork").Pool(args.jobs) as pool:
        results = pool.map(part, parts)
    count = sum((c for c, _ in results), Counter[str]())
    wrong = [w for _, ws in results for w in ws]
    print(f"{len(facts)} facts, derived again by rule: {dict(count)}")
    print("all of them follow" if not wrong else f"{len(wrong)} do not follow")
    for w in wrong[:20]:
        print(w[:300])
    if wrong:
        sys.exit(1)


__all__ = ["INF", "Deg", "Replay", "read_facts"]

if __name__ == "__main__":
    main()
