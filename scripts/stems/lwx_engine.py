"""The rules of `spectra_engine.py` on the classical tables of Lin, Wang and Xu for S, S/2, C eta and P = S^0 u_2 e^1 u_eta e^2.

    uv run python scripts/stems/lwx_engine.py TABLES --out DIR [--question 95|23] [--added] [--branches ...]

Used for one question, d_5 of h_1^2 g_3[2] in C eta and of h_0 h_2 g_3[1] in S/2, and its analogue in stem 23 as a control
(`research/stem-95-matric-bracket.md`). Their rows are inputs, not checked here. `--added` gives the facts the tables do not have (`ADDED`).
Every branch is a fork: assume one value, run the rules until nothing is new or they contradict each other, and print the facts behind that.
"""

from __future__ import annotations

import argparse
import gc
import os
import sys
import time
from collections import defaultdict
from pathlib import Path
from typing import Any

from lwx_complexes import NAMES, SEQUENCES, Complexes, read
from spectra_engine import INF, Deg, Engine, Map, Triangle, added, target

HIGH, STUDIED = 60, 142
FILE = {v: k for k, v in NAMES.items()}

# spectrum, stem, filtration, row of the basis (bits), what is said, from whom
ADDED: list[tuple[str, int, int, int, tuple[Any, ...], str]] = [
    ("S", 92, 4, 1, ("d", 5, 1), "IWX, Lemma 5.65: d_5(g_3) = h_6 d_0^2"),
    ("S", 95, 5, 2, ("permanent",), "ours, unrefereed: h_2 g_3"),
    ("S", 95, 9, 1, ("permanent",), "ours, unrefereed: h_1 x_{94,8}"),
    ("S", 96, 5, 1, ("permanent",), "ours, unrefereed: p h_6"),
    ("S", 96, 8, 1, ("permanent",), "ours, unrefereed: Delta_1 g_2"),
    (
        "C2",
        96,
        7,
        1,
        ("permanent",),
        "ours, unrefereed: 2 D = 0, the class over Delta h_1 h_3 h_6 in S/2",
    ),
    (
        "P",
        96,
        6,
        4,
        ("zero", 5),
        "ours, unrefereed: d_5(g_3 w) = 0, research/stem-95-matric-bracket.md section 2",
    ),
]


class Run:
    def __init__(self, folder: Path, last: int) -> None:
        self.last = last
        self.c = c = Complexes(folder, last, HIGH)
        self.engine = en = Engine()
        self.sp = {}
        for name in ("S", "C2", "Ceta", "P"):
            basis = c.basis[name]

            def dim(deg: Deg, basis: dict[Any, Any] = basis) -> int | None:
                if deg[0] < 0 or deg[1] < 0:
                    return 0
                return (
                    len(basis.get(deg[:2], ()))
                    if deg[0] <= last and deg[1] <= HIGH
                    else None
                )

            self.sp[name] = en.spectrum(name, dim)
        maps = {}
        for name, src, to, shift, _ in c.maps:
            columns = lambda deg, name=name: c.column(name, deg[:2])  # noqa: E731
            maps[name] = en.add(
                Map(name, self.sp[src], self.sp[to], (*shift, 0), columns)
            )
        for f, g, p in SEQUENCES:
            en.cofibres += Triangle(maps[f], maps[g], maps[p]).turned()
        # (spectrum, filtration and stem) -> rows (vector, level, value or None)
        self.rows: dict[str, list[tuple[Deg, int, int, int | None]]] = (
            defaultdict(list)
        )
        for name, file in FILE.items():
            for r in read(folder / f"{file}_AdamsE2_ss.csv"):
                deg = int(r["stem"]), int(r["s"]), 0
                if deg[0] > last or deg[1] > HIGH:
                    continue
                v = (
                    sum(1 << int(k) for k in r["base"].split(","))
                    if r["base"]
                    else 0
                )
                d = (
                    None
                    if r["diff"] == "[NULL]"
                    else sum(1 << int(k) for k in r["diff"].split(",") if k)
                )
                self.rows[name].append((deg, v, int(r["level"]), d))
        self.factors(maps)
        self.dropped: set[tuple[str, Deg, int]] = set()

    def factors(self, maps: dict[str, Map]) -> None:
        """Products by the generators of Ext of the sphere to stem 45 that their table calls permanent."""
        c, s = self.c, self.sp["S"]
        permanent = {
            (deg, v)
            for deg, v, level, _ in self.rows["S"]
            if level == 9000 or level < 5000
        }
        for g, (n, f) in enumerate(c.s.degrees):
            if (
                n > 45
                or (g,) not in c.s.index
                or ((n, f, 0), 1 << c.s.index[(g,)]) not in permanent
            ):
                continue
            for name, sp in self.sp.items():
                if name == "S" and g <= 1:
                    continue  # "two" and "eta" of the sequences

                def columns(
                    deg: Deg,
                    g: int = g,
                    name: str = name,
                    n: int = n,
                    f: int = f,
                ) -> list[int] | None:
                    if deg[0] + n > self.last or deg[1] + f > HIGH:
                        return None
                    basis = c.basis[name].get(deg[:2], ())
                    if name == "S":
                        return [
                            c.s.vector(c.s.ring.reduce(tuple(sorted((*m, g)))))
                            for m in basis
                        ]
                    m_ = c.m[name]
                    return [
                        m_.vector(m_.reduce(tuple(sorted((*m, g))), h))
                        for m, h in basis
                    ]

                by = s, (n, f, 0), 1 << c.s.index[(g,)]
                self.engine.add(
                    Map(
                        f"{c.s.names[g]}({n}) on {name}",
                        sp,
                        sp,
                        (n, f, 0),
                        columns,
                        by,
                    )
                )

    # ------------------------------------------------------------ inputs

    def tell(self) -> None:
        """Their rows. Told again whenever the rules are quiet, since a value is known only up to what is hit, and less is hit than was."""
        en = self.engine
        for name, rows in self.rows.items():
            sp = self.sp[name]
            for deg, v, level, d in rows:
                if (name, deg, v) in self.dropped:
                    continue
                if level < 5000:
                    en.begin("lwx", name, deg, v, f"hit by d{level}")
                    en.set_hit(sp, deg, v, level + 1)
                    en.set_life(sp, deg, v, INF)
                    continue
                if level == 9000:
                    en.begin("lwx", name, deg, v, "permanent")
                    en.set_life(sp, deg, v, INF)
                    continue
                r = 10000 - level
                if r < 2:
                    continue
                en.begin("lwx", name, deg, v, f"d{r}")
                en.set_life(sp, deg, v, r)
                if d is None or not d:
                    continue
                self.value(name, deg, v, r, d, "lwx")

    def value(
        self, name: str, deg: Deg, v: int, r: int, d: int, who: str
    ) -> None:
        """d_r(v) = d, up to what is hit before; d != 0."""
        en, sp = self.engine, self.sp[name]
        to = target(deg, r)
        if not sp.dim(to):
            return
        en.begin(who, name, deg, v, f"d{r}")
        en.set_hit(sp, to, d, r + 1)
        en.begin(who, name, deg, v, f"d{r}")
        en.set_end(sp, deg, v, r)
        en.begin(who, name, deg, v, f"d{r}")
        high = sp.high(to, r)
        if high != sp.full(to):
            en.set_cell(sp, deg, v, r, added(1 << d, high))

    def tell_added(self, upto: int) -> None:
        en = self.engine
        for name, n, f, v, what, why in ADDED:
            deg, sp = (n, f, 0), self.sp[name]
            if n > upto or not sp.dim(deg):
                continue
            en.begin("added", name, deg, v, why)
            if what[0] == "permanent":
                en.set_life(sp, deg, v, INF)
            elif what[0] == "zero":
                en.set_life(sp, deg, v, what[1] + 1)
            else:
                en.set_life(sp, deg, v, what[1])
                self.value(name, deg, v, what[1], what[2], "added")

    def lines(
        self, upto: int, low: int = 0
    ) -> dict[tuple[str, int, int], list[Deg]]:
        out: dict[tuple[str, int, int], list[Deg]] = {}
        for name in self.sp:
            for n, f in sorted(self.c.basis[name]):
                if low <= n <= upto and f <= HIGH:
                    out.setdefault((name, n, 0), []).append((n, f, 0))
        return out

    # ------------------------------------------------------------ report

    def word(self, name: str, deg: Deg, v: int) -> str:
        basis = self.c.basis[name].get(deg[:2], ())
        return (
            " + ".join(
                self.c.s.name(m) for k, m in enumerate(basis) if v >> k & 1
            )
            or "0"
        )

    def fact(self, k: int) -> str:
        f = self.engine.facts[k - 1]
        what = f"{f.spectrum} ({f.deg[0]},{f.deg[1]}) {self.word(f.spectrum, f.deg, f.x)}"
        if f.kind == "life":
            says = (
                "is a permanent cycle"
                if f.page == INF
                else f"survives to E{f.page}"
            )
        elif f.kind == "end":
            says = f"is gone after E{f.page}"
        elif f.kind == "hit":
            says = f"is hit by E{f.page}"
        else:
            to = target(f.deg, f.page)
            values = [
                self.word(f.spectrum, to, v)
                for v in range(f.value.bit_length())
                if f.value >> v & 1
            ]
            says = f"d{f.page} in {{{', '.join(values[:6])}{', ...' if len(values) > 6 else ''}}}"
            if f.kind == "may":
                what = f"{f.spectrum} ({f.deg[0]},{f.deg[1]})"
                says = f"B{f.page} within {len(values)} elements"
        args = " ".join(str(a) for a in f.args)
        return f"  [{k}] {what}: {says}  <- {f.rule} {args[:110]} {list(f.premises)}"

    def chain(self, start: tuple[int, ...]) -> list[int]:
        seen: set[int] = set()
        todo = list(start)
        while todo:
            k = todo.pop()
            if k not in seen:
                seen.add(k)
                todo.extend(self.engine.facts[k - 1].premises)
        return sorted(seen)

    def state(self, name: str, n: int, f: int, v: int) -> str:
        sp, deg = self.sp[name], (n, f, 0)
        s = sp.state(deg, v)
        out = f"{name} ({n},{f}) {self.word(name, deg, v)}: "
        if s.life == INF:
            return out + "permanent"
        out += f"survives to E{s.life}" + (
            f", gone after E{s.end}" if s.end < INF else ""
        )
        for r in sorted(s.cells):
            if (
                s.life <= r <= s.end
                and s.cells[r][0] != sp.full(target(deg, r))
                and r < s.life + 3
            ):
                to = target(deg, r)
                out += f"; d{r} in " + str(
                    [
                        self.word(name, to, x)
                        for x in range(1 << (sp.dim(to) or 0))
                        if s.cells[r][0] >> x & 1
                    ]
                )
        return out

    def run(self, lines: dict[Any, Any]) -> None:
        self.engine.run(lines)


# the question: spectrum, stem, filtration, vector, page, the value that is not 0
QUESTION = {
    "95": {"Ceta": (96, 6, 1, 5, 2), "C2": (96, 6, 1, 5, 4)},
    "23": {"C2": (24, 6, 1, 3, 1)},
}
# the control: what their tables say about the value asked for
CONTROL = [("C2", (24, 6, 0), 1), ("C2", (23, 9, 0), 1)]


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("tables", type=Path)
    ap.add_argument("--question", choices=("95", "23"), default="95")
    ap.add_argument("--added", action="store_true")
    ap.add_argument("--upto", type=int, default=0, help="the last stem studied")
    ap.add_argument(
        "--from",
        dest="low",
        type=int,
        default=0,
        help="the first stem studied; their rows are told for all stems",
    )
    ap.add_argument(
        "--why",
        action="store_true",
        help="the facts behind what the base says about the class asked about",
    )
    ap.add_argument(
        "--branches",
        default="",
        help="e.g. Ceta=x;C2=x,Ceta=x;C2=0 - x: the value asked about, 0: that d_r vanishes",
    )
    args = ap.parse_args()
    t0 = time.time()
    upto = args.upto or (STUDIED if args.question == "95" else 40)
    run = Run(args.tables, upto + 2)
    en = run.engine
    if args.question == "23":
        run.dropped = set(CONTROL)
    en.outside.append(run.tell)
    run.tell()
    if args.added:
        run.tell_added(upto)
    lines = run.lines(upto, args.low)
    run.run(lines)
    print(
        f"base: {len(en.facts)} facts, {len(en.disputes)} contradictions, {time.time() - t0:.0f} s",
        flush=True,
    )
    for d in en.disputes[:3]:
        print(
            "contradiction in the base:",
            d.spectrum,
            d.deg,
            run.word(d.spectrum, d.deg, d.x),
            d.text,
        )
        for k in run.chain(d.premises)[-40:]:
            print(run.fact(k))
    q = QUESTION[args.question]
    for name, (n, f, v, _, _) in q.items():
        print("base  ", run.state(name, n, f, v))
        s = run.sp[name].state((n, f, 0), v)
        if args.why and s.end < INF:
            for k in run.chain((s.end_id, *(c[1] for c in s.cells.values())))[
                -60:
            ]:
                print(run.fact(k))
    for branch in filter(None, args.branches.split(";")):
        explore(run, lines, q, branch)


def explore(
    run: Run, lines: dict[Any, Any], q: dict[Any, Any], branch: str
) -> None:
    """In a fork: assume the values of `branch`, run, report."""
    en = run.engine
    sys.stdout.flush()
    if os.fork() == 0:
        gc.disable()
        t, n0 = time.time(), len(en.facts)
        for part in branch.split(","):
            name, _, value = part.partition("=")
            n, f, v, r, d = q[name]
            deg, sp = (n, f, 0), run.sp[name]
            en.begin("assume", name, deg, v, part)
            if value == "0":
                en.set_life(sp, deg, v, r + 1)
            else:
                en.set_life(sp, deg, v, r)
                run.value(name, deg, v, r, d, "assume")
        if not en.disputes:
            run.run(lines)
        print(
            f"\nassume {branch}: {len(en.disputes)} contradictions, {len(en.facts) - n0} new facts, {time.time() - t:.0f} s"
        )
        for name, (n, f, v, _, _) in q.items():
            print("      ", run.state(name, n, f, v))
        for d in en.disputes[:2]:
            print(
                "contradiction:",
                d.spectrum,
                d.deg,
                run.word(d.spectrum, d.deg, d.x),
                "--",
                d.text,
            )
            chain = run.chain(d.premises)
            print(
                " uses the assumption:",
                any(en.facts[k - 1].rule == "assume" for k in chain),
                "chain",
                len(chain),
            )
            for k in chain:
                print(run.fact(k))
        sys.stdout.flush()
        os._exit(0)
    os.wait()


if __name__ == "__main__":
    main()
