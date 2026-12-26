"""Conditional theorems on the 2-primary stable stems with complete rows, from the tables of Lin, Wang and Xu (Zenodo 14875701).

    uv run python scripts/conditional_stems.py FOLDER [--write]

FOLDER holds S0_AdamsE2_ss.csv, C2_AdamsE2_ss.csv and cofseq_S0__C2__S0.csv. Writes lean/AtlasOfSpheres/Theory/Conditional/CompleteStems.lean, or
without --write compares it. The theorems have the rows as hypotheses; nothing here proves a stem (research/conditional-stems.md, section 11).

How the rows are read (arXiv 2412.10876v2, Notations 3.5 and 3.6): level 9000 is a permanent cycle that is not hit, a level r below 5000 a class that
is hit by d_r, a level 10000 - r one that supports a d_r; `[NULL]` is an open target or source. In the cofibre sequence, column iC = 0 is S -> S/2 and iC = 2
the multiplication by 2, and a level 10000 - j is a class whose image has the filtration raised by j.

A stem is complete if
- no differential in it or into it is open;
- each permanent class has a row for S -> S/2 with a named target, or is the named target of a multiplication by 2, by number;
- the targets in S/2 are independent modulo the classes that are hit there, are permanent, and no open differential of S/2 can reach them;
- where one multiplication by 2 ends in the filtration in which the next begins, both rows name the same class there."""

import argparse
import csv
import io
import itertools
import sys
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "lean/AtlasOfSpheres/Theory/Conditional/CompleteStems.lean"
LAST = 126  # the last stem that is looked at
ELSEWHERE = {110}  # TwoPrimary110.lean, with one more hypothesis
PERMANENT = 9000


@dataclass(frozen=True)
class Line:
    s: int
    base: frozenset[str]
    diff: frozenset[str] | None  # None: open
    level: int

    @property
    def jump(self) -> int:
        return 10000 - self.level


@dataclass(frozen=True)
class Stem:
    n: int
    rows: list[Line]
    image: list[tuple[int, int]]
    doubles: list[tuple[int, int]]

    @property
    def chains(self) -> list[tuple[list[int], int]]:
        """The classes in chains of linked doubles, one for each row for i, with the target of that row."""
        linked: list[list[int]] = []
        for k, (s, j) in enumerate(self.doubles):
            if k and s == sum(self.doubles[k - 1]):
                linked[-1].append(s + j)
            else:
                linked.append([s, s + j])
        out = []
        for s, j in self.image:
            at = next((c for c in linked if c[0] == s), None)
            if at:
                linked.remove(at)
            out.append((at or [s], s + j))
        assert not linked, f"stem {self.n}: a chain without a row for i"
        return out

    @property
    def places(self) -> list[tuple[int, int]]:
        """For each double the number of its chain and its place in it."""
        free = {
            (c, p): (a, b - a)
            for c, (chain, _) in enumerate(self.chains)
            for p, (a, b) in enumerate(itertools.pairwise(chain))
        }
        out: list[tuple[int, int]] = []
        for k, d in enumerate(self.doubles):
            at = next((x for x in free if free[x] == d), None)
            if k and d[0] == sum(self.doubles[k - 1]):
                at = (out[-1][0], out[-1][1] + 1)
            assert at and free.pop(at) == d
            out.append(at)
        return out

    @property
    def is_tower(self) -> bool:
        return all(
            b[0] == sum(a) and b[1] == 1
            for a, b in itertools.pairwise(self.doubles)
        )


def read(path: Path) -> list[dict[str, str]]:
    raw = path.read_bytes()
    text = raw.decode(
        "utf-16" if raw[:2] in (b"\xff\xfe", b"\xfe\xff") else "utf-8-sig"
    )
    return list(csv.DictReader(io.StringIO(text)))


def by_stem(rows: list[dict[str, str]]) -> dict[int, list[Line]]:
    out: dict[int, list[Line]] = defaultdict(list)
    for r in rows:
        diff = (
            None if r["diff"] == "[NULL]" else frozenset(r["diff"].split(","))
        )
        out[int(r["stem"])].append(
            Line(
                int(r["s"]),
                frozenset(r["base"].split(",")),
                diff,
                int(r["level"]),
            )
        )
    return out


def rank(vectors: list[frozenset[str]]) -> int:
    pivots: list[tuple[str, set[str]]] = []
    for v in vectors:
        w = set(v)
        for p, b in pivots:
            if p in w:
                w ^= b
        if w:
            pivots.append((min(w), w))
    return len(pivots)


def is_open(x: Line) -> bool:
    """An open differential out of the class."""
    return x.diff is None and x.level > 5000 and x.level != PERMANENT


class Data:
    def __init__(self, folder: Path) -> None:
        self.sphere = by_stem(read(folder / "S0_AdamsE2_ss.csv"))
        self.moore = by_stem(read(folder / "C2_AdamsE2_ss.csv"))
        cof = read(folder / "cofseq_S0__C2__S0.csv")
        self.i = by_stem([r for r in cof if r["iC"] == "0"])
        self.two = by_stem([r for r in cof if r["iC"] == "2"])

    def stem(self, n: int) -> Stem | str:
        """The stem, or the first reason why it is not complete."""
        rows = self.sphere[n]
        if any(x.diff is None and x.level != PERMANENT for x in rows):
            return "an open differential in the stem"
        if any(is_open(x) for x in self.sphere[n + 1]):
            return "an open differential into the stem"
        image = sorted(
            (x for x in self.i[n] if x.level > 5000), key=lambda x: x.s
        )
        doubles = sorted(
            (x for x in self.two[n] if x.level > 5000), key=lambda x: x.s
        )
        if any(x.diff is None for x in image):
            return "an open target of S -> S/2"
        if any(x.diff is None for x in doubles):
            return "an open target of a multiplication by 2"
        if len(image) + len(doubles) != sum(x.level == PERMANENT for x in rows):
            return "a class without a row"
        for t in {x.s + x.jump for x in image}:
            there = [x for x in self.moore[n] if x.s == t]
            hit = [x.base for x in there if x.level < 5000]
            permanent = [x.base for x in there if x.level == PERMANENT]
            targets = [
                x.diff or frozenset() for x in image if x.s + x.jump == t
            ]
            if rank(hit + targets) != rank(hit) + len(targets):
                return "a target in S/2 that is hit"
            if rank(hit + permanent + targets) != rank(hit + permanent):
                return "a target in S/2 that is not permanent"
            if any(is_open(x) and x.s + x.jump <= t for x in self.moore[n + 1]):
                return "a target in S/2 that an open differential can hit"
        for k, x in enumerate(doubles):
            hit = [
                y.base for y in rows if y.s == x.s + x.jump and y.level < 5000
            ]
            target = x.diff or frozenset()
            if rank([*hit, target]) == rank(hit):
                return "a double that is hit"
            nxt = doubles[k + 1] if k + 1 < len(doubles) else None
            if (
                nxt
                and nxt.s == x.s + x.jump
                and rank([*hit, target ^ nxt.base]) != rank(hit)
            ):
                return "two doubles that name different classes"
        return Stem(
            n,
            rows,
            [(x.s, x.jump) for x in image],
            [(x.s, x.jump) for x in doubles],
        )


def fate(x: Line) -> str:
    if x.level == PERMANENT:
        return ".permanent"
    return f".hit {x.level}" if x.level < 5000 else f".supports {x.jump}"


def wrap(head: str, items: list[str], tail: str) -> str:
    """A list in lines of at most 100 characters."""
    lines, line = [], head + "["
    for k, item in enumerate(items):
        piece = item + (", " if k + 1 < len(items) else "")
        if len(line) + len(piece.rstrip()) > 97:
            lines.append(line.rstrip())
            line = "    "
        line += piece
    return "\n".join([*lines, line + "]" + tail])


def pairs(x: list[tuple[int, int]]) -> list[str]:
    return [f"({a}, {b})" for a, b in x]


def group_text(r: int, h: int) -> str:
    """The group (Z/2)^r + Z/2^(h+1), or (Z/2)^r if h = 0."""
    return f"(Fin {r} → ZMod 2)" + (f" × ZMod {2 ** (h + 1)}" if h else "")


def lean(x: Stem) -> str:
    n, h, m = x.n, len(x.doubles), len(x.image)
    chains = ["([" + ", ".join(map(str, c)) + f"], {t})" for c, t in x.chains]
    out = [
        f"/-- The rows of the stem $`{n}`: Adams spectral sequence, $`S \\to S/2`, doubles. -/",
        f"def stem{n} : StemTable where",
        f"  stem := {n}",
        wrap("  rows := ", [f"({r.s}, {fate(r)})" for r in x.rows], ""),
        wrap("  image := ", pairs(x.image), ""),
        wrap("  doubles := ", pairs(x.doubles), ""),
        "",
        f"lemma fits_stem{n} : stem{n}.Fits := by decide +kernel",
        "",
        f"/-- The hypotheses on the stem $`{n}` do not contradict each other. -/",
        f"theorem exists_model_stem{n} :",
        f"    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (stem{n}.MapHypotheses G) :=",
        "  ⟨_, _, StemTable.exists_map_model",
        wrap("    (cs := ", chains, ")"),
        wrap("    (pl := ", pairs(x.places), ")"),
        f"    fits_stem{n} (by decide +kernel) (by decide +kernel)⟩",
        "",
    ]
    hyp = f"(H : stem{n}.MapHypotheses (TwoPrimaryStem {n})) :"
    if not h:
        out += [
            f"/-- *Conditional*: the 2-primary stem $`{n}`, if the rows hold. -/",
            f"theorem twoPrimary_stem{n} {hyp}",
            f"    Nonempty (TwoPrimaryStem {n} ≃+ {group_text(m, 0)}) :=",
            f"  StemTable.nonempty_addEquiv_of_nil_of_map fits_stem{n} rfl H",
        ]
    elif x.is_tower:
        out += [
            f"/-- *Conditional*: the 2-primary stem $`{n}`, if the rows hold. -/",
            f"theorem twoPrimary_stem{n} {hyp}",
            f"    Nonempty (TwoPrimaryStem {n} ≃+ {group_text(m - 1, h)}) :=",
            f"  StemTable.nonempty_addEquiv_of_isTower_of_map fits_stem{n} (by decide) (by decide) rfl H",
        ]
    else:
        out += [
            f"/-- *Conditional*: the order of the 2-primary stem $`{n}` and a bound for the multiples of",
            "$`2`, if the rows hold. The doubles form more than one tower, and the reader does not",
            "decide between the groups that are left. -/",
            f"theorem card_twoPrimary_stem{n} {hyp}",
            f"    Nat.card (TwoPrimaryStem {n}) = 2 ^ {m + h} ∧",
            f"      Nat.card (multiples (TwoPrimaryStem {n}) 2) ≤ 2 ^ {h} :=",
            f"  ⟨StemTable.card_eq_of_map fits_stem{n} H,",
            f"    StemTable.card_multiples_le_of_map fits_stem{n} H⟩",
        ]
    return "\n".join(out)


HEAD = """import AtlasOfSpheres.Theory.Conditional.MapModel

/-!
# Conditional: the 2-primary stems with complete rows

*Generated by `scripts/conditional_stems.py`; do not edit.*

*Conditional.* Every theorem here on a stable stem has the hypothesis `StemTable.MapHypotheses`: a
map of converging spectral sequences for $`S \\to S/2`, and the rows of the tables of Lin, Wang and
Xu for the stem. How a row of jump $`0` for this map is read in homotopy is proved
(`MapOfStems.lean`); the multiplications by $`2` and the rows with a jump are hypotheses about
homotopy. The hypotheses are not proved in Lean. So nothing here proves a stem, and no statement of
the atlas uses this file. The groups are known from other sources; the file shows that our reading
of the rows gives them.

A stem is here if its rows are complete; the program says what that means. For each stem $`n`:

* `stem‹n›`: the rows.
* `twoPrimary_stem‹n›`: the group, if the multiplications by $`2` form one tower or there are none
  (@TOWERS@ stems).
* `card_twoPrimary_stem‹n›`: only the order and a bound, in the other stems
  (@OTHERS@). There the reader does not decide between several groups.
* `exists_model_stem‹n›`: the hypotheses do not contradict each other.

The stem 110 is in `TwoPrimary110.lean`, with one more hypothesis.

## References

* W. Lin, G. Wang, Z. Xu, _Machine proofs for Adams differentials and extension problems_,
  arXiv 2412.10876v2, Notations 3.5 and 3.6; their tables, Zenodo 14875701: `S0_AdamsE2_ss.csv`,
  `C2_AdamsE2_ss.csv`, `cofseq_S0__C2__S0.csv`.
-/

namespace AtlasOfSpheres.Conditional

open TauCeti

"""


def file(stems: list[Stem]) -> str:
    others = [str(x.n) for x in stems if not x.is_tower]
    head = HEAD.replace("@TOWERS@", str(len(stems) - len(others)))
    head = head.replace("@OTHERS@", ", ".join(others))
    return (
        head
        + "\n\n".join(lean(x) for x in stems)
        + "\n\nend AtlasOfSpheres.Conditional\n"
    )


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("folder", type=Path)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    data = Data(args.folder)
    found = {n: data.stem(n) for n in range(1, LAST + 1)}
    stems = [
        x
        for n, x in found.items()
        if isinstance(x, Stem) and n not in ELSEWHERE
    ]
    print(
        f"{len(stems)} stems, {sum(x.is_tower for x in stems)} with at most one tower"
    )
    for why, count in Counter(
        x for x in found.values() if isinstance(x, str)
    ).items():
        print(f"{count:3} not complete: {why}")
    text = file(stems)
    if args.write:
        OUT.write_text(text, encoding="utf-8")
        return 0
    same = OUT.read_text(encoding="utf-8") == text
    print("the file is up to date" if same else f"{OUT.name} is out of date")
    return 0 if same else 1


if __name__ == "__main__":
    sys.exit(main())
