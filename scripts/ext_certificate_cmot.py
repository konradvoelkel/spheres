"""A certificate for Ext over the C-motivic Steenrod algebra, made from a save file of the program `cmot`.

`cmot` (https://github.com/konradvoelkel/sseq, `ext/examples/cmot.rs`) computes a resolution of F2[tau] and stores the
generators with their weights and the lifted differentials. This script reads such a file, computes a contraction for
it, and writes both as a Lean file of packed numbers. Lean trusts neither program: `BitCertificate.valid_of_check`
(`lean/AtlasOfSpheres/Theory/Steenrod/MotivicBitResolution.lean`) says that data which pass the check are a resolution.

The save file (little-endian): records `s, t, weight, number of blocks` (u32), each block `target, m, n` (u32) and m + n
indices of operations (u16, first those without a power of tau); `0xffffffff, t` after the last record of degree t, and
`0xffffffff, 0xffffffff` where a run was resumed, which voids the records of degrees that were not complete.

    uv run python scripts/ext_certificate_cmot.py SAVE_FILE 30 > lean/AtlasOfSpheres/Theory/Steenrod/MotivicBitData.lean
"""

from __future__ import annotations

import struct
import sys
import textwrap
from collections.abc import Callable
from functools import cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(1, str(Path(__file__).resolve().parent / "tables"))

from ext_certificate import PRIMES
from ext_certificate_motivic import contraction
from ext_motivic import WeightedResolution, weight

MARKER = 0xFFFFFFFF
Generator = tuple[int, int, list[tuple[int, tuple[int, ...]]]]


@cache
def operations(d: int) -> tuple[tuple[int, ...], ...]:
    """The Milnor basis in degree d, as exponents, in the order in which `cmot` numbers it."""
    if d == 0:
        return ((),)
    out = []
    for i in range(d.bit_length()):
        if 2 ** (i + 1) - 1 > d:
            break
        for old in operations(d - 2 ** (i + 1) + 1):
            if len(old) > i + 1:
                break
            new = [*old, *[0] * (i + 1 - len(old))]
            new[i] += 1
            out.append(tuple(new))
    return tuple(out)


def number(exponents: tuple[int, ...]) -> int:
    n = 1
    for p, e in zip(PRIMES, exponents, strict=False):
        n *= p**e
    return n


def read(data: bytes, top: int) -> list[list[Generator]]:
    """The generators of degree <= top by s: (t, weight, blocks), a block being a target and its operations."""
    at = 0

    def words(n: int) -> tuple[int, ...]:
        nonlocal at
        found = struct.unpack_from(f"<{n}I", data, at)
        at += 4 * n
        return found

    complete: list[tuple[int, Generator]] = []
    pending: list[tuple[int, Generator]] = []
    last = 0
    while at < len(data):
        s, t = words(2)
        if s == MARKER:
            if t == MARKER:
                pending = []
                continue
            last = t
            complete += [g for g in pending if g[1][0] <= t]
            pending = [g for g in pending if g[1][0] > t]
            continue
        w, blocks = words(2)
        found = []
        for _ in range(blocks):
            target, m, n = words(3)
            found.append((target, struct.unpack_from(f"<{m + n}H", data, at)))
            at += 2 * (m + n)
        pending.append((s, (t, w, found)))
    if last < top:
        raise ValueError(f"the file is complete to degree {last} only")
    out: list[list[Generator]] = [[] for _ in range(2 * top + 6)]
    for s, g in complete:
        if g[0] <= top:
            out[s].append(g)
    return out


def resolution(gens: list[list[Generator]], top: int) -> WeightedResolution:
    """The generators and differentials of `cmot` in the form of `ext_motivic.py`, which computes nothing here."""
    r = WeightedResolution(-1)
    r.top = top
    r.gens = [[(t, w) for t, w, _ in g] for g in gens]
    r.diff = [
        [
            [
                (j, number(operations(t - gens[s][j][0])[k]))
                for j, terms in blocks
                for k in terms
            ]
            for t, _, blocks in gens[s + 1]
        ]
        for s in range(len(gens) - 1)
    ] + [[]]
    return r


def exponents(n: int) -> tuple[int, int, int, int]:
    out = []
    for p in PRIMES[:4]:
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        out.append(e)
    a, b, c, d = out
    return a, b, c, d


def slot(n: int) -> int:
    _, b, c, d = exponents(n)
    return b + 11 * c + 55 * d


def monomials(k: int, t: int) -> list[int]:
    """In the order of `BitCheck.codes`."""
    if k == 0:
        return [1] if t == 0 else []
    w = 2 ** (5 - k) - 1
    p = PRIMES[4 - k]
    return [
        p**r * m for r in range(t // w + 1) for m in monomials(k - 1, t - r * w)
    ]


def lean(r: WeightedResolution) -> str:
    top = r.top
    length = max(s for s, g in enumerate(r.gens) if g) + 1
    mono = {u: monomials(4, u) for u in range(top + 1)}
    index: dict[tuple[int, int], dict[tuple[int, int], int]] = {}
    for s in range(length + 2):
        for t in range(top + 1):
            places = [
                (j, m)
                for j, (d, _) in enumerate(r.gens[s])
                if d <= t
                for m in mono[t - d]
            ]
            index[s, t] = {p: k for k, p in enumerate(places)}

    def table(entry: Callable[[int, int], int]) -> str:
        return (
            "["
            + ",\n".join(
                wrapped(
                    "["
                    + ", ".join(hexa(entry(s, t)) for t in range(top + 1))
                    + "]"
                )
                for s in range(length)
            )
            + "]"
        )

    def slots(s: int, t: int) -> int:
        return sum(
            (165 * j + slot(m)) << 16 * k for (j, m), k in index[s, t].items()
        )

    def weights(s: int, t: int) -> int:
        return sum(
            (r.gens[s][j][1] + weight(m)) << 8 * k
            for (j, m), k in index[s, t].items()
        )

    def rows(s: int, t: int) -> int:
        wide = len(index[s + 1, t])
        base = [(0, j, m) for j, m in index[s, t]]
        source = [(0, i, m) for i, m in index[s + 1, t]]
        out = 0
        for k, col in enumerate(r._columns(s, source, base)):
            for n in range(len(base)):
                if col >> n & 1:
                    out |= 1 << (wide * n + k)
        return out

    h = contraction(r)

    def contr(s: int, t: int) -> int:
        wide = len(index[s, t])
        return sum(
            1 << (wide * index[s + 1, t][q] + index[s, t][p])
            for q, places in h.get((s, t), {}).items()
            for p in places
        )

    def generator(s: int, j: int) -> str:
        t, w = r.gens[s][j]
        found = [
            f"({i}, {r.gens[s + 1][i][0] - t}, {slot(m)})"
            for i, terms in enumerate(r.diff[s])
            for k, m in terms
            if k == j
        ]
        return f"({t}, {w}, [{', '.join(found)}])"

    gens = (
        "["
        + ", ".join(
            "["
            + ", ".join(generator(s, j) for j in range(len(r.gens[s])))
            + "]"
            for s in range(length)
        )
        + "]"
    )
    monos = (
        "["
        + ", ".join(
            "[" + ", ".join(str(exponents(m)) for m in mono[u]) + "]"
            for u in range(top + 1)
        )
        + "]"
    )
    return HEADER.format(
        top=top,
        gens=wrapped(gens),
        monos=wrapped(monos),
        dims=table(lambda s, t: len(index[s, t])),
        slots=table(slots),
        weights=table(weights),
        rows=table(rows),
        contr=table(contr),
    )


def hexa(n: int) -> str:
    return str(n) if n < 10**6 else hex(n)


def wrapped(text: str) -> str:
    return "\n".join(
        textwrap.wrap(
            text,
            98,
            initial_indent="    ",
            subsequent_indent="      ",
            break_long_words=False,
            break_on_hyphens=False,
        )
    )


HEADER = """import AtlasOfSpheres.Theory.Steenrod.MotivicBitCheck

/-!
# A resolution of `𝔽₂[τ]` over the motivic Steenrod algebra up to degree {top}, computed by `cmot`

Generated by `scripts/ext_certificate_cmot.py` from a save file of the program `cmot`; do not edit. The
generators, their weights and the differentials are those of `cmot`, the contraction is computed by
the script. Nothing here is trusted: the theorems are in `MotivicBitExt.lean`, which checks it.
-/

set_option linter.style.longLine false
set_option maxRecDepth 100000

namespace AtlasOfSpheres

/-- The resolution of `cmot` for the degrees `≤ {top}`, with a contraction. -/
def cmotCertificate : BitCertificate where
  top := {top}
  gens :=
{gens}
  monos :=
{monos}
  dims :=
{dims}
  slots :=
{slots}
  weights :=
{weights}
  rows :=
{rows}
  contr :=
{contr}

end AtlasOfSpheres
"""


if __name__ == "__main__":
    save, degree = Path(sys.argv[1]).read_bytes(), int(sys.argv[2])
    sys.stdout.write(lean(resolution(read(save, degree), degree)))
