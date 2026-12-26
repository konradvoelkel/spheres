"""A certificate for Ext over the C-motivic Steenrod algebra: a resolution of F2[tau] with a weighted contraction.

The data are those of `ext_certificate.py` (generators with degrees, differentials as lists of terms (j, S) with S the
Milnor basis element dual to a monomial, a contraction), plus the weight of every generator. The resolution is the one of
`ext_motivic.py`; it is not minimal over F2[tau]: a term with S = 1 and a power of tau as coefficient is a unit of
F2[tau] only when the power is 0. The contraction `H` is built so that it never raises the weight of a place, which is
the condition that it needs no negative power of tau (`lean/AtlasOfSpheres/Theory/Steenrod/MotivicResolution.lean`).

    uv run python scripts/ext_certificate_motivic.py 8 > lean/AtlasOfSpheres/Theory/Steenrod/MotivicResolutionData.lean
"""

from __future__ import annotations

import sys
from pathlib import Path
from types import SimpleNamespace
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(1, str(Path(__file__).resolve().parent / "tables"))

from ext_certificate import lean
from ext_motivic import WeightedResolution, weight

Place = tuple[int, int]


def contraction(
    r: WeightedResolution,
) -> dict[tuple[int, int], dict[Place, list[Place]]]:
    """H^s : C_s -> C_{s+1} in each degree t, with `H d + d H = 1` and no place of larger weight in `H p`."""
    out: dict[tuple[int, int], dict[Place, list[Place]]] = {}
    for t in range(r.top + 1):
        base0 = r.basis(0, t)
        project = [1 << n for n in range(len(base0))] if t else [0]
        for s in range(t + 1):
            base = r.basis(s, t)
            target = r.basis(s + 1, t)
            cols = r._columns(s, target, base)  # d of the basis of C_{s+1}

            def solve(
                v: int,
                level: int,
                s: int = s,
                t: int = t,
                target: list[Any] = target,
                cols: list[Any] = cols,
            ) -> int:
                """A preimage of v under d, using only sources of weight <= level."""
                ech: dict[int, tuple[int, int]] = {}
                for n, (w, _, _) in enumerate(target):
                    if w > level:
                        continue
                    x, pre = cols[n], 1 << n
                    while x:
                        b = x.bit_length() - 1
                        if b not in ech:
                            ech[b] = (x, pre)
                            break
                        x ^= ech[b][0]
                        pre ^= ech[b][1]
                pre = 0
                while v:
                    b = v.bit_length() - 1
                    if b not in ech:
                        raise AssertionError(
                            f"not exact below weight {level} at s={s}, t={t}"
                        )
                    v ^= ech[b][0]
                    pre ^= ech[b][1]
                return pre

            sections = [solve(v, base[n][0]) for n, v in enumerate(project)]
            table: dict[Place, list[Place]] = {}
            for k, (_, i, m) in enumerate(target):
                places = [
                    (base[n][1], base[n][2])
                    for n, v in enumerate(sections)
                    if v >> k & 1
                ]
                if places:
                    table[i, m] = places
                    for n, v in enumerate(sections):
                        if v >> k & 1:
                            assert target[k][0] <= base[n][0], (
                                "H raises the weight"
                            )
            out[s, t] = table
            project = [
                1 << n ^ solve(v, target[n][0]) for n, v in enumerate(cols)
            ]
    return out


def certificate(top: int) -> tuple[SimpleNamespace, list[list[int]]]:
    r = WeightedResolution(top)
    length = max(s for s, g in enumerate(r.gens) if g) + 1
    obj = SimpleNamespace(
        top=top,
        gens=[[t for t, _ in r.gens[s]] for s in range(length + 1)],
        diff=[r.diff[s] for s in range(length + 1)],
        contraction=contraction(r),
    )
    weights = [[w for _, w in r.gens[s]] for s in range(length + 1)]
    # the weights of the terms: w(e_i) >= w(e_j) + weight(S)
    for s in range(length):
        for i, terms in enumerate(r.diff[s]):
            for j, m in terms:
                assert r.gens[s + 1][i][1] >= r.gens[s][j][1] + weight(m)
    return obj, weights


def render(top: int) -> str:
    obj, weights = certificate(top)
    text = lean(obj)  # type: ignore[arg-type]
    body = text[text.index("/-- Generators") :]
    body = body.replace(
        "def steenrodCertificate : ExtCertificate",
        "def motivicBase : ExtCertificate",
    )
    body = body.replace("end AtlasOfSpheres\n", "")
    length = max(s for s, g in enumerate(obj.gens) if g) + 1
    ws = "[" + ", ".join(str(weights[s]) for s in range(length)) + "]"
    return (
        "import AtlasOfSpheres.Theory.Steenrod.MotivicResolutionCheck\n\n"
        "/-!\n"
        f"# A resolution of `𝔽₂[τ]` over the motivic Steenrod algebra up to degree {top}: the data\n\n"
        f"Generated by `scripts/ext_certificate_motivic.py {top}`; do not edit. Nothing here is trusted: the theorems\n"
        "are in `AtlasOfSpheres/Theory/Steenrod/MotivicExt.lean`, which checks these lists.\n"
        "-/\n\n"
        "namespace AtlasOfSpheres\n\n"
        + body
        + "\n/-- The weights of the generators. -/\n"
        + f"def motivicWeights : List (List ℕ) :=\n  {ws}\n\n"
        + "/-- The certificate with its weights. -/\n"
        + "def motivicCertificate : ExtCertificateC := ⟨motivicBase, motivicWeights⟩\n\n"
        + "end AtlasOfSpheres\n"
    )


if __name__ == "__main__":
    sys.stdout.write(render(int(sys.argv[1])))
