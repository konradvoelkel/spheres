# A conditional Lean proof of the cells of OP²: the plan

> 2026-12-30. Written before the Lean.

The statement and proof on paper: [`proofs/motivic-op2-cells.md`](../proofs/motivic-op2-cells.md). This note says what Lean is to show. When it is done, what holds moves to `lean/README.md` and the note, and this file goes.

## The statement

Over a field `k` of characteristic 0, with `OP²`, `Z = Q₈`, `A`, `U = OP² ∖ A` the presheaves of points of the split Albert algebra (TauCeti's `AlbertAlgebra`, `TauCeti.Octonion`) on smooth separated `k`-schemes of finite type, pointed at `diag(0,1,0)`:

> there is `α : S^{15,8} → R(S^{8,4})` with `OP²` A¹-equivalent to the cone of `α`, and the cone of `Z → OP²` is A¹-equivalent to `S^{16,8}`.

`R` is the fibrant replacement of the repository, an A¹-equivalence means: `R f` is a weak equivalence of simplicial sets on every scheme. "A¹-equivalent" is joined by a zigzag of A¹-equivalences.

## Proved outright

- Section 0: with 1/2 in the ring, an element of trace 1 with `x∘x = x` is the note's six equations; on `α₁` invertible it is `y ∈ O²` with `1 + N(y₂) + N(y₃)` invertible; `Z ≅ Q_8` in the form of Asok, Doran and Fasel; `A` is in the chart and has `α₂ = α₃ = 0`; `Z ⊂ U`; the three charts cover `OP²`.
- Section 4, connectedness: over every field every point of `U` is joined to `Z` by affine lines inside `U`, by explicit paths (no dimension count).
- The formal end (sections 1, 4, 5): from the hypotheses to the cone.

## Hypotheses

General theorems, stated for all spaces, about notions that the repository does not have (A¹-homology, P¹-stability, 2-effectivity), and facts about this variety. Each has its source in the Lean docstring.

| Hypothesis | Source |
|---|---|
| gluing lemma for cones (left properness) | Hirschhorn 13.5.4; Morel–Voevodsky 1999 §2 |
| A¹-equivalences are homology isomorphisms; homology of a map of cofibre sequences (five lemma) | Morel, *A¹-algebraic topology*, ch. 6 |
| a homology isomorphism of A¹-simply connected spaces is an A¹-equivalence | Morel, relative Hurewicz, Theorem 6.57 |
| attaching map from relative Hurewicz | Morel, Theorem 6.57 |
| the cone of a map from a connected to a simply connected space is simply connected | Morel, A¹-van Kampen |
| motivic spheres `S^{p,q}` with `p − q ≥ 2` are A¹-simply connected | Morel, unstable connectivity |
| conservativity of 𝔾ₘ-stabilization on 2-effective spaces | Asok–Bachmann–Hopkins arXiv 2306.04631v3, Theorem 2.2.30 |
| a smooth variety whose points over fields are chained by lines is A¹-connected | Asok–Morel, *Smooth varieties up to A¹-homotopy* |
| `Q_{2n} ≃ S^{2n,n}` | Asok–Doran–Fasel arXiv 1408.0413v3, Theorem 2.2.5 |
| purity: `OP²/(OP² ∖ A) ≃ S^{16,8}` (the normal bundle of `A ≅ 𝔸⁸` is trivial) | Morel–Voevodsky, Theorem 3.2.23, and Quillen–Suslin |
| `Z → U` is a P¹-stable equivalence | ours, the note §2 |
| the S¹-cofibre of `Z → U` is 2-effective | ours, the note §3 |
| `OP²` is A¹-simply connected; removing `A` keeps that | ours, the note §4; excision: Asok–Doran |

The weak ones are the last three (ours) and the purity statement, which is a special case stated for this pair.

## Test

The hypotheses are satisfiable over the zero ring, where every map is an A¹-equivalence: a check that the laws have no contradiction of form. It says nothing for a field.

## Files

`Theory/Motivic/SplitCayleyPlane.lean` (algebra), `SplitCayleyPlaneLines.lean` (the chains), `SplitCayleyPlaneSpaces.lean` (the spaces), `MappingCone.lean` (A¹-equivalences and cones); `Theory/Conditional/OP2Cells.lean` (hypotheses, theorem), `OP2CellsModel.lean` (test).
