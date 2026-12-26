/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForTauCeti.Topology.Homotopy.SerreFibration.FiberSequence

/-!
# The boundary map of a fibre sequence, computed from a lift

Let $`F \xrightarrow{i} E \xrightarrow{p} B` be a fibre sequence over $`b` and $`f` a point of $`F`.
A map $`G : I \times I^N \to E` that is constant at $`i(f)` on the face $`\{0\} \times I^N` and over
the boundary of $`I^N`, and whose end $`G(1, \cdot)` lies in the fibre, projects to a generalized
loop $`p \circ G` of $`B` at $`b`, and the boundary of its class is the class of the end, read in
$`F`. This is how a boundary is computed in practice: one writes down the lift.

## Main definitions

* `TauCeti.IsFiberSequence.projGenLoop`: the generalized loop $`p \circ G` of $`B`, out of the cube
  $`I^{N \sqcup \{*\}}` whose extra coordinate is the first factor of $`I \times I^N`.

## Main results

* `TauCeti.IsFiberSequence.boundaryOf_refl_mk`: the boundary of the class of a generalized loop
  with a boundary lift $`G` (TauCeti's `TauCeti.TopCat.IsBoundaryLift`) is the class of a
  generalized loop $`\beta` of $`F` with $`i \circ \beta = G(1, \cdot)`.
* `TauCeti.IsFiberSequence.boundaryOf_refl_projGenLoop`: the same for the loop $`p \circ G`.

## Generality

Any fibre sequence (`TauCeti.IsFiberSequence`) and any finite index type $`N`. The boundary map is
`S.boundaryOf (Equiv.refl (Option N))`: the extra coordinate `none` of the cube is the one that is
lifted, from the constant face at $`0` to the end at $`1`, as in TauCeti's
`TauCeti.TopCat.fibrationBoundary`. For another identification of the coordinates the boundary map
differs by a reindexing of the source (`TauCeti.IsFiberSequence.boundaryOf_congrEquiv`).

## References

No source was read for this file; the statement is the definition of the boundary map, as in
A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002 (not read).
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval
open scoped Topology Topology.Homotopy

universe u v

namespace TauCeti

namespace IsFiberSequence

variable {F : Type v} {E B : Type u} [TopologicalSpace F] [TopologicalSpace E]
  [TopologicalSpace B] {i : C(F, E)} {p : C(E, B)} {b : B} (S : IsFiberSequence i p b)
  {N : Type*} [Finite N] {f : F}

/-- *The boundary of a class with a boundary lift is the class of the end of the lift.* If $`G`
is a boundary lift of the generalized loop $`\gamma` of $`B` (it lies over $`\gamma` and is constant
at $`i(f)` on the face $`\{0\} \times I^N` and over the boundary of $`I^N`), and $`\beta` is a
generalized loop of $`F` at $`f` with $`i \circ \beta = G(1, \cdot)`, then $`\partial[\gamma] =
[\beta]`.

Proof: TauCeti's boundary map sends $`[\gamma]` to the class of the end of any boundary lift
(`TauCeti.TopCat.fibrationBoundary_mk`), a loop of the fibre $`p^{-1}(b)`; the homeomorphism of
the fibre with $`F` inverts $`i`, so it sends this loop to $`\beta`. -/
theorem boundaryOf_refl_mk {γ : Ω^ (Option N) B b} {G : C(I × I^N, E)}
    (hG : TopCat.IsBoundaryLift (_root_.TopCat.ofHom p) (S.fiberPoint f) γ G) (β : Ω^ N F f)
    (hβ : ∀ t, i (β t) = G (1, t)) :
    S.boundaryOf (Equiv.refl (Option N)) f (⟦γ⟧ : HomotopyGroup (Option N) B b) = ⟦β⟧ := by
  refine (S.boundaryOf_refl (f := f) (⟦γ⟧ : HomotopyGroup (Option N) B b)).trans ?_
  refine (TopCat.fibrationBoundaryOfHomeomorph_apply _ _ _ _).trans ?_
  refine (congrArg _ (TopCat.fibrationBoundary_mk S.mem_serreFibrations hG)).trans ?_
  refine (HomotopyGroup.map_mk _ _ _).trans (congrArg _ (GenLoop.ext _ _ fun t ↦
    S.isEmbedding.injective ?_))
  rw [GenLoop.map_apply]
  exact (S.incl_fiberHomeomorph_apply _).trans ((hG.endLoop_apply_coe t).trans (hβ t).symm)

variable (G : C(I × I^N, E)) (h₀ : ∀ t, G (0, t) = i f)
  (hbd : ∀ s t, t ∈ Cube.boundary N → G (s, t) = i f) (β : Ω^ N F f)
  (hβ : ∀ t, i (β t) = G (1, t))

/-- The generalized loop $`p \circ G` of the base, for a map $`G : I \times I^N \to E` that is
constant at $`i(f)` on the face $`\{0\} \times I^N` and over the boundary of $`I^N` and whose end
$`G(1, \cdot)` is $`i \circ \beta` for a generalized loop $`\beta` of the fibre. -/
def projGenLoop : Ω^ (Option N) B b :=
  GenLoop.ofProd (p.comp G) fun y hy ↦ by
    rcases Cube.mem_prodBoundary_iff.1 hy with (h | h) | h
    · rw [ContinuousMap.comp_apply, ← Prod.mk.eta (p := y), h, h₀]
      exact S.proj_incl f
    · rw [ContinuousMap.comp_apply, ← Prod.mk.eta (p := y), h, ← hβ]
      exact S.proj_incl _
    · rw [ContinuousMap.comp_apply, ← Prod.mk.eta (p := y), hbd _ _ h]
      exact S.proj_incl f

omit [Finite N] in
/-- The loop `S.projGenLoop G …` is $`p \circ G`, read on the cube $`I^{N \sqcup \{*\}}`. -/
lemma projGenLoop_apply (z : I^(Option N)) :
    S.projGenLoop G h₀ hbd β hβ z = p (G (piOptionEquivProdHomeomorph (fun _ ↦ I) z)) :=
  GenLoop.ofProd_apply _ _ z

/-- *The boundary of the class of $`p \circ G` is the class of the end of $`G`*, for a map
$`G : I \times I^N \to E` that is constant at $`i(f)` on the face $`\{0\} \times I^N` and over the
boundary of $`I^N` and ends in the fibre: $`\partial[p \circ G] = [\beta]` if
$`i \circ \beta = G(1, \cdot)`. The map $`G` is a boundary lift of $`p \circ G`
(`boundaryOf_refl_mk`). -/
theorem boundaryOf_refl_projGenLoop :
    S.boundaryOf (Equiv.refl (Option N)) f
      (⟦S.projGenLoop G h₀ hbd β hβ⟧ : HomotopyGroup (Option N) B b) = ⟦β⟧ :=
  S.boundaryOf_refl_mk
    { proj_apply := fun y ↦ by
        rw [projGenLoop_apply, Homeomorph.apply_symm_apply]
        rfl
      apply_zero := h₀
      apply_of_mem_boundary := fun s _ ht ↦ hbd s _ ht } β hβ

end IsFiberSequence

end TauCeti
