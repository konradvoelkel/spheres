import AtlasOfSpheres.Theory.Simplicial.MappingPath

/-!
# Weak homotopy equivalences are injective on homotopy groups

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`SSet.π_map_injective_of_isWeakHomotopyEquivalence`: a weak homotopy equivalence `f : Y ⟶ X` of Kan
complexes (TauCeti's notion, through maps to Kan complexes) is injective on `π_{n+1}` at every base
point. It factors as a section of a map to `Y`, followed by the mapping path fibration, which is a
trivial fibration (`MappingPath.lean`); both are injective on homotopy groups.

## Generality

Only injectivity is proved, which is what the comparison of `S¹` with `Bℤ` needs.

## References

None was read for this file.
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra
  SSet.modelCategoryQuillen MonoidalClosed

noncomputable section

namespace SSet

open SSet.KanComplex

/-- A weak homotopy equivalence of Kan complexes is a map with a retraction followed by a trivial
fibration. -/
lemma exists_section_comp_trivialFibration {X Y : SSet.{u}} [KanComplex X] [KanComplex Y]
    (f : Y ⟶ X) [IsWeakHomotopyEquivalence f] :
    ∃ (P : SSet.{u}) (s : Y ⟶ P) (r : P ⟶ Y) (q : P ⟶ X), KanComplex P ∧ Fibration q ∧
      s ≫ r = 𝟙 Y ∧ s ≫ q = f ∧ (MorphismProperty.monomorphisms SSet.{u}).rlp q := by
  let ev (i : Fin 2) : (ihom (Δ[1] : SSet.{u})).obj X ⟶ X :=
    (pre (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X ≫ fromPoints X
  have hev (i : Fin 2) : ev i ≫ toPoints X =
      𝟙 _ ≫ (pre (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X := by
    simp [ev, fromPoints_toPoints]
  have sq := IsPullback.of_hasPullback (ev 1) f
  have ht := rlp_monomorphisms_mappingPath (hev 0) (hev 1) sq
  have hf := fibration_mappingPath (hev 0) (hev 1) sq
  have hP : KanComplex (pullback (ev 1) f) := isFibrant_of_fibration (pullback.fst (ev 1) f ≫ ev 0)
  let c : X ⟶ (ihom (Δ[1] : SSet.{u})).obj X := toPoints X ≫ constPath X
  have hc (i : Fin 2) : c ≫ ev i = 𝟙 X := by simp [c, ev]
  refine ⟨_, pullback.lift (f ≫ c) (𝟙 Y) (by simp [hc]), pullback.snd (ev 1) f,
    pullback.fst (ev 1) f ≫ ev 0, hP, hf, pullback.lift_snd _ _ _, ?_, ht⟩
  rw [← Category.assoc, pullback.lift_fst, Category.assoc, hc, Category.comp_id]

/-- *A weak homotopy equivalence of Kan complexes is injective on homotopy groups.* -/
theorem π_map_injective_of_isWeakHomotopyEquivalence {X Y : SSet.{u}} [KanComplex X] [KanComplex Y]
    (f : Y ⟶ X) [IsWeakHomotopyEquivalence f] (n : ℕ) {y : Y _⦋0⦌} {x : X _⦋0⦌}
    (hy : f.app _ y = x) : Function.Injective (π.map f hy : π (n + 1) Y y → π (n + 1) X x) := by
  obtain ⟨P, s, r, q, hP, hqf, hs, rfl, hq⟩ := exists_section_comp_trivialFibration f
  intro a b hab
  refine π_map_injective_of_retract s r hs (rfl : s.app _ y = s.app _ y) ?_
  refine π_map_injective_of_rlp q hq n (hy : q.app _ (s.app _ y) = x) ?_
  rw [π.map_map, π.map_map]
  exact hab

end SSet

end
