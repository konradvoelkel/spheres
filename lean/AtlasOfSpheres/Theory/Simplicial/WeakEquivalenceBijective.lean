import AtlasOfSpheres.Theory.Simplicial.WeakEquivalencePi

/-!
# Weak homotopy equivalences are bijective on homotopy groups

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A weak homotopy equivalence of Kan complexes (TauCeti's notion, through maps to Kan complexes) is a
bijection on $`\pi_n` for every `n` and every base point of the source (`bijective_π_map`).
`WeakEquivalencePi.lean` has injectivity in positive degrees; here are degree 0, from the
bijection on connected components, and surjectivity, from the same factorization into a section and
a trivial fibration.

## Generality

Kan complexes, all degrees, base points in the source.

## References

None was read for this file.
-/

universe u

open CategoryTheory Limits Simplicial HomotopicalAlgebra SSet SSet.KanComplex
  SSet.modelCategoryQuillen

noncomputable section

namespace AtlasOfSpheres

/-- A weak homotopy equivalence of Kan complexes is injective on $`\pi_n`, also for $`n = 0`. -/
theorem injective_π_map {X Y : SSet.{u}} [KanComplex X] [KanComplex Y]
    (f : Y ⟶ X) [IsWeakHomotopyEquivalence f] (n : ℕ) {y : Y _⦋0⦌} {x : X _⦋0⦌}
    (hy : f.app _ y = x) : Function.Injective (π.map f hy : π n Y y → π n X x) := by
  obtain _ | n := n
  · intro a b hab
    apply (π.zeroEquiv Y y).injective
    apply (IsWeakHomotopyEquivalence.bijective_mapπ₀ f).1
    rw [← π.zeroEquiv_map f hy, ← π.zeroEquiv_map f hy, hab]
  · exact π_map_injective_of_isWeakHomotopyEquivalence f n hy

/-- *A weak homotopy equivalence of Kan complexes is bijective on $`\pi_n` for every `n`.*

Proof: factor it as a map with a retraction, followed by a trivial fibration. The trivial fibration
has a section through the base point, which gives a class over the middle; the retraction, being
injective (`injective_π_map`), shows that this class comes from the source. -/
theorem bijective_π_map {X Y : SSet.{u}} [KanComplex X] [KanComplex Y]
    (f : Y ⟶ X) [IsWeakHomotopyEquivalence f] (n : ℕ) {y : Y _⦋0⦌} {x : X _⦋0⦌}
    (hy : f.app _ y = x) : Function.Bijective (π.map f hy : π n Y y → π n X x) := by
  refine ⟨injective_π_map f n hy, fun a ↦ ?_⟩
  obtain ⟨P, s, r, q, hP, hqf, hs, rfl, hq⟩ := exists_section_comp_trivialFibration f
  -- a section of the trivial fibration through the base point
  have hm : Mono (const x : (Δ[0] : SSet.{u}) ⟶ X) :=
    ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have : HasLiftingProperty (const x : (Δ[0] : SSet.{u}) ⟶ X) q := hq _ hm
  have hsq : CommSq (const (s.app _ y) : (Δ[0] : SSet.{u}) ⟶ P) (const x) q (𝟙 X) :=
    ⟨by rw [const_comp, Category.comp_id]; exact congrArg _ hy⟩
  have hσ : hsq.lift.app _ x = s.app _ y := by
    have h := congrArg SSet.yonedaEquiv hsq.fac_left
    rwa [const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  have : IsWeakHomotopyEquivalence s := by
    have := isWeakHomotopyEquivalence_of_rlp_monomorphisms hq
    exact .of_postcomp _ q
  have : IsWeakHomotopyEquivalence r := by
    have : IsWeakHomotopyEquivalence (s ≫ r) := by rw [hs]; infer_instance
    exact .of_precomp s _
  have hr : r.app _ (s.app _ y) = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hs (.op ⦋0⦌)) y
  let c := π.map hsq.lift hσ a
  refine ⟨π.map r hr c, ?_⟩
  have h1 : π.map s rfl (π.map r hr c) = c :=
    injective_π_map r n hr (π_map_retract s r hs rfl hr _)
  have hq' : q.app _ (s.app _ y) = x := hy
  calc π.map (s ≫ q) hy (π.map r hr c) = π.map q hq' (π.map s rfl (π.map r hr c)) :=
        (π.map_map s rfl q hq' _).symm
    _ = a := by rw [h1]; exact π_map_retract hsq.lift q hsq.fac_right hσ hq' a

end AtlasOfSpheres
