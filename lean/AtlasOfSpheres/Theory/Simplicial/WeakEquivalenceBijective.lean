import AtlasOfSpheres.Theory.Simplicial.WeakEquivalencePi

universe u

open CategoryTheory Limits Simplicial HomotopicalAlgebra SSet SSet.KanComplex
  SSet.modelCategoryQuillen

noncomputable section

namespace AtlasOfSpheres

/-- all degrees injective -/
theorem π_map_injective_of_weak {X Y : SSet.{u}} [KanComplex X] [KanComplex Y]
    (f : Y ⟶ X) [IsWeakHomotopyEquivalence f] (n : ℕ) {y : Y _⦋0⦌} {x : X _⦋0⦌}
    (hy : f.app _ y = x) : Function.Injective (π.map f hy : π n Y y → π n X x) := by
  obtain _ | n := n
  · intro a b hab
    apply (π.zeroEquiv Y y).injective
    apply (IsWeakHomotopyEquivalence.bijective_mapπ₀ f).1
    rw [← π.zeroEquiv_map f hy, ← π.zeroEquiv_map f hy, hab]
  · exact π_map_injective_of_isWeakHomotopyEquivalence f n hy

/-- A weak homotopy equivalence of Kan complexes is bijective on homotopy groups. -/
theorem π_map_bijective_of_weak {X Y : SSet.{u}} [KanComplex X] [KanComplex Y]
    (f : Y ⟶ X) [IsWeakHomotopyEquivalence f] (n : ℕ) {y : Y _⦋0⦌} {x : X _⦋0⦌}
    (hy : f.app _ y = x) : Function.Bijective (π.map f hy : π n Y y → π n X x) := by
  refine ⟨π_map_injective_of_weak f n hy, fun a ↦ ?_⟩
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
    π_map_injective_of_weak r n hr (π_map_retract s r hs rfl hr _)
  have hq' : q.app _ (s.app _ y) = x := hy
  calc π.map (s ≫ q) hy (π.map r hr c) = π.map q hq' (π.map s rfl (π.map r hr c)) :=
        (π.map_map s rfl q hq' _).symm
    _ = a := by rw [h1]; exact π_map_retract hsq.lift q hsq.fac_right hσ hq' a

end AtlasOfSpheres
