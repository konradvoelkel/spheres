import AtlasOfSpheres.Theory.Motivic.GmSmashContraction

/-!
# When a fibrant replacement is a trivial fibration over a discrete presheaf

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

* `IsDiscreteSSet.fibration`: every map from a Kan complex to a discrete simplicial set is a Kan
  fibration. `IsDiscreteSSet.exists_section`: a map to a discrete simplicial set that is onto on
  vertices has a section.
* `SPsh.rlp_of_components`: let `u : A ⟶ W` be a map to a motivically fibrant presheaf with
  discrete values that is an isomorphism over connected smooth schemes over a field. Then every
  extension `l : R ⟶ W` of `u` to a fibrant replacement `R` of `A` is objectwise a trivial
  fibration.

The proof goes on from `GmSmashContraction.lean`: there is a map `g` from `W` to the products of
the values of `R` over the connected components such that `l ≫ g` is a weak homotopy equivalence at
every scheme. Here `l` is onto on vertices, so it has a section `s` over every scheme, and two out
of six for `s`, `l`, `g` gives the claim.

## References

None was read for this file; the argument is ours.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial Opposite
  HomotopicalAlgebra SSet SSet.modelCategoryQuillen

noncomputable section

namespace AtlasOfSpheres

/-! ## Maps to a discrete simplicial set -/

namespace IsDiscreteSSet

/-- Two maps from a simplex to a discrete simplicial set agree if they agree at one vertex. -/
lemma stdSimplex_hom_ext {D : SSet.{u}} [IsDiscreteSSet D] {n : ℕ} {f g : Δ[n] ⟶ D}
    (v : (Δ[n] : SSet.{u}) _⦋0⦌) (h : f.app _ v = g.app _ v) : f = g := by
  apply yonedaEquiv.injective
  let φ : ⦋0⦌ ⟶ ⦋n⦌ := stdSimplex.objEquiv v
  apply (IsDiscreteSSet.bijective (X := D) φ.op).1
  have hv : v = (Δ[n] : SSet.{u}).map φ.op (yonedaEquiv (𝟙 _)) := by
    apply stdSimplex.objEquiv.injective
    exact (Category.comp_id φ).symm
  have key (f : Δ[n] ⟶ D) : D.map φ.op (yonedaEquiv f) = f.app _ v := by
    have h := ConcreteCategory.congr_hom (f.naturality φ.op)
      (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))
    rw [hv]
    exact h.symm
  rw [key, key, h]

/-- *A map from a Kan complex to a discrete simplicial set is a Kan fibration.* -/
lemma fibration {X D : SSet.{u}} [KanComplex X] [IsDiscreteSSet D] (f : X ⟶ D) :
    Fibration f := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨z, hz⟩ := KanComplex.hornFilling a
  obtain ⟨j, hj⟩ := exists_ne i
  let v : (Λ[n + 1, i] : SSet.{u}) _⦋0⦌ :=
    (Λ[n + 1, i] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op (horn.face i j hj)
  refine ⟨⟨{
    l := z
    fac_left := hz.symm
    fac_right := stdSimplex_hom_ext (Λ[n + 1, i].ι.app _ v) ?_ }⟩⟩
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) v
  refine Eq.trans ?_ h₁
  exact congrArg (f.app _) (ConcreteCategory.congr_hom (NatTrans.congr_app hz (op ⦋0⦌)) v).symm

/-- A map to a discrete simplicial set that is onto on vertices has a section. -/
lemma exists_section {X D : SSet.{u}} [IsDiscreteSSet D] (f : X ⟶ D)
    (hf : Function.Surjective (f.app (op ⦋0⦌))) : ∃ s : D ⟶ X, s ≫ f = 𝟙 D := by
  choose σ hσ using hf
  let e (n : SimplexCategoryᵒᵖ) : op ⦋0⦌ ⟶ n := (SimplexCategory.isTerminalZero.from n.unop).op
  let s : D ⟶ X :=
    { app n := TypeCat.ofHom fun d ↦ X.map (e n) (σ (D.map (vertexMap n) d))
      naturality n m φ := by
        ext d
        have h₁ : D.map (vertexMap m) (D.map φ d) = D.map (vertexMap n) d :=
          (ConcreteCategory.congr_hom (D.map_comp φ (vertexMap m)) d).symm.trans
            (map_eq_map _ _ _)
        have h₂ : e n ≫ φ = e m :=
          Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
        refine (congrArg (fun t ↦ X.map (e m) (σ t)) h₁).trans ?_
        rw [← h₂]
        exact ConcreteCategory.congr_hom (X.map_comp (e n) φ) _ }
  refine ⟨s, IsDiscreteSSet.hom_ext fun d ↦ ?_⟩
  have h₀ (K : SSet.{u}) (φ : op ⦋0⦌ ⟶ op ⦋0⦌) (x : K _⦋0⦌) : K.map φ x = x := by
    rw [show φ = 𝟙 _ from Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)]
    exact ConcreteCategory.congr_hom (K.map_id _) x
  change f.app _ (X.map (e _) (σ (D.map (vertexMap _) d))) = d
  rw [h₀, hσ, h₀]

end IsDiscreteSSet

variable {k : Type u} [Field k]

local notation "𝒮" => Spec (CommRingCat.of k)

namespace SPsh

open SmFtSite

/-- `componentsMap` of a composite. -/
lemma componentsMap_comp {A B C : SPsh 𝒮} (φ : A ⟶ B) (ψ : B ⟶ C) :
    componentsMap (φ ≫ ψ) = componentsMap φ ≫ componentsMap ψ := by
  refine NatTrans.ext (funext fun V ↦ Pi.hom_ext _ _ fun c ↦ ?_)
  refine (limit.lift_π _ (Discrete.mk c)).trans (Eq.symm ((comp_piLift_π _ _ c).trans ?_))
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ψ.app (op (V.unop.component c)))
    (limit.lift_π _ (Discrete.mk c)))).trans (Category.assoc _ _ _)

/-- *The extension of `u` to the fibrant replacement is objectwise a trivial fibration*, if `W` is
motivically fibrant with discrete values and `u : A ⟶ W` is an isomorphism over connected
schemes. -/
theorem rlp_of_components {A R W : SPsh 𝒮} (hR : IsMotivicFibrant R)
    (hW : IsMotivicFibrant W) [∀ V, IsDiscreteSSet (W.obj V)] (i : A ⟶ R)
    (hi : (motivicJ 𝒮).rlp.llp i) (u : A ⟶ W)
    (hu : ∀ (V : SmFtSite 𝒮) c, IsIso (u.app (op (V.component c)))) (l : R ⟶ W) (hl : i ≫ l = u)
    (V : (SmFtSite 𝒮)ᵒᵖ) : (MorphismProperty.monomorphisms SSet.{u}).rlp (l.app V) := by
  have hRK (V : (SmFtSite 𝒮)ᵒᵖ) : KanComplex (R.obj V) := hR.kanComplex V.unop
  have := isIso_componentsMap u hu
  let g : W ⟶ R.componentsPresheaf := W.toComponents ≫ inv (componentsMap u) ≫ componentsMap i
  have hg : i ≫ l ≫ g = i ≫ R.toComponents := by
    rw [← Category.assoc, hl, comp_toComponents i, ← Category.assoc u, comp_toComponents u,
      Category.assoc, IsIso.hom_inv_id_assoc]
  have hgl : g ≫ componentsMap l = W.toComponents := by
    rw [Category.assoc, Category.assoc, ← componentsMap_comp, hl, IsIso.inv_hom_id,
      Category.comp_id]
  have h₁ : IsWeakHomotopyEquivalence (l.app V ≫ g.app V) :=
    isWeakHomotopyEquivalence_app_of_comp_eq hR i hi hR.kanComplex_componentsPresheaf
      R.toComponents (l ≫ g) hR.isWeakHomotopyEquivalence_toComponents hg V
  -- `l` is onto on vertices
  have hs : Function.Surjective ((l.app V).app (op ⦋0⦌)) := fun y ↦ by
    have hR' := hR.isWeakHomotopyEquivalence_toComponents V
    have hW' := hW.isWeakHomotopyEquivalence_toComponents V
    obtain ⟨x', hx'⟩ := (IsWeakHomotopyEquivalence.bijective_mapπ₀ (R.toComponents.app V)).2
      (π₀.mk ((g.app V).app _ y))
    obtain ⟨x, rfl⟩ := π₀.mk_surjective x'
    refine ⟨x, (MotSpaceFtOn.bijective_π₀_mk (W.obj V)).1 ?_⟩
    apply (IsWeakHomotopyEquivalence.bijective_mapπ₀ (W.toComponents.app V)).1
    rw [mapπ₀_mk] at hx' ⊢
    rw [mapπ₀_mk]
    have e₁ : (W.toComponents.app V).app _ ((l.app V).app _ x) =
        ((componentsMap l).app V).app _ ((R.toComponents.app V).app _ x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (NatTrans.congr_app (comp_toComponents l) V) (op ⦋0⦌)) x
    have e₂ : (W.toComponents.app V).app _ y =
        ((componentsMap l).app V).app _ ((g.app V).app _ y) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (NatTrans.congr_app hgl.symm V) (op ⦋0⦌)) y
    rw [e₁, e₂]
    exact (mapπ₀_mk _ _).symm.trans
      ((congrArg (mapπ₀ ((componentsMap l).app V)) hx').trans (mapπ₀_mk _ _))
  obtain ⟨s, hs⟩ := IsDiscreteSSet.exists_section (l.app V) hs
  have h₂ : IsWeakHomotopyEquivalence (s ≫ l.app V) := hs ▸ inferInstance
  have h₃ : IsWeakHomotopyEquivalence (l.app V) := .of_comp_of_comp s (l.app V) (g.app V)
  have := IsDiscreteSSet.fibration (l.app V)
  exact (rlp_monomorphisms_iff_isWeakHomotopyEquivalence _).2 h₃

end SPsh

end AtlasOfSpheres

end
