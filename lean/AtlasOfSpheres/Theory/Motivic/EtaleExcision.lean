import AtlasOfSpheres.Theory.Motivic.LineHomotopy
import AtlasOfSpheres.Theory.Motivic.MotivicExcision
import TauCeti.AlgebraicGeometry.Sites.Nisnevich.DistinguishedSquare.Pointwise

/-!
# Nisnevich excision up to A¹-equivalence

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`MotivicExcision.lean` has the comparison map `y U ∪_{y W} y V ⟶ y X` for squares of two open
subschemes. Here it is an A¹-equivalence for every elementary distinguished square of the site, with
`V ⟶ X` étale (`SPsh.isA1Equiv_of_isPushout_etaleSquare`). The point is that such a square is
isomorphic to one on the representatives of the site, by TauCeti's pointwise criterion.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial Opposite TauCeti
open TauCeti.AlgebraicGeometry.Scheme

noncomputable section

namespace AtlasOfSpheres.SPsh

variable {S : Scheme.{u}}

/-- Isomorphisms of schemes on both sides do not change whether a morphism is an isomorphism of
residue fields at a point. -/
lemma isIso_residueFieldMap_conj {A B C E : Scheme.{u}} (e : A ⟶ B) [IsIso e] (f : B ⟶ C)
    (g : C ⟶ E) [IsIso g] (t : A) (h : IsIso (f.residueFieldMap (e t))) :
    IsIso ((e ≫ f ≫ g).residueFieldMap t) := by
  have h₁ : IsIso (g.residueFieldMap (f (e t))) := inferInstance
  have h₂ : IsIso (e.residueFieldMap t) := inferInstance
  have h₃ : IsIso ((f ≫ g).residueFieldMap (e t)) := by
    rw [Scheme.residueFieldMap_comp]
    exact IsIso.comp_isIso' h₁ h
  rw [Scheme.residueFieldMap_comp]
  exact IsIso.comp_isIso' h₃ h₂

/-- Every distinguished square of the site is isomorphic to one on representatives. -/
lemma exists_smallDistSquare_iso' (D : SmFtSite.DistSquare S) :
    ∃ (D₀ : SmFtSite.SmallDistSquare S) (f : SquareMap D D₀.toDistSquare),
      IsIso f.fX ∧ IsIso f.fU ∧ IsIso f.fV ∧ IsIso f.fW := by
  let E := equivSmallModel.{u} (SmFtSite S)
  let X₀ : SmFtSite.Sk S := E.functor.obj D.X
  let V₀ : SmFtSite.Sk S := E.functor.obj D.V
  let x : D.X ≅ (SmFtSite.sk S).obj X₀ := E.unitIso.app D.X
  let v : D.V ≅ (SmFtSite.sk S).obj V₀ := E.unitIso.app D.V
  have := isIso_hom_left x
  have hv : IsIso v.inv.hom.left := isIso_hom_left v.symm
  let j₀ : D.U ⟶ (SmFtSite.sk S).obj X₀ := D.j ≫ x.hom
  let p₀ : (SmFtSite.sk S).obj V₀ ⟶ (SmFtSite.sk S).obj X₀ := v.inv ≫ D.p ≫ x.hom
  have hvp : v.hom ≫ p₀ = D.p ≫ x.hom := by simp [p₀]
  have hj : IsOpenImmersion D.j.hom.left := inferInstanceAs (IsOpenImmersion D.Q.j)
  have hp : Etale D.p.hom.left := inferInstanceAs (Etale D.Q.p)
  have hj₀ : IsOpenImmersion j₀.hom.left :=
    inferInstanceAs (IsOpenImmersion (D.j.hom.left ≫ x.hom.hom.left))
  have hp₀ : Etale p₀.hom.left :=
    inferInstanceAs (Etale (v.inv.hom.left ≫ D.p.hom.left ≫ x.hom.hom.left))
  let O := j₀.hom.left.opensRange
  let a₀ : D.U.obj.left ≅ O.toScheme := j₀.hom.left.isoOpensRange
  have ha₀ : a₀.hom ≫ O.ι = j₀.hom.left := j₀.hom.left.isoOpensRange_hom_ι
  have hO : CompactSpace O.toScheme := a₀.schemeIsoToHomeo.compactSpace
  have hq : QuasiCompact p₀.hom.left := quasiCompact_of_compactSpace _
  have hW : CompactSpace (Limits.pullback (C := Scheme.{u}) O.ι p₀.hom.left) :=
    QuasiCompact.compactSpace_of_compactSpace
      (Limits.pullback.fst (C := Scheme.{u}) O.ι p₀.hom.left)
  -- the pointwise criterion, moved along the isomorphisms
  have hx : Function.Injective x.hom.hom.left :=
    (Scheme.homeoOfIso (@asIso _ _ _ _ x.hom.hom.left this)).injective
  have hvi : Function.Injective v.inv.hom.left :=
    (Scheme.homeoOfIso (@asIso _ _ _ _ v.inv.hom.left hv)).injective
  have hvs (t : D.V.obj.left) : ∃ t₀, v.inv.hom.left t₀ = t := v.inv.hom.left.surjective t
  have out (w : D.X.obj.left) (h : x.hom.hom.left w ∉ Set.range O.ι) : w ∉ Set.range D.Q.j := by
    rintro ⟨t, rfl⟩
    refine h ?_
    rw [Scheme.Opens.range_ι]
    exact ⟨t, rfl⟩
  have hpt (t) : p₀.hom.left t = x.hom.hom.left (D.Q.p (v.inv.hom.left t)) := rfl
  have h₁ : ∀ z ∉ Set.range O.ι, ∃! t, p₀.hom.left t = z := by
    intro z hz
    obtain ⟨w, rfl⟩ := x.hom.hom.left.surjective z
    obtain ⟨t, ht, uniq⟩ := D.Q.existsUnique_p_eq w (out w hz)
    obtain ⟨t₀, rfl⟩ := hvs t
    exact ⟨t₀, (hpt t₀).trans (congrArg _ ht),
      fun t' h' ↦ hvi (uniq _ (hx ((hpt t').symm.trans h')))⟩
  have h₂ : ∀ t, p₀.hom.left t ∉ Set.range O.ι → IsIso (p₀.hom.left.residueFieldMap t) := by
    intro t ht
    have := D.Q.isIso_residueFieldMap_p (v.inv.hom.left t) (out _ ht)
    exact isIso_residueFieldMap_conj (v.inv.hom.left) D.Q.p x.hom.hom.left t this
  let D₀ : SmFtSite.SmallDistSquare S :=
    { X := X₀
      O := O
      V := V₀
      p := p₀
      isIso := ElementaryDistinguishedSquare.isIso_pullback_snd_of_pointwise _ _ h₁ h₂ }
  let D' := D₀.toDistSquare
  let a : D.U ≅ D'.U := SmFtSite.isoMk a₀ (by
    refine (Category.assoc a₀.hom O.ι ((SmFtSite.sk S).obj X₀).obj.hom).symm.trans ?_
    exact (congrArg (· ≫ ((SmFtSite.sk S).obj X₀).obj.hom) ha₀).trans
      (j₀.hom.w.trans (Category.comp_id _)))
  have haj : a.hom ≫ D'.j = D.j ≫ x.hom := SmFtSite.hom_ext ha₀
  let b₀ : (SmFtSite.sk S).obj V₀ ≅ D'.V := SmFtSite.isoMk (Iso.refl _)
    ((Category.id_comp _).trans (p₀.hom.w.trans (Category.comp_id _)))
  have hbp₀ : b₀.hom ≫ D'.p = p₀ := SmFtSite.hom_ext (Category.id_comp _)
  have hbp : (v ≪≫ b₀).hom ≫ D'.p = D.p ≫ x.hom := by
    rw [Iso.trans_hom, Category.assoc, hbp₀]
    exact hvp
  have k₁ : IsIso (SquareMap.mk' x.hom a.hom (v ≪≫ b₀).hom haj hbp).fW :=
    isIso_mk'_fW x a (v ≪≫ b₀) haj hbp
  have k₂ : IsIso (SquareMap.mk' x.hom a.hom (v ≪≫ b₀).hom haj hbp).fX := x.isIso_hom
  have k₃ : IsIso (SquareMap.mk' x.hom a.hom (v ≪≫ b₀).hom haj hbp).fU := a.isIso_hom
  have k₄ : IsIso (SquareMap.mk' x.hom a.hom (v ≪≫ b₀).hom haj hbp).fV := (v ≪≫ b₀).isIso_hom
  exact ⟨D₀, SquareMap.mk' x.hom a.hom (v ≪≫ b₀).hom haj hbp, k₂, k₃, k₄, k₁⟩

/-- *The comparison map of a distinguished square is an A¹-equivalence.* -/
theorem isA1Equiv_hoPushoutπ' (D : SmFtSite.DistSquare S) : IsA1Equiv (hoPushoutπ D) := by
  obtain ⟨D₀, f, _, _, _, _⟩ := exists_smallDistSquare_iso' D
  have : IsIso (hoMap f) := isIso_hoMap f
  refine IsA1Equiv.of_postcomp (g := (rep S).map f.fX) (isA1Equiv_of_isIso _) ?_
  rw [← hoMap_π]
  exact (isA1Equiv_of_isIso _).comp (isA1Equiv_hoPushoutπ_small D₀)

/-- *Nisnevich excision, the strict pushout*: for a distinguished square the comparison map
`y U ∪_{y W} y V ⟶ y X` is an A¹-equivalence. -/
theorem isA1Equiv_of_isPushout_etaleSquare (D : SmFtSite.DistSquare S) {P : SPsh S}
    {l : (rep S).obj D.U ⟶ P} {r : (rep S).obj D.V ⟶ P}
    (sq : IsPushout ((rep S).map D.wu) ((rep S).map D.wv) l r)
    (q : P ⟶ (rep S).obj D.X) (hl : l ≫ q = (rep S).map D.j) (hr : r ≫ q = (rep S).map D.p) :
    IsA1Equiv q := by
  let w := (rep S).map D.wu
  let c : hoPushout D ⟶ P := pushout.desc (mapCylπ w ≫ l) r (by
    rw [← Category.assoc, mapCylι_π]
    exact sq.w)
  have hc : IsA1Equiv c := by
    refine isA1Equiv_of_isPushout_of_isPushout (i := (rep S).map D.wv) (g := mapCylι w)
      (i' := (rep S).map D.wv) (g' := w) (IsPushout.of_hasPushout _ _).flip sq.flip
      (mono_rep_wv_app D) (mono_rep_wv_app D) (a := 𝟙 _) (b := 𝟙 _) (c := mapCylπ w)
      (isA1Equiv_of_isIso _) (isA1Equiv_of_isIso _)
      (isA1Equiv_of_objectwise _ (isWeakHomotopyEquivalence_mapCylπ _)) ?_ ?_ ?_
      (pushout.inl_desc _ _ _)
    · rw [Category.comp_id, Category.id_comp]
    · rw [mapCylι_π, Category.id_comp]
    · rw [Category.id_comp]
      exact pushout.inr_desc _ _ _
  have hcq : c ≫ q = hoPushoutπ D := by
    refine pushout.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ q) (pushout.inl_desc _ _ _)).trans ?_
      exact (Category.assoc _ _ _).trans ((congrArg (mapCylπ w ≫ ·) hl).trans
        (pushout.inl_desc _ _ _).symm)
    · refine (Category.assoc _ _ _).symm.trans ?_
      exact (congrArg (· ≫ q) (pushout.inr_desc _ _ _)).trans
        (hr.trans (pushout.inr_desc _ _ _).symm)
  exact hc.of_precomp (hcq ▸ isA1Equiv_hoPushoutπ' D)

/-- The empty presheaf maps to the empty scheme by an A¹-equivalence. -/
theorem isA1Equiv_initial_empty : IsA1Equiv (initial.to ((rep S).obj (SmFtSite.empty S))) := by
  have h : (motivicJ S).rlp.llp (mapCylι (initial.to ((rep S).obj (SmFtSite.empty S)))) := by
    intro X Y p hp
    have gen : HasLiftingProperty
        (SPsh.gen (SmallGenIndex.empty 0 : SmallGenIndex S).toGenIndex).hom
        p := (motivicJBase_le S).trans (MorphismProperty.le_llp_rlp (motivicJ S))
      _ (MorphismProperty.ofHoms.mk (f := fun g : (motivicFrame S).Gen ↦
        ((motivicFrame S).gen g).hom) (SmallGenIndex.empty 0)) _ hp
    exact hasLiftingProperty_of_pushoutProduct_boundary_zero _ p gen
  rw [← mapCylι_π (initial.to ((rep S).obj (SmFtSite.empty S)))]
  exact (isA1Equiv_of_llp h).comp (isA1Equiv_of_objectwise _ (isWeakHomotopyEquivalence_mapCylπ _))

end AtlasOfSpheres.SPsh

end
