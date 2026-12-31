import AtlasOfSpheres.Theory.Motivic.PlaneNonzero

/-!
# The plane as a homotopy pushout

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `N` be the bundle of `PlaneBundle.lean` and `N₀` its locus `n ≠ 0`. The *glued space* is the
pushout of `N ⟵ N₀ ⟶ 𝔸⁶ ∖ 0`, the second map being `n`. As `N₀ ⟶ N` is injective, it is a homotopy
pushout. Main result: `plane_equiv_glued`. From the hypothesis `NisnevichLocal S`, the plane and
the glued space receive A¹-equivalences from one presheaf, the pushout of the chart, its locus
`n ≠ 0` and `𝔸⁶ ∖ 0`, respectively of the chart and the locus `n ≠ 0` of the plane.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-- *Gluing for pushouts of presheaves of sets*: the map of pushouts is an A¹-equivalence if the
maps of the corners are, and the first legs are injective. No hypothesis. -/
theorem isA1Equiv_pushoutMap {A B C A' B' C' : Pts S} {i : A ⟶ B} {q : A ⟶ C} {i' : A' ⟶ B'}
    {q' : A' ⟶ C'} (hi : ∀ V, Function.Injective (i.app V))
    (hi' : ∀ V, Function.Injective (i'.app V)) {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'}
    (ha : IsA1Equiv (dis.map a)) (hb : IsA1Equiv (dis.map b)) (hc : IsA1Equiv (dis.map c))
    (wi : i ≫ b = a ≫ i') (wq : q ≫ c = a ≫ q') :
    IsA1Equiv (dis.map (pushout.map i q i' q' b c a wi.symm wq.symm)) := by
  refine isA1Equiv_of_isPushout_of_isPushout (isPushout_dis (.of_hasPushout i q))
    (isPushout_dis (.of_hasPushout i' q')) (mono_dis hi) (mono_dis hi') ha hb hc ?_ ?_ ?_ ?_
  · rw [← Functor.map_comp, ← Functor.map_comp, wi]
  · rw [← Functor.map_comp, ← Functor.map_comp, wq]
  · rw [← Functor.map_comp, ← Functor.map_comp, pushout.inl_desc]
  · rw [← Functor.map_comp, ← Functor.map_comp, pushout.inr_desc]

/-- *Excision for pushouts*: let `B' ⟵ A' ⟶ C` be a span, and `A ⟶ B`, `A' ⟶ B'` a locally
cocartesian square. Then the pushouts of `B ⟵ A ⟶ C` and `B' ⟵ A' ⟶ C` are A¹-equivalent. -/
theorem isA1Equiv_pushout_excision (H : NisnevichLocal S) {A B A' B' C : Pts S} {i : A ⟶ B}
    {a : A ⟶ A'} {b : B ⟶ B'} {i' : A' ⟶ B'} (sq : LocSquare i a b i') (q : A' ⟶ C) :
    IsA1Equiv (dis.map (pushout.map i (a ≫ q) i' q b (𝟙 C) a sq.w.symm
      (Category.comp_id _).symm)) := by
  -- the pushout `D` of `B ⟵ A ⟶ A'` maps to `B'`, and the pushouts along `q` are compared
  let d : pushout i a ⟶ B' := pushout.desc b i' sq.w
  have hd : IsA1Equiv (dis.map d) := H _ sq.isLocBij
  let r : A' ⟶ pushout i a := pushout.inr i a
  have hr (V) : Function.Injective (r.app V) := fun x y h ↦ sq.inj_j V (by
    have e : r ≫ d = i' := pushout.inr_desc _ _ _
    rw [← e]
    exact congrArg (d.app V) h)
  have k := isA1Equiv_pushoutMap (i := r) (q := q) (i' := i') (q' := q) hr sq.inj_j
    (a := 𝟙 A') (b := d) (c := 𝟙 C) (isA1Equiv_of_isIso (dis.map (𝟙 A'))) hd
    (isA1Equiv_of_isIso (dis.map (𝟙 C)))
    ((pushout.inr_desc _ _ _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  -- the pasting isomorphism
  have p := (IsPushout.of_hasPushout i a).paste_vert (IsPushout.of_hasPushout r q)
  let e : pushout i (a ≫ q) ≅ pushout r q := (IsPushout.of_hasPushout _ _).isoIsPushout _ _ p
  have w : pushout.map i (a ≫ q) i' q b (𝟙 C) a sq.w.symm (Category.comp_id _).symm = e.hom ≫
      pushout.map r q i' q d (𝟙 C) (𝟙 A') ((pushout.inr_desc _ _ _).trans
        (Category.id_comp _).symm).symm ((Category.comp_id _).trans
          (Category.id_comp _).symm).symm := by
    refine pushout.hom_ext ?_ ?_
    · rw [IsPushout.inl_isoIsPushout_hom_assoc]
      simp [d]
    · rw [IsPushout.inr_isoIsPushout_hom_assoc]
      simp
  rw [w, Functor.map_comp]
  exact (isA1Equiv_of_isIso (dis.map e.hom)).comp k

namespace OP2.Symplectic

variable (S)

/-- The map `(e, n, w') ↦ n` on the locus `n ≠ 0` of the bundle. -/
def nBundle : bundleNP S ⟶ punctP S where
  app _ := TypeCat.ofHom fun y ↦ ⟨(Biv.zero, y.1.2.1, Vec.zero), y.2.2, rfl, rfl⟩
  naturality _ _ g := typ_ext fun _ ↦ Subtype.ext
    (Prod.ext (map_bzero (pull g.unop)).symm (Prod.ext rfl (map_vzero (pull g.unop)).symm))

/-- The *glued space*: the pushout of the bundle and `𝔸⁶ ∖ 0` along the locus `n ≠ 0`. -/
def gluedP : Pts S := pushout (bundleIncl S) (nBundle S)

/-- The pushout of the chart and `𝔸⁶ ∖ 0` along the locus `n ≠ 0` of the chart. -/
def middleP : Pts S := pushout (chartIncl S) (chartToBundleN S ≫ nBundle S)

/-- The map to the glued space. -/
def middleToGlued : middleP S ⟶ gluedP S :=
  pushout.map _ _ _ _ (chartToBundle S) (𝟙 _) (chartToBundleN S) (locSquare_bundle S).w.symm
    (Category.comp_id _).symm

/-- The pushout of the chart and the locus `n ≠ 0` of the plane. -/
def planeCover : Pts S := pushout (chartIncl S) (chartToPlaneN S)

/-- The map to the plane. -/
def coverToPlane : planeCover S ⟶ planeP S :=
  pushout.desc (chartToPlane S) (planeIncl S) (locSquare_plane S).w

/-- The map that forgets all but `n` on the locus `n ≠ 0` of the plane. -/
def coverToMiddle : planeCover S ⟶ middleP S :=
  pushout.map _ _ _ _ (𝟙 _) (nMap S) (𝟙 _) rfl rfl

variable {S}

/-- *The plane is A¹-equivalent to the glued space*: the three maps of the zigzag
`plane ⟵ cover ⟶ middle ⟶ glued` are A¹-equivalences. -/
theorem plane_equiv_glued (H : NisnevichLocal S) :
    IsA1Equiv (dis.map (coverToPlane S)) ∧ IsA1Equiv (dis.map (coverToMiddle S)) ∧
      IsA1Equiv (dis.map (middleToGlued S)) :=
  ⟨H _ (locSquare_plane S).isLocBij,
    isA1Equiv_pushoutMap (locSquare_plane S).inj_i (locSquare_plane S).inj_i
      (isA1Equiv_of_isIso (dis.map (𝟙 _))) (isA1Equiv_of_isIso (dis.map (𝟙 _)))
      (isA1Equiv_nMap H) rfl rfl,
    isA1Equiv_pushout_excision H (locSquare_bundle S) (nBundle S)⟩

end OP2.Symplectic

end AtlasOfSpheres

end
