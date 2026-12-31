import AtlasOfSpheres.Theory.Motivic.NisnevichPoint
import AtlasOfSpheres.Theory.Motivic.SquareSieve

/-!
# Locally bijective maps are A¹-equivalences

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`nisnevichLocal`: over every base scheme `S`, a map of presheaves of sets on the smooth,
quasi-compact, separated `S`-schemes that is bijective locally for the Nisnevich topology is an
A¹-equivalence. The localization inverts only the maps of the elementary distinguished squares, of
the empty scheme and of the affine lines; so for presheaves of sets the squares suffice for the
topology. Nothing is said about locally weak equivalences of simplicial presheaves. There is no
hypothesis on `S`; as everywhere on this site, separated means separated over `Spec ℤ`, which over
a base that is not separated is not the relative condition.

The heart is `goodSieve_of_nisCover`: every covering sieve `T` of `X` is good. By Zorn's lemma there
is a maximal open `O ⊆ X` over which `T` is good. If `O ≠ X`, take a generic point `x` of `X ∖ O`
and an étale `p : V ⟶ X` in `T` with a single point over `x`, of the same residue field. Near `x`
all points outside `O` are clean for `p`, so over a quasi-compact scheme mapping to a slightly
larger open set, `p` and a quasi-compact open mapping to `O` form a distinguished square.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MorphismProperty Opposite
open TauCeti.AlgebraicGeometry.Scheme
open AtlasOfSpheres.SPsh

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

-- As for `eq_top_of_mem_smNisnevichTopology`: `Sieve.overEquiv` of the forgetful functor's object
-- is matched only by unfolding a type.
set_option backward.isDefEq.respectTransparency.types false in
/-- A covering sieve has, at every point `x`, an étale member with a single point over `x`, which
has the same residue field. -/
lemma NisCover.exists_chart {X : SmFtSite S} {T : Sieve X} (hT : NisCover T) (x : X.obj.left) :
    ∃ (V : SmFtSite S) (p : V ⟶ X) (y : V.obj.left), T p ∧ Etale p.hom.left ∧
      p.hom.left y = x ∧ (∀ v, p.hom.left v = p.hom.left y → v = y) ∧
      IsIso (p.hom.left.residueFieldMap y) := by
  rw [NisCover, smNisnevichTopology, Functor.mem_restrictedTopology_iff,
    GrothendieckTopology.mem_over_iff, mem_nisnevichTopology_iff] at hT
  obtain ⟨R, hR, hle⟩ := hT
  obtain ⟨ι, W, f, rfl⟩ := R.exists_eq_ofArrows
  have hf := ofArrows_mem_nisnevichPrecoverage_iff.1 hR
  obtain ⟨i, w, hw, hiso⟩ := hf.exists_isIso x
  have hfi : Etale (f i) := hf.etale i
  have hmem := hle _ _ (Presieve.ofArrows.mk i)
  rw [Sieve.overEquiv_iff] at hmem
  obtain ⟨Z, h, l, ⟨Z', h', l', hT', fac'⟩, fac⟩ := hmem
  have e₁ : f i = l.left ≫ h.left := congrArg (·.left) fac
  have e₂ : h.left = l'.left ≫ h'.hom.left := congrArg (fun z : Z ⟶ _ ↦ z.left) fac'
  obtain ⟨A, hA, hwA, huniq⟩ := exists_affine_unique (f i) w
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  have : IsAffine A := hA
  have hsm : Smooth X.obj.hom := X.obj.prop
  have hp : Etale (A.ι ≫ f i) := inferInstance
  have hs : Smooth ((A.ι ≫ f i) ≫ X.obj.hom) := inferInstance
  let V : SmFtSite S := SmFtSite.mk' ((A.ι ≫ f i) ≫ X.obj.hom)
  let q : V ⟶ X := SmFtSite.homMk (A.ι ≫ f i) rfl
  have hZ : l.left ≫ Z.hom = f i ≫ X.obj.hom := Over.w l
  have hZ' : l'.left ≫ Z'.obj.hom = Z.hom := MorphismProperty.Over.w l'
  let k : V ⟶ Z' := SmFtSite.homMk (A.ι ≫ l.left ≫ l'.left) (by
    change (A.ι ≫ l.left ≫ l'.left) ≫ Z'.obj.hom = (A.ι ≫ f i) ≫ X.obj.hom
    rw [Category.assoc, Category.assoc, Category.assoc, hZ', hZ])
  have hkq : k ≫ h' = q := SmFtSite.hom_ext (by
    change (A.ι ≫ l.left ≫ l'.left) ≫ h'.hom.left = A.ι ≫ f i
    rw [Category.assoc, Category.assoc, ← e₂, ← e₁])
  have hι (a : A) : (A.ι ≫ f i) a = f i a.1 := rfl
  refine ⟨V, q, ⟨w, hwA⟩, hkq ▸ T.downward_closed hT' k, hp, hw, fun v hv ↦ ?_, ?_⟩
  · exact Subtype.ext (huniq v.1 v.2 hv)
  · change IsIso ((A.ι ≫ f i).residueFieldMap ⟨w, hwA⟩)
    rw [Scheme.residueFieldMap_comp]
    exact IsIso.comp_isIso' hiso inferInstance

/-- The distinguished square over a quasi-compact scheme `Y` of a map `f : Y ⟶ X`, an étale
`p : V ⟶ X` and a quasi-compact open `U` of `Y` outside of which `f` has clean values. -/
def cleanSquare {X V Y : SmFtSite S} (p : V ⟶ X) [Etale p.hom.left] (f : Y ⟶ X)
    (U : Y.obj.left.Opens) (hU : IsCompact (U : Set Y.obj.left))
    (hc : ∀ y ∉ U, Clean p.hom.left (f.hom.left y)) : SmFtSite.DistSquare S :=
  haveI : CompactSpace Y.obj.left := Y.property.1
  haveI : Y.obj.left.IsSeparated := Y.property.2
  haveI : CompactSpace V.obj.left := V.property.1
  haveI : V.obj.left.IsSeparated := V.property.2
  haveI : X.obj.left.IsSeparated := X.property.2
  haveI h₁ : CompactSpace U := isCompact_iff_compactSpace.1 hU
  haveI h₂ : CompactSpace ↥(pullback p.hom.left f.hom.left) :=
    compactSpace_pullback_of_compactSpace p.hom.left f.hom.left
  { X := Y
    Q :=
      { U := U
        V := pullback p.hom.left f.hom.left
        j := U.ι
        p := pullback.snd p.hom.left f.hom.left
        isIso_pullback_snd := by
          rw [← pullbackLeftPullbackSndIso_hom_snd]
          refine IsIso.comp_isIso' inferInstance (isIso_pullback_snd_of_clean _ _ fun z ↦ ?_)
          refine hc _ fun hz ↦ ?_
          have := (Scheme.IdealSheafData.mem_range_subschemeι_vanishingIdeal_opensRange_compl_iff
            U.ι _).1 ⟨z, rfl⟩
          rw [Scheme.Opens.range_ι] at this
          exact this hz }
    compactSpace_U := h₁
    compactSpace_V := h₂
    compactSpace_W := compactSpace_pullback_of_compactSpace _ _
    isSeparated_V := isSeparated_pullback p.hom.left f.hom.left }

/-- *Every Nisnevich covering sieve is good.* -/
theorem goodSieve_of_nisCover (X : SmFtSite S) (T : Sieve X) (hT : NisCover T) : GoodSieve T := by
  have : CompactSpace X.obj.left := X.property.1
  have : X.obj.left.IsSeparated := X.property.2
  let P (O : X.obj.left.Opens) : Prop := ∀ ⦃Y : SmFtSite S⦄ (f : Y ⟶ X),
    (∀ y, f.hom.left y ∈ O) → GoodSieve (T.pullback f)
  obtain ⟨O, hO⟩ : ∃ O, Maximal (· ∈ {O | P O}) O := by
    refine zorn_le₀ _ fun c hc hch ↦ ?_
    rcases c.eq_empty_or_nonempty with rfl | hne
    · refine ⟨⊥, fun Y f hf ↦ ?_, fun _ h ↦ h.elim⟩
      have : IsEmpty Y.obj.left := ⟨fun y ↦ (hf y).elim⟩
      exact goodSieve_of_isEmpty _
    · refine ⟨sSup c, fun Y f hf ↦ ?_, fun _ h ↦ le_sSup h⟩
      have : CompactSpace Y.obj.left := Y.property.1
      have : Nonempty c := hne.to_subtype
      obtain ⟨O, hO⟩ := (isCompact_range f.hom.left.continuous).elim_directed_cover
        (fun O : c ↦ (O.1 : Set X.obj.left)) (fun O ↦ O.1.2)
        (by
          rintro _ ⟨y, rfl⟩
          obtain ⟨O, hO, h⟩ := Opens.mem_sSup.1 (hf y)
          exact Set.mem_iUnion.2 ⟨⟨O, hO⟩, h⟩)
        (hch.directed.mono_comp _ (fun _ _ h ↦ h))
      exact hc O.2 f fun y ↦ hO ⟨y, rfl⟩
  suffices h : O = ⊤ by
    have := hO.prop (𝟙 X) fun y ↦ h ▸ trivial
    rwa [Sieve.pullback_id] at this
  by_contra hne
  obtain ⟨x, hx, hgen⟩ := exists_generic O.2.isClosed_compl (by
    by_contra h
    refine hne (Opens.ext ?_)
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact Set.compl_empty_iff.1 h)
  obtain ⟨V, p, y, hTp, hp, rfl, huniq, hiso⟩ := hT.exists_chart x
  have : CompactSpace V.obj.left := V.property.1
  have : V.obj.left.IsSeparated := V.property.2
  have hclean := clean_of_unique p.hom.left y huniq
  obtain ⟨W, hWo, hWc, hW⟩ := exists_unclean p.hom.left
  obtain ⟨N, hN, hxN, h⟩ := exists_nhds_disjoint_of_generic_scheme O.2.isClosed_compl hWo hWc hx
    hgen ((hW _).1 hclean).2
  -- near `x`, the points outside `O` are clean
  let N' : X.obj.left.Opens := ⟨N, hN⟩ ⊓ ⟨Set.range p.hom.left, p.hom.left.isOpenMap.isOpen_range⟩
  have hcl (z) (hz : z ∈ N') (hzO : z ∉ O) : Clean p.hom.left z :=
    (hW z).2 ⟨hz.2, h z hz.1 hzO⟩
  refine hx (hO.le_of_ge (y := O ⊔ N') (fun Y f hf ↦ ?_) le_sup_left
    (Opens.mem_sup.2 (Or.inr ⟨hxN, y, rfl⟩)))
  have : CompactSpace Y.obj.left := Y.property.1
  have : Y.obj.left.IsSeparated := Y.property.2
  have : QuasiCompact f.hom.left := quasiCompact_of_compactSpace _
  -- the points of `Y` with values that are not clean form a compact set over `O`
  have hK : IsCompact (f.hom.left ⁻¹' W ∪ (f.hom.left ⁻¹' Set.range p.hom.left)ᶜ) :=
    (f.hom.left.isCompact_preimage (U := ⟨W, hWo⟩) hWc).union
      ((p.hom.left.isOpenMap.isOpen_range.preimage f.hom.left.continuous).isClosed_compl.isCompact)
  obtain ⟨U, hUc, hUo, hKU, hUO⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between hK
    (O.2.preimage f.hom.left.continuous) (by
      intro z hz
      by_contra hzO
      have hc := (hW _).1 (hcl _ ((Opens.mem_sup.1 (hf z)).resolve_left hzO) hzO)
      exact hz.elim hc.2 (fun h ↦ h hc.1))
  let D := cleanSquare p f ⟨U, hUo⟩ hUc fun z hz ↦ (hW _).2
    ⟨by by_contra h; exact hz (hKU (Or.inr h)), fun h ↦ hz (hKU (Or.inl h))⟩
  let f' : D.X ⟶ X := f
  change GoodSieve (T.pullback f')
  refine GoodSieve.of_square D ?_ ?_
  · rw [← Sieve.pullback_comp]
    exact hO.prop _ fun z ↦ hUO z.2
  · rw [← Sieve.pullback_comp]
    let q : D.V ⟶ V := SmFtSite.homMk (pullback.fst p.hom.left f.hom.left) (by
      have h₁ : p.hom.left ≫ X.obj.hom = V.obj.hom := MorphismProperty.Over.w p.hom
      have h₂ : f.hom.left ≫ X.obj.hom = Y.obj.hom := MorphismProperty.Over.w f.hom
      change pullback.fst p.hom.left f.hom.left ≫ V.obj.hom =
        pullback.snd p.hom.left f.hom.left ≫ Y.obj.hom
      rw [← h₁, ← h₂, pullback.condition_assoc])
    have hq : q ≫ p = D.p ≫ f' := SmFtSite.hom_ext pullback.condition
    have : T.pullback (D.p ≫ f') = ⊤ := Sieve.id_mem_iff_eq_top.1 (by
      change T (𝟙 _ ≫ D.p ≫ f')
      rw [Category.id_comp, ← hq]
      exact T.downward_closed hTp q)
    rw [this]
    exact goodSieve_top _

/-- *Locally bijective maps are A¹-equivalences*, over every base scheme. -/
theorem nisnevichLocal (S : Scheme.{u}) : NisnevichLocal S :=
  isA1Equiv_of_goodSieves goodSieve_of_nisCover

end AtlasOfSpheres

end
