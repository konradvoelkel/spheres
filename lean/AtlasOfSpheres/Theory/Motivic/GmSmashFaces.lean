import AtlasOfSpheres.Theory.Motivic.GmSmashCompare
import AtlasOfSpheres.Theory.Motivic.GmClopen

/-!
# The local model of `𝔾ₘ^{∧q}` over `𝔾ₘ^b × V`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

* `eq_one_of_unitsMap_gmProd`: an invertible function on `𝔾ₘ × Y` that is `1` on the unit section
  and on `𝔾ₘ × Y'`, for a nonempty `Y' ⟶ Y`, is `1`, for a connected smooth `Y` over a field.
* `GmFace`: the unit sections `𝔾ₘ^b × V ⟶ 𝔾ₘ^{b+1} × V`, one for each coordinate.
* `gmSmashModel_eq_point_of_faces`: a section of `Q_q` over `𝔾ₘ^b × V` that is the base point on
  each of the `b` unit sections is the base point, for `b > q` and a connected `V`.

Such a section is the base point or a tuple of `q` units other than `1`. On each unit section one
of them is `1`. A unit that is `1` on two unit sections is `1`, so `q` units serve at most `q`
sections. The proof (`exists_eq_one_of_faces`) is an induction on `b` that takes away the units
that are `1` on the outer unit section, so the coordinates are never permuted.

## References

None was read for this file; the argument is ours.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

noncomputable section

namespace AtlasOfSpheres

variable {k : Type u} [Field k]

local notation "𝒮" => Spec (CommRingCat.of k)

/-- `𝔾ₘ × V` is connected if `V` is. -/
instance SmFtSite.connectedSpace_gmProd (V : SmFtSite 𝒮) [ConnectedSpace V.scheme] :
    ConnectedSpace ((SmFtSite.gmProd 𝒮).obj V).scheme := by
  have hred : AlgebraicGeometry.IsReduced V.scheme :=
    have := isDomain_stalk_of_smooth k V.str
    isReduced_of_isReduced_stalk _
  obtain ⟨x₀⟩ := (inferInstance : Nonempty V.scheme)
  have : Nonempty ((SmFtSite.gmProd 𝒮).obj V).scheme := ⟨gmSec V.str x₀⟩
  have : PreconnectedSpace ((SmFtSite.gmProd 𝒮).obj V).scheme := by
    refine preconnectedSpace_iff_clopen.2
      fun (Z : Set ↥(pullback (gmScheme 𝒮).hom V.str)) hZ ↦ ?_
    rcases isClopen_iff.1 (hZ.preimage (gmSec V.str).continuous) with h | h
    · exact .inl (eq_empty_of_isClopen_gm V.str hZ h)
    · refine .inr (Set.compl_empty_iff.1 (eq_empty_of_isClopen_gm V.str hZ.compl ?_))
      exact (congrArg compl h).trans Set.compl_univ
  exact ⟨‹_›⟩

/-- The pullback of units along a commutative square of maps `𝔾ₘ × X ⟶ 𝔾ₘ × Z`. -/
lemma unitsMap_gmMap_comm {S X Y Y' Z : Scheme.{u}} {fX : X ⟶ S} {fY : Y ⟶ S} {fY' : Y' ⟶ S}
    {fZ : Z ⟶ S} {g : X ⟶ Y} {h : Y ⟶ Z} {g' : X ⟶ Y'} {h' : Y' ⟶ Z} (wg : g ≫ fY = fX)
    (wh : h ≫ fZ = fY) (wg' : g' ≫ fY' = fX) (wh' : h' ≫ fZ = fY') (e : g ≫ h = g' ≫ h')
    (v : Γ(pullback (gmScheme S).hom fZ, ⊤)ˣ) :
    unitsMap (gmMap fX fY g wg) (unitsMap (gmMap fY fZ h wh) v) =
      unitsMap (gmMap fX fY' g' wg') (unitsMap (gmMap fY' fZ h' wh') v) := by
  have e' : gmMap fX fY g wg ≫ gmMap fY fZ h wh = gmMap fX fY' g' wg' ≫ gmMap fY' fZ h' wh' := by
    apply pullback.hom_ext
    · simp
    · simp [e]
  rw [← unitsMap_comp, e', unitsMap_comp]

/-- An invertible function on `𝔾ₘ × Y` that is `1` over a nonempty open subscheme of `Y` is `1`,
for a connected smooth `Y`. -/
lemma eq_one_of_unitsMap_gmMap {Y : SmFtSite 𝒮} [ConnectedSpace Y.scheme] {U : Scheme.{u}}
    [Nonempty U] (m : U ⟶ Y.scheme) [hm : IsOpenImmersion m]
    (v : Γ(pullback (gmScheme 𝒮).hom Y.str, ⊤)ˣ)
    (h : unitsMap (gmMap (m ≫ Y.str) Y.str m rfl) v = 1) : v = 1 := by
  have hopen : IsOpenImmersion (gmMap (m ≫ Y.str) Y.str m rfl) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_gmMap _ _ m rfl).flip hm
  obtain ⟨b⟩ := (inferInstance : Nonempty U)
  let x : ↥(pullback (gmScheme 𝒮).hom (m ≫ Y.str)) := gmSec (m ≫ Y.str) b
  refine eq_one_of_unitLocus_nonempty (V := (SmFtSite.gmProd 𝒮).obj Y)
    ⟨gmMap (m ≫ Y.str) Y.str m rfl x, ?_⟩
  have hst := Scheme.Hom.germ_stalkMap_apply (gmMap (m ≫ Y.str) Y.str m rfl) ⊤ x trivial v.val
  have hone' : (gmMap (m ≫ Y.str) Y.str m rfl).appTop v.val = 1 := congrArg Units.val h
  have hinj : Function.Injective ((gmMap (m ≫ Y.str) Y.str m rfl).stalkMap x) :=
    (ConcreteCategory.bijective_of_isIso _).1
  refine hinj (hst.trans ?_)
  exact (congrArg _ hone').trans ((map_one _).trans (map_one _).symm)

/-- An invertible function on `𝔾ₘ × Y` is `1` if it is `1` over the part of an affine open subscheme
`Spec A` where some `a` is invertible, for an `a` that is invertible at some point. -/
lemma eq_one_of_unitsMap_away {Y : SmFtSite 𝒮} [ConnectedSpace Y.scheme] {A K : CommRingCat.{u}}
    [Nontrivial K] (j : Spec A ⟶ Y.scheme) [hj : IsOpenImmersion j]
    (v : Γ(pullback (gmScheme 𝒮).hom Y.str, ⊤)ˣ) (a : A) (φ : A ⟶ K) (hu : IsUnit (φ.hom a))
    (h : ∀ (B : CommRingCat.{u}) (β : A ⟶ B), IsUnit (β.hom a) →
      unitsMap (gmMap (Spec.map β ≫ j ≫ Y.str) (j ≫ Y.str) (Spec.map β) rfl)
        (unitsMap (gmMap (j ≫ Y.str) Y.str j rfl) v) = 1) : v = 1 := by
  let B : CommRingCat.{u} := CommRingCat.of (Localization.Away a)
  let β : A ⟶ B := CommRingCat.ofHom (algebraMap A (Localization.Away a))
  have hβ : IsOpenImmersion (Spec.map β) :=
    inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap A (Localization.Away a)))))
  let m : Spec B ⟶ Y.scheme := Spec.map β ≫ j
  have hB := h B β (IsLocalization.Away.algebraMap_isUnit a)
  have hm : IsOpenImmersion m := inferInstance
  have hB' : unitsMap (gmMap (m ≫ Y.str) Y.str m rfl) v = 1 := by
    have e : gmMap (m ≫ Y.str) Y.str m rfl =
        gmMap (m ≫ Y.str) (j ≫ Y.str) (Spec.map β) (Category.assoc _ _ _).symm ≫
          gmMap (j ≫ Y.str) Y.str j rfl := gmMap_comp _ _ _ _ _ _ _
    rw [e, unitsMap_comp]
    exact hB
  have hne : Nonempty (Spec B) := by
    have : Nontrivial B := by
      refine (IsLocalization.Away.lift (S := Localization.Away a) a hu).domain_nontrivial
    infer_instance
  exact eq_one_of_unitsMap_gmMap m v hB'

/-- *An invertible function on `𝔾ₘ × Y` that is `1` on the unit section and on `𝔾ₘ × Y'`, for some
nonempty `Y' ⟶ Y`, is `1`*, for a connected smooth `Y`: it is locally a power of the coordinate. -/
theorem eq_one_of_unitsMap_gmProd {Y Y' : SmFtSite 𝒮} [ConnectedSpace Y.scheme]
    [Nonempty Y'.scheme] (g : Y' ⟶ Y) (v : Γ(((SmFtSite.gmProd 𝒮).obj Y).scheme, ⊤)ˣ)
    (h₁ : unitsMap ((SmFtSite.gmUnit 𝒮).app Y).hom.left v = 1)
    (h₂ : unitsMap ((SmFtSite.gmProd 𝒮).map g).hom.left v = 1) : v = 1 := by
  have hwY : g.hom.left ≫ Y.str = Y'.str := MorphismProperty.Over.w g.hom
  revert v
  intro (v : Γ(pullback (gmScheme 𝒮).hom Y.str, ⊤)ˣ) (h₁ : unitsMap (gmSec Y.str) v = 1)
    (h₂ : unitsMap (gmMap Y'.str Y.str g.hom.left hwY) v = 1)
  have hred : AlgebraicGeometry.IsReduced Y.scheme :=
    have := isDomain_stalk_of_smooth k Y.str
    isReduced_of_isReduced_stalk _
  obtain ⟨y'⟩ := (inferInstance : Nonempty Y'.scheme)
  let 𝒰 := Y.scheme.affineOpenCover
  let i := 𝒰.openCover.idx (g.hom.left y')
  obtain ⟨p, hp⟩ := 𝒰.openCover.covers (g.hom.left y')
  let A : CommRingCat.{u} := 𝒰.X i
  let j : Spec A ⟶ Y.scheme := 𝒰.f i
  have hj : IsOpenImmersion j := 𝒰.map_prop i
  have hA : _root_.IsReduced A := by
    have : AlgebraicGeometry.IsReduced (Spec A) := isReduced_of_isOpenImmersion j
    exact (affine_isReduced_iff A).1 this
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := g.hom.left) (g := j) y' p
    hp.symm
  let P := pullback g.hom.left j
  let K : CommRingCat.{u} := P.residueField z
  let c : Spec K ⟶ P := P.fromSpecResidueField z
  let φ : A ⟶ K := Spec.preimage (c ≫ pullback.snd _ _)
  have hφ : Spec.map φ = c ≫ pullback.snd _ _ := Spec.map_preimage _
  let v' := unitsMap (gmMap (j ≫ Y.str) Y.str j rfl) v
  have hv' : unitsMap (gmSec (j ≫ Y.str)) v' = 1 := by
    rw [← unitsMap_comp, ← gmSec_naturality _ _ j rfl, unitsMap_comp]
    exact (congrArg (unitsMap j) h₁).trans (map_one _)
  obtain ⟨a, ha, hpow⟩ := exists_unitsMap_gmMap_eq_zpow A (j ≫ Y.str) v' hv'
  obtain ⟨n, hn⟩ := ha (RingHom.ker φ.hom) (RingHom.ker_isPrime _)
  have hu : IsUnit (φ.hom (a n)) := isUnit_iff_ne_zero.2 hn
  have hK := hpow n K φ (Spec.map φ ≫ j ≫ Y.str) rfl hu
  let c' : Spec K ⟶ Y'.scheme := c ≫ pullback.fst _ _
  have hcc : c' ≫ g.hom.left = Spec.map φ ≫ j := by
    rw [hφ, Category.assoc, Category.assoc, pullback.condition]
  have hw : c' ≫ Y'.str = Spec.map φ ≫ j ≫ Y.str := by
    rw [← hwY, ← Category.assoc, hcc, Category.assoc]
  have hone : unitsMap (gmMap (Spec.map φ ≫ j ≫ Y.str) (j ≫ Y.str) (Spec.map φ) rfl) v' = 1 :=
    (unitsMap_gmMap_comm rfl rfl hw hwY hcc.symm v).trans ((congrArg _ h₂).trans (map_one _))
  have hn0 : n = 0 := by
    refine gmTautUnit_zpow_injective K (Spec.map φ ≫ j ≫ Y.str) ?_
    rw [zpow_zero, ← hK, hone]
  subst hn0
  exact eq_one_of_unitsMap_away j v (a 0) φ hu fun B β hB ↦
    (hpow 0 B β _ rfl hB).trans (zpow_zero _)

/-! ## Iterated products with `𝔾ₘ` and their unit sections -/

variable (k) in
/-- `𝔾ₘ^b × V`. -/
def gmIter (V : SmFtSite 𝒮) : ℕ → SmFtSite 𝒮
  | 0 => V
  | b + 1 => (SmFtSite.gmProd 𝒮).obj (gmIter V b)

/-- The unit sections `𝔾ₘ^b × V ⟶ 𝔾ₘ^{b+1} × V`, one for each coordinate. -/
inductive GmFace (V : SmFtSite 𝒮) : ∀ b : ℕ, (gmIter k V b ⟶ gmIter k V (b + 1)) → Prop
  /-- The unit section of the outer coordinate. -/
  | outer (b : ℕ) : GmFace V b ((SmFtSite.gmUnit 𝒮).app (gmIter k V b))
  /-- The unit section of an inner coordinate. -/
  | inner {b : ℕ} {f : gmIter k V b ⟶ gmIter k V (b + 1)} (hf : GmFace V b f) :
      GmFace V (b + 1) ((SmFtSite.gmProd 𝒮).map f)

/-- The products of a connected scheme with powers of `𝔾ₘ` are connected. -/
instance connectedSpace_gmIter (V : SmFtSite 𝒮) [ConnectedSpace V.scheme] :
    ∀ b, ConnectedSpace (gmIter k V b).scheme
  | 0 => ‹_›
  | b + 1 =>
    have := connectedSpace_gmIter V b
    SmFtSite.connectedSpace_gmProd (gmIter k V b)

/-- *Fewer than `b` units on `𝔾ₘ^b × V` such that on each of the `b` unit sections one of them is
`1`: then one of them is `1`*, for a connected `V`. -/
theorem exists_eq_one_of_faces {ι : Type*} (V : SmFtSite 𝒮) [ConnectedSpace V.scheme] (b : ℕ) :
    ∀ (I : Finset ι) (t : ι → Γ((gmIter k V (b + 1)).scheme, ⊤)ˣ), I.card ≤ b →
      (∀ f, GmFace V b f → ∃ i ∈ I, unitsMap f.hom.left (t i) = 1) → ∃ i ∈ I, t i = 1 := by
  classical
  induction b with
  | zero =>
    intro I t hI h
    obtain ⟨i, hi, -⟩ := h _ (.outer 0)
    exact absurd hi (Finset.card_eq_zero.1 (Nat.le_zero.1 hI) ▸ Finset.notMem_empty i)
  | succ b ih =>
    intro I t hI h
    by_contra hne
    let s := ((SmFtSite.gmUnit 𝒮).app (gmIter k V (b + 1))).hom.left
    let I' := I.filter fun i ↦ unitsMap s (t i) ≠ 1
    obtain ⟨i₀, hi₀, h₀⟩ := h _ (.outer (b + 1))
    have hcard : I'.card < I.card := Finset.card_lt_card
      (Finset.filter_ssubset.2 ⟨i₀, hi₀, fun hn ↦ hn h₀⟩)
    obtain ⟨i, hi, hi'⟩ := ih I' (fun i ↦ unitsMap s (t i)) (by omega) fun f hf ↦ by
      obtain ⟨i, hi, h'⟩ := h _ (.inner hf)
      by_cases hs : unitsMap s (t i) = 1
      · have := connectedSpace_gmIter (k := k) V b
        have := connectedSpace_gmIter (k := k) V (b + 1)
        exact absurd ⟨i, hi, eq_one_of_unitsMap_gmProd f (t i) hs h'⟩ hne
      · refine ⟨i, Finset.mem_filter.2 ⟨hi, hs⟩, ?_⟩
        have e : f.hom.left ≫ s = ((SmFtSite.gmUnit 𝒮).app (gmIter k V b)).hom.left ≫
            ((SmFtSite.gmProd 𝒮).map f).hom.left :=
          congrArg (fun φ ↦ φ.hom.left) ((SmFtSite.gmUnit 𝒮).naturality f)
        have e' : unitsMap (f.hom.left ≫ s) (t i) =
            unitsMap (((SmFtSite.gmUnit 𝒮).app (gmIter k V b)).hom.left ≫
              ((SmFtSite.gmProd 𝒮).map f).hom.left) (t i) :=
          congrArg (fun φ ↦ unitsMap φ (t i)) e
        exact (unitsMap_comp f.hom.left s (t i)).symm.trans (e'.trans
          ((unitsMap_comp _ _ (t i)).trans ((congrArg _ h').trans (map_one _))))
    exact (Finset.mem_filter.1 hi).2 hi'

/-- Over a connected scheme a section of `Q_q` is the base point or the section of a tuple of units
other than `1`. -/
lemma gmSmashModel_normal {q : ℕ} (V : SmFtSite 𝒮) [ConnectedSpace V.scheme]
    (s : (gmSmashModel k q).obj (op V)) : s = gmSmashModel.point (op V) ∨
      ∃ t : Fin q → Γ(V.scheme, ⊤)ˣ, (∀ i, t i ≠ 1) ∧ s = gmSmashModel.ofUnits (V := op V) t := by
  obtain ⟨v, rfl⟩ := gmSmashToModel_bijective.2 s
  rcases gmSmashVertex_normal v with rfl | ⟨t, ht, rfl⟩
  · exact .inl (gmSmashToModel_point V)
  · exact .inr ⟨_, fun i hi ↦ ht i ((gmPointsEquiv_eq_one_iff _).1 hi), gmSmashToModel_vertex t⟩

/-- *A section of `Q_q` over `𝔾ₘ^b × V` that is the base point on each unit section is the base
point*, for `b > q` and a connected `V`. -/
theorem gmSmashModel_eq_point_of_faces {q b : ℕ} (hb : q ≤ b) (V : SmFtSite 𝒮)
    [ConnectedSpace V.scheme] (s : (gmSmashModel k q).obj (op (gmIter k V (b + 1))))
    (h : ∀ f, GmFace V b f → (gmSmashModel k q).map f.op s = gmSmashModel.point _) :
    s = gmSmashModel.point _ := by
  have := connectedSpace_gmIter (k := k) V b
  have := connectedSpace_gmIter (k := k) V (b + 1)
  rcases gmSmashModel_normal _ s with rfl | ⟨t, ht, rfl⟩
  · rfl
  · obtain ⟨i, -, hi⟩ := exists_eq_one_of_faces V b Finset.univ t (by simpa using hb) fun f hf ↦ by
      by_contra hne
      refine ofUnits_ne_point (k := k) (V := gmIter k V b)
        (t := fun i ↦ unitsMap f.hom.left (t i)) (fun i hi ↦ hne ⟨i, Finset.mem_univ i, hi⟩) ?_
      exact (gmSmashModel.ofUnits_naturality f.op t).symm.trans (h f hf)
    exact absurd hi (ht i)

end AtlasOfSpheres

end
