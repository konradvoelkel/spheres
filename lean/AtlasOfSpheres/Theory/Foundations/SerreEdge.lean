import TauCeti.AlgebraicTopology.Singular.Fibration.BaseRow
import TauCeti.Algebra.Homology.SpectralSequence.NextPage

/-!
# The edge of the Serre spectral sequence along the base

Let `p : E → B` be a Serre fibration with path-connected fibres over a CW complex. On the row of
the homology of the base, the projection onto the Serre spectral sequence of the identity of `B`
(`TauCeti.TopCat.serreSpectralSequenceProj`) is an isomorphism on the second page. No differential
arrives in this row, so the projection stays a monomorphism on all later pages. On the abutment it
is the map `p_* : H_n(E) → H_n(B)`. So if `p_*` is zero in degree `n`, nothing of the classical
`E²_{n,0} = H_n(B)` survives.

## Main results

* `AtlasOfSpheres.Gysin.mono_serreSpectralSequenceProj_hom_f`: the projection is a monomorphism on
  the row of the base, on every page from the second on.
* `AtlasOfSpheres.Gysin.isZero_serreSpectralSequence_page_X_of_map_eq_zero`: if `p_* = 0` on `H_n`,
  the position `(n, 0)` vanishes on the late pages.

*Generality.* Any ring of coefficients. The first result holds over a relative CW complex; the
second needs `B` itself to be a CW complex, because it compares with the homology of `B`.

## References

* J.-P. Serre, _Homologie singulière des espaces fibrés. Applications_, Ann. of Math. 54 (1951),
  425–505, Chapter II. No statement was read for this file; the argument is the standard one.
-/

open CategoryTheory Limits Set Topology Topology.RelCWComplex TauCeti TauCeti.TopCat
  AlgebraicTopology

universe u

namespace AtlasOfSpheres.Gysin

noncomputable section

section Mono

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] (R : Type u) [Ring R]
  {C D : Set B} [RelCWComplex C D]

/-- *The projection onto the base is injective on the row of the base.* For a Serre fibration with
path-connected fibres, the map from its Serre spectral sequence to that of the identity of the base
is a monomorphism at the classical position `(k, 0)` of every page from the second on: no
differential arrives there, so each page is a subobject of the one before. -/
theorem mono_serreSpectralSequenceProj_hom_f (hp : serreFibrations p)
    (hconn : ∀ b ∈ C, PathConnectedSpace (p.fiber b)) (pq : ℤ × ℤ) (hpq : pq.1 + 2 * pq.2 = -1)
    (r : ℤ) (hr : 3 ≤ r) :
    Mono (((serreSpectralSequenceProj p R C).hom r).f pq) := by
  induction r, hr using Int.leInduction with
  | base =>
    have := isIso_serreSpectralSequenceProj_hom_three_f R hp hconn pq hpq
    infer_instance
  | succ r hr ih =>
    let pq₀ := (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).prev pq
    have hin {E' : _root_.TopCat.{u}} {p' : E' ⟶ B} (hp' : serreFibrations p') :
        ((serreSpectralSequence C p' R).page r).d pq₀ pq = 0 := by
      by_cases h : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel pq₀ pq
      · refine IsZero.eq_of_src ((serreSpectralSequence C p' R).isZero_page_X_of_le le_rfl
          (isZero_serreSpectralSequence_page_two_X hp' R C pq₀ ?_) r (by lia)) _ _
        have h' := h
        rw [ComplexShape.up'_Rel] at h'
        have h₁ := congrArg Prod.fst h'
        have h₂ := congrArg Prod.snd h'
        simp only [Prod.fst_add, Prod.snd_add] at h₁ h₂
        lia
      · exact ((serreSpectralSequence C p' R).page r).shape _ _ h
    have hc := SpectralSequence.Hom.comm_nextPageXToPageX (pq := pq) (pq₀ := pq₀) _ r (r + 1) rfl
      (by lia) rfl (hin hp) (serreSpectralSequenceProj p R C) (hin (MorphismProperty.id_mem _ B))
    have : Mono (((serreSpectralSequenceProj p R C).hom (r + 1)).f pq ≫
        SpectralSequence.nextPageXToPageX (serreSpectralSequence C (𝟙 B) R) r (r + 1) rfl (by lia)
          (pq := pq) (pq₀ := pq₀) rfl (hin (MorphismProperty.id_mem _ B))) := by
      rw [hc]
      exact mono_comp _ _
    exact mono_of_mono _ (SpectralSequence.nextPageXToPageX (serreSpectralSequence C (𝟙 B) R) r
      (r + 1) rfl _ (pq := pq) (pq₀ := pq₀) rfl (hin (MorphismProperty.id_mem _ B)))

end Mono

section Vanishing

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} [T2Space B] (R : Type u) [Ring R]
  [CWComplex (univ : Set B)]

variable (p) in
/-- The map of the filtered chains of `E` to those of `B` induced by `p`, as a morphism of spectral
objects. Its morphism of spectral sequences is `TauCeti.TopCat.serreSpectralSequenceProj`. -/
def serreSpectralObjectProj : serreSpectralObject univ p R ⟶ serreSpectralObject univ (𝟙 B) R :=
  CochainComplex.spectralObjectMap (chainFiltrationMap
    (𝟙 ((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)))
    (monotone_preimageSkeleton (C := univ) p) (monotone_preimageSkeleton (C := univ) (𝟙 B)) p
    (mapsTo_preimageSkeleton (C := univ) p fun _ ↦ rfl))

/-- If `p` is zero on `H_n`, it is zero on the graded piece `F_n H_n / F_{n-1} H_n`. -/
lemma abutmentGradedMap_serreSpectralObjectProj_eq_zero (n : ℕ)
    (h0 : ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map p = 0)
    (b m : ℤ) (hb : b = n - 1) (hm : m = -n) :
    Abelian.SpectralObject.abutmentGradedMap (serreSpectralObjectProj p R) b m = 0 := by
  subst hb hm
  have h1 := Abelian.SpectralObject.abutmentFiltrationι_naturality (serreSpectralObjectProj p R)
    ((n : ℤ) - 1 + 1) (-n)
  have h2 := chainFiltrationAbutmentIso_hom_naturality
    (𝟙 ((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)))
    (monotone_preimageSkeleton (C := univ) p) (monotone_preimageSkeleton (C := univ) (𝟙 B)) p
    (mapsTo_preimageSkeleton (C := univ) p fun _ ↦ rfl) n
  have h3 : HomologicalComplex.homologyMap
      (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map p ≫
        NatTrans.app
          (𝟙 ((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R))) B) n =
      0 := by
    rw [NatTrans.id_app, Category.comp_id]
    exact h0
  rw [h3, comp_zero] at h2
  rw [← cancel_mono (cokernelSerreSpectralObjectIdAbutmentFiltrationMapIso R n _ _ rfl rfl).hom,
    ← cancel_epi (cokernel.π _), zero_comp, comp_zero,
    Abelian.SpectralObject.π_abutmentGradedMap_assoc,
    π_cokernelSerreSpectralObjectIdAbutmentFiltrationMapIso_hom, eqToHom_refl, Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) h1).trans <|
    (Category.assoc _ _ _).trans <| (congrArg _ h2).trans comp_zero

/-- *Nothing survives on the row of the base in a degree where `p_*` is zero.* If
`p_* : H_n(E) → H_n(B)` vanishes, the classical position `(n, 0)` of the Serre spectral sequence is
zero on all pages numbered `n + 3` or higher. -/
theorem isZero_serreSpectralSequence_page_X_of_map_eq_zero (hp : serreFibrations p)
    (hconn : ∀ b, PathConnectedSpace (p.fiber b)) (n : ℕ)
    (h0 : ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map p = 0)
    (pq : ℤ × ℤ) (hb : pq.2 = n - 1) (ha : pq.1 + pq.2 = -n) (r : ℤ) (hr : n + 3 ≤ r) :
    IsZero (((serreSpectralSequence univ p R).page r).X pq) := by
  have hmono := mono_serreSpectralSequenceProj_hom_f (C := univ) R hp (fun b _ ↦ hconn b) pq
    (by lia) r (by lia)
  let e := serreSpectralSequencePageXIsoGraded hp R (K := univ) (subset_univ _) r (by lia) pq
    (by lia) (by lia)
  let e' := serreSpectralSequencePageXIsoGraded (MorphismProperty.id_mem _ B) R (K := univ)
    (subset_univ _) r (by lia) pq (by lia) (by lia)
  have hK {E' : _root_.TopCat.{u}} (p' : E' ⟶ B) (S : Set E') (hS : IsCompact S) :
      ∃ q, S ⊆ preimageSkeleton univ p' q :=
    exists_subset_preimageSkeleton_of_isCompact p'.hom.continuous (subset_univ _) hS
  have hv {E' : _root_.TopCat.{u}} {p' : E' ⟶ B} (hp' : serreFibrations p') (i : ℤ)
      (hi : pq.2 + r - 1 ≤ i) := isZero_homology_cokernel_singularChainFiltration
        (ModuleCat.of R R)
        (monotone_preimageSkeleton (C := univ) p' (Int.le_add_one (le_refl i))) (pq.1 + pq.2 - 1)
        fun k hk ↦
          isZero_singularHomology_preimageSkeleton_succ hp' R i k (by lia)
  have hnat : ((serreSpectralSequenceProj p R univ).hom r).f pq ≫ e'.hom =
      e.hom ≫ Abelian.SpectralObject.abutmentGradedMap (serreSpectralObjectProj p R) pq.2
        (pq.1 + pq.2) :=
    CochainComplex.filtrationSpectralSequencePageXIsoGradedOfExhaustive_hom_naturality
      (hFex := exists_mem_range_singularChainFiltration_arrow _ (monotone_preimageSkeleton p)
        (hK p) _)
      (hGex := exists_mem_range_singularChainFiltration_arrow _ (monotone_preimageSkeleton (𝟙 B))
        (hK (𝟙 B)) _)
      (hF₃ := hv hp) (hG₃ := hv (MorphismProperty.id_mem _ B)) ..
  have hgr := abutmentGradedMap_serreSpectralObjectProj_eq_zero R n h0 pq.2 (pq.1 + pq.2) hb ha
  rw [hgr, comp_zero] at hnat
  have hz : ((serreSpectralSequenceProj p R univ).hom r).f pq = 0 := by
    rw [← cancel_mono e'.hom, hnat, zero_comp]
  exact IsZero.of_mono_eq_zero _ hz

end Vanishing

end

end AtlasOfSpheres.Gysin
