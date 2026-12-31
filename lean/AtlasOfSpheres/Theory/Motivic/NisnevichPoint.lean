import AtlasOfSpheres.Theory.Motivic.SmFtSite
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# An étale map near a generic point of a closed subset

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `p : V ⟶ X` be étale. A point `c` of `X` is *clean* for `p` (`Clean`) if it is in the image of
`p` and every point of `V ×_X V` over `c` is on the diagonal.

* `isIso_pullback_snd_of_clean`: over a scheme mapping to clean points, `p` is an isomorphism.
* `clean_of_unique`: a point with a single preimage, of the same residue field, is clean.
* `exists_unclean`: the clean points are the image of `p` without a quasi-compact open subset.
* `exists_nhds_disjoint_of_generic_scheme`: a generic point `x` of a closed subset `Z` that is not
  in a quasi-compact open subset `W` has a neighbourhood in which `Z` and `W` do not meet.

Together: if `V` is quasi-compact and separated, `X` separated, and a generic point of `Z` clean, then
all points of `Z` near it are. `goodSieve_of_nisCover` in `NisnevichSieves.lean` uses this.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry.Scheme

noncomputable section

namespace AtlasOfSpheres

/-- An element of a minimal prime `p` over `I` is nilpotent modulo `I` after localizing at `p`. -/
lemma exists_mul_pow_mem_of_mem_minimalPrimes {R : Type u} [CommRing R] {I p : Ideal R}
    (hp : p ∈ I.minimalPrimes) {f : R} (hf : f ∈ p) : ∃ y ∉ p, ∃ n : ℕ, y * f ^ n ∈ I := by
  have := hp.1.1
  by_contra! h
  obtain ⟨q, hq, hIq, hd⟩ := Ideal.exists_le_prime_disjoint I
    (p.primeCompl ⊔ Submonoid.powers f) (Set.disjoint_left.2 (by
      rintro z hz hz'
      obtain ⟨y, hy, _, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 hz'
      exact h y hy n hz))
  have hqp : q ≤ p := fun z hz ↦ by
    by_contra h'
    exact Set.disjoint_left.1 hd hz (Submonoid.mem_sup_left (show z ∈ p.primeCompl from h'))
  exact Set.disjoint_left.1 hd (hp.2 ⟨hq, hIq⟩ hqp hf)
    (Submonoid.mem_sup_right (Submonoid.mem_powers f))

/-- Near a generic point of a closed subset of a spectrum, a quasi-compact open that does not
contain the point does not meet the subset. -/
lemma exists_nhds_disjoint_of_generic {R : Type u} [CommRing R] {Z W : Set (PrimeSpectrum R)}
    (hZ : IsClosed Z) (hWo : IsOpen W) (hW : IsCompact W) {x : PrimeSpectrum R} (hx : x ∈ Z)
    (hgen : ∀ z ∈ Z, z ⤳ x → x ⤳ z) (hxW : x ∉ W) :
    ∃ N : Set (PrimeSpectrum R), IsOpen N ∧ x ∈ N ∧ ∀ z ∈ N, z ∈ Z → z ∉ W := by
  obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hZ
  have hmin : x.asIdeal ∈ I.minimalPrimes := by
    refine ⟨⟨x.2, hx⟩, fun q ⟨hq, hIq⟩ hqx ↦ ?_⟩
    exact (PrimeSpectrum.le_iff_specializes _ _).2
      (hgen ⟨q, hq⟩ hIq ((PrimeSpectrum.le_iff_specializes _ _).1 hqx))
  suffices h : ∃ N : Set (PrimeSpectrum R), IsOpen N ∧ x ∈ N ∧
      ∀ z ∈ N, z ∈ PrimeSpectrum.zeroLocus (I : Set R) → z ∉ W from h
  refine hW.induction_on (p := fun s ↦ ∃ N : Set (PrimeSpectrum R), IsOpen N ∧ x ∈ N ∧
    ∀ z ∈ N, z ∈ PrimeSpectrum.zeroLocus (I : Set R) → z ∉ s) ?_ ?_ ?_ ?_
  · exact ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ h ↦ h⟩
  · rintro s t hst ⟨N, hN, hxN, h⟩
    exact ⟨N, hN, hxN, fun z hz hz' h' ↦ h z hz hz' (hst h')⟩
  · rintro s t ⟨N, hN, hxN, h⟩ ⟨N', hN', hxN', h'⟩
    exact ⟨N ∩ N', hN.inter hN', ⟨hxN, hxN'⟩, fun z hz hz' h₁ ↦
      h₁.elim (h z hz.1 hz') (h' z hz.2 hz')⟩
  · intro w hw
    obtain ⟨_, ⟨f, rfl⟩, hwf, hfW⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hw hWo
    have hf : f ∈ x.asIdeal := by
      by_contra h
      exact hxW (hfW h)
    obtain ⟨y, hy, n, hn⟩ := exists_mul_pow_mem_of_mem_minimalPrimes hmin hf
    refine ⟨_, mem_nhdsWithin_of_mem_nhds ((PrimeSpectrum.basicOpen f).2.mem_nhds hwf),
      PrimeSpectrum.basicOpen y, (PrimeSpectrum.basicOpen y).2, hy, fun z hzy hz hzf ↦ ?_⟩
    rcases z.2.mem_or_mem (hz hn) with h | h
    · exact hzy h
    · exact hzf (z.2.mem_of_pow_mem _ h)

/-- The same on a quasi-separated scheme. -/
lemma exists_nhds_disjoint_of_generic_scheme {X : Scheme.{u}} [QuasiSeparatedSpace X] {Z W : Set X}
    (hZ : IsClosed Z) (hWo : IsOpen W) (hW : IsCompact W) {x : X} (hx : x ∈ Z)
    (hgen : ∀ z ∈ Z, z ⤳ x → x ⤳ z) (hxW : x ∉ W) :
    ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∀ z ∈ N, z ∈ Z → z ∉ W := by
  obtain ⟨_, ⟨A, hA, rfl⟩, hxA, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have := hA.isOpenImmersion_fromSpec
  have he : Topology.IsOpenEmbedding hA.fromSpec := hA.fromSpec.isOpenEmbedding
  have hr : Set.range hA.fromSpec = A := hA.range_fromSpec
  obtain ⟨x', rfl⟩ : x ∈ Set.range hA.fromSpec := hr ▸ hxA
  have hc : IsCompact (hA.fromSpec ⁻¹' W) := by
    have h₁ : IsCompact (W ∩ A) :=
      QuasiSeparatedSpace.inter_isCompact _ _ hWo hW A.2 hA.isCompact
    rw [← Set.preimage_inter_range, hr]
    exact he.isInducing.isCompact_preimage' h₁ (hr ▸ Set.inter_subset_right)
  obtain ⟨N, hN, hxN, h⟩ := exists_nhds_disjoint_of_generic
    (hZ.preimage he.continuous) (hWo.preimage he.continuous) hc (x := x') hx
    (fun z hz hzx ↦ he.isInducing.specializes_iff.1 (hgen _ hz (hzx.map he.continuous))) hxW
  refine ⟨hA.fromSpec '' N, he.isOpenMap _ hN, ⟨x', hxN, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ hz' hz''
  exact h z hz hz' hz''

variable {V X : Scheme.{u}} (p : V ⟶ X)

/-- A point is *clean* for `p` if it is in the image and `V ×_X V` is the diagonal over it. -/
def Clean (c : X) : Prop :=
  c ∈ Set.range p ∧ ∀ t : ↥(pullback p p), (pullback.fst p p ≫ p) t = c →
    t ∈ Set.range (pullback.diagonal p)

/-- Over a scheme mapping to clean points, an étale morphism is an isomorphism. -/
lemma isIso_pullback_snd_of_clean [Etale p] {Y : Scheme.{u}} (h : Y ⟶ X)
    (hc : ∀ y, Clean p (h y)) : IsIso (pullback.snd p h) := by
  have : Mono (pullback.snd p h) := by
    refine ⟨fun {A} a b hab ↦ ?_⟩
    have w : (a ≫ pullback.fst p h) ≫ p = (b ≫ pullback.fst p h) ≫ p := by
      rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hab]
    let l : A ⟶ pullback p p := pullback.lift _ _ w
    have hl : Set.range l ⊆ Set.range (pullback.diagonal p) := by
      rintro _ ⟨t, rfl⟩
      refine (hc ((a ≫ pullback.snd p h) t)).2 _ ?_
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.lift_fst_assoc,
        Category.assoc, pullback.condition, Category.assoc]
    have h₁ := IsOpenImmersion.lift_fac (pullback.diagonal p) l hl
    have h₂ : a ≫ pullback.fst p h = b ≫ pullback.fst p h := by
      refine (pullback.lift_fst _ _ w).symm.trans (Eq.trans ?_ (pullback.lift_snd _ _ w))
      change l ≫ _ = l ≫ _
      rw [← h₁, Category.assoc, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd]
    exact pullback.hom_ext h₂ hab
  have : IsOpenImmersion (pullback.snd p h) := .of_flat_of_mono _
  refine (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, ⟨fun y ↦ ?_⟩⟩
  have := (hc y).1
  rwa [← Set.mem_range, Scheme.Pullback.range_snd]

/-- The clean points are the points of the image outside a quasi-compact open set. -/
lemma exists_unclean [Etale p] [CompactSpace V] [V.IsSeparated] [X.IsSeparated] :
    ∃ W : Set X, IsOpen W ∧ IsCompact W ∧ ∀ c, Clean p c ↔ c ∈ Set.range p ∧ c ∉ W := by
  have : QuasiCompact p := quasiCompact_of_compactSpace _
  have : IsSeparated p := inferInstance
  have : CompactSpace ↥(pullback p p) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd p p)
  refine ⟨(pullback.fst p p ≫ p) '' (Set.range (pullback.diagonal p))ᶜ, ?_, ?_, fun c ↦ ?_⟩
  · exact (pullback.fst p p ≫ p).isOpenMap _
      (pullback.diagonal p).isClosedEmbedding.isClosed_range.isOpen_compl
  · exact ((pullback.diagonal p).isOpenEmbedding.isOpen_range.isClosed_compl.isCompact).image
      (pullback.fst p p ≫ p).continuous
  · refine and_congr_right fun _ ↦ ⟨?_, fun h t ht ↦ ?_⟩
    · rintro h ⟨t, ht, rfl⟩
      exact ht (h t rfl)
    · by_contra h'
      exact h ⟨t, h', ht⟩

/-- A point with a single preimage, of the same residue field, is clean. -/
lemma clean_of_unique (y : V) (hy : ∀ v, p v = p y → v = y) [IsIso (p.residueFieldMap y)] :
    Clean p (p y) := by
  refine ⟨⟨y, rfl⟩, fun t ht ↦ ⟨y, ?_⟩⟩
  have h₁ : pullback.fst p p t = y := hy _ (by rw [← ht, Scheme.Hom.comp_apply])
  have h₂ : pullback.snd p p t = y := hy _ (by
    rw [← ht, pullback.condition, Scheme.Hom.comp_apply])
  have : IsIso (p.residueFieldMap (pullback.snd p p t)) := by rw [h₂]; infer_instance
  refine Scheme.Pullback.eq_of_fst_eq_snd_eq_of_isIso ?_ ?_
  · rw [h₁, ← Scheme.Hom.comp_apply, pullback.diagonal_fst]; rfl
  · rw [h₂, ← Scheme.Hom.comp_apply, pullback.diagonal_snd]; rfl

/-- An étale map can be shrunk to an affine open neighbourhood of a point `y` that contains no
other point of the fibre. -/
lemma exists_affine_unique [Etale p] (y : V) :
    ∃ A : V.Opens, IsAffineOpen A ∧ y ∈ A ∧ ∀ v ∈ A, p v = p y → v = y := by
  have hd := p.isDiscrete_preimage_singleton (p y)
  obtain ⟨O, hO, h⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 hd y rfl
  have hyO : y ∈ O := (h.symm ▸ Set.mem_singleton y : y ∈ O ∩ _).1
  obtain ⟨_, ⟨A, hA, rfl⟩, hyA, hAO⟩ := V.isBasis_affineOpens.exists_subset_of_mem_open hyO hO
  exact ⟨A, hA, hyA, fun v hv hpv ↦ h.subset (⟨hAO hv, hpv⟩ : v ∈ O ∩ p ⁻¹' {p y})⟩

/-- A nonempty closed subset of a scheme has a point with no proper generalization in it. -/
lemma exists_generic {X : Scheme.{u}} {Z : Set X} (hZ : IsClosed Z) (hne : Z.Nonempty) :
    ∃ x ∈ Z, ∀ z ∈ Z, z ⤳ x → x ⤳ z := by
  obtain ⟨z₀, hz₀⟩ := hne
  have : QuasiSober Z := hZ.isClosedEmbedding_subtypeVal.quasiSober
  obtain ⟨x, hx⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := (⟨z₀, hz₀⟩ : Z)))
    isClosed_irreducibleComponent
  refine ⟨x, x.2, fun z hz hzx ↦ ?_⟩
  have h₁ : (⟨z, hz⟩ : Z) ⤳ x := Topology.IsInducing.subtypeVal.specializes_iff.1 hzx
  have h₂ := eq_irreducibleComponent (isIrreducible_singleton.closure (s := {(⟨z, hz⟩ : Z)})).2
    (hx ▸ h₁.closure_subset)
  have h₃ : x ⤳ (⟨z, hz⟩ : Z) := by
    rw [specializes_iff_mem_closure, hx, ← h₂]
    exact subset_closure rfl
  exact h₃.map continuous_subtypeVal

end AtlasOfSpheres

end
