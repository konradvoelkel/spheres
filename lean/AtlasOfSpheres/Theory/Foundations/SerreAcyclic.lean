import AtlasOfSpheres.Theory.Foundations.SerreEdge
import AtlasOfSpheres.Theory.Foundations.ConstantCoefficients

/-!
# Total spaces without homology above the fibre

Let `p : E → B` be a Serre fibration over a simply connected space, `F` a field, and let the fibres
have the homology of a sphere `Sᵈ`, `d ≥ 1`. Suppose that `p_* = 0` in positive degrees and that
`H_n(B)` and `H_{n+d+1}(B)` have the same finite dimension for all `n`. Then `H_m(E) = 0` for all
`m ≥ d + 1` (`AtlasOfSpheres.Gysin.isZero_homology_of_simplyConnected`).

*Proof.* In the exact sequence `AtlasOfSpheres.Gysin.serreGysin_exact_twistedHomology` the edge map
`H_m(E) → H_m(B)` factors through the position `(m, 0)` of the late pages, which is zero because
`p_* = 0` (`AtlasOfSpheres.Gysin.isZero_serreSpectralSequence_page_X_of_map_eq_zero`). So the
differential `H_m(B) → H_{m-d-1}(B)` is injective, by the dimensions bijective, and nothing is left
for `H_m(E)`.

## Main results

* `AtlasOfSpheres.Gysin.serreGysinFromHomology_eq_zero`: the edge map is zero where `p_*` is.
* `AtlasOfSpheres.Gysin.isZero_homology_of_finrank_eq`: the theorem over a CW complex, with
  coefficients in the local systems of the homology of the fibres.
* `AtlasOfSpheres.Gysin.isZero_homology_of_simplyConnected`: the theorem over a simply connected
  space, with constant coefficients.
* `AtlasOfSpheres.Gysin.nonempty_homologyIso_of_simplyConnected`: `H_{m-d}(B) ≅ H_m(E)` for
  `m ≥ d + 1` where `H_m(B) = H_{m+1}(B) = 0`, from the same exact sequence.

*Generality.* The first result holds for every commutative ring. The theorem needs a field, where
an injective map between spaces of the same finite dimension is bijective. All spaces are in `Type`,
as in `SerreGysinHomology`. The base is replaced by its CW approximation in the last step.

No source was read for this file.
-/

open CategoryTheory Limits Set Topology Topology.RelCWComplex AlgebraicTopology TauCeti
  TauCeti.TopCat

namespace AtlasOfSpheres.Gysin

noncomputable section

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] {b : B}
  [CWComplex (univ : Set B)] (R : Type) [CommRing R]
  (τ : ∀ (n : ℕ) (j : cell (univ : Set B) n), MoorePathBetween B b (map n j 0))
  {p : C(E, B)} (hp : serreFibrations (TopCat.ofHom p)) {d : ℕ} (hd : 1 ≤ d)
  (hT : ∀ n q : ℕ, q ≠ 0 → q ≠ d → IsZero ((complexBasePair (univ : Set B)).twistedHomology
    (serreFiberLocalSystemOn (B := TopCat.of B) univ R hp q) n))

include τ hT hd in
/-- If `p_* = 0` on `H_m`, the position of `H_m(B; H_0(F))` is zero on the page `d + 2`, where the
spectral sequence with two rows `d` apart degenerates. -/
theorem isZero_serreGysin_page_X_of_map_eq_zero (hconn : ∀ b, PathConnectedSpace
      ((TopCat.ofHom p).fiber b)) (m : ℕ)
    (h0 : ((singularHomologyFunctor (ModuleCat.{0} R) m).obj (ModuleCat.of R R)).map
      (TopCat.ofHom p) = 0) (pq : ℤ × ℤ) (h₁ : pq.1 = -m - d) (h₂ : pq.2 = d) :
    IsZero (((serreGysinSpectralSequence univ (TopCat.ofHom p) R d).page (d + 2)).X pq) := by
  have hE := isZero_serreGysin_page_two_X_of_twistedHomology τ (subset_univ _)
    (isZero_twistedHomology_int univ R hp hT)
  have hdeg := SpectralSequence.degeneratesAt_of_twoRowsApart (d := d)
    (E := serreGysinSpectralSequence univ (TopCat.ofHom p) R d) (by lia) hE
  let e := (serreGysinSpectralSequence univ (TopCat.ofHom p) R d).pageXIsoOfStabilises pq (d + 2)
    (by lia) (hdeg.stabilisesAt pq) (d + 2 + (m + 3)) (by lia)
  let e' := serreGysinPageXIso univ (TopCat.ofHom p) R d (d + 2 + (m + 3)) (by lia) pq _ rfl
  refine IsZero.of_iso ?_ (e ≪≫ e')
  exact isZero_serreSpectralSequence_page_X_of_map_eq_zero R hp hconn m h0 _
    (by rw [gysinEquiv_apply]; dsimp only; lia) (by rw [gysinEquiv_apply]; dsimp only; lia) _
    (by lia)

/-- *The edge map to the base is zero in a degree where `p_*` is zero.* -/
theorem serreGysinFromHomology_eq_zero (hconn : ∀ b, PathConnectedSpace
      ((TopCat.ofHom p).fiber b)) (m : ℕ)
    (h0 : ((singularHomologyFunctor (ModuleCat.{0} R) m).obj (ModuleCat.of R R)).map
      (TopCat.ofHom p) = 0) :
    serreGysinFromHomology univ R τ (subset_univ _) hp hd hT (subset_univ _) m = 0 := by
  have hz := isZero_serreGysin_page_X_of_map_eq_zero R τ hp hd hT hconn m h0
    (-(m : ℤ) - 1 + 1 - d, d) (by dsimp only; lia) rfl
  unfold serreGysinFromHomology
  dsimp only
  rw [SpectralSequence.Convergence.twoRowsApartFromAbutment_def, hz.eq_of_tgt (Iso.hom _) 0]
  simp

end

section Field

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] {b : B}
  [CWComplex (univ : Set B)] (F : Type) [Field F]
  (τ : ∀ (n : ℕ) (j : cell (univ : Set B) n), MoorePathBetween B b (map n j 0))
  {p : C(E, B)} (hp : serreFibrations (TopCat.ofHom p)) {d : ℕ} (hd : 1 ≤ d)
  (hT : ∀ n q : ℕ, q ≠ 0 → q ≠ d → IsZero ((complexBasePair (univ : Set B)).twistedHomology
    (serreFiberLocalSystemOn (B := TopCat.of B) univ F hp q) n))

include τ hd hT in
/-- *Nothing is left above the fibre*, over a CW complex: if `p_* = 0` in positive degrees and
`H_{n+d+1}(B; H_0(F))` and `H_n(B; H_d(F))` have the same finite dimension for all `n`, then
`H_m(E) = 0` for `m ≥ d + 1`. -/
theorem isZero_homology_of_finrank_eq (hconn : ∀ b, PathConnectedSpace ((TopCat.ofHom p).fiber b))
    (h0 : ∀ m : ℕ, m ≠ 0 → ((singularHomologyFunctor (ModuleCat.{0} F) m).obj
      (ModuleCat.of F F)).map (TopCat.ofHom p) = 0)
    (hfin : ∀ n, Module.Finite F ((complexBasePair (univ : Set B)).twistedHomology
      (serreFiberLocalSystemOn (B := TopCat.of B) univ F hp d) n))
    (hfin' : ∀ n, Module.Finite F ((complexBasePair (univ : Set B)).twistedHomology
      (serreFiberLocalSystemOn (B := TopCat.of B) univ F hp 0) n))
    (hrank : ∀ n, Module.finrank F ((complexBasePair (univ : Set B)).twistedHomology
        (serreFiberLocalSystemOn (B := TopCat.of B) univ F hp 0) (n + d + 1)) =
      Module.finrank F ((complexBasePair (univ : Set B)).twistedHomology
        (serreFiberLocalSystemOn (B := TopCat.of B) univ F hp d) n))
    (m : ℕ) (hm : d + 1 ≤ m) :
    IsZero ((((singularChainComplexFunctor (ModuleCat.{0} F)).obj (ModuleCat.of F F)).obj
      (TopCat.of E)).homology m) := by
  have hz := serreGysinFromHomology_eq_zero F τ hp hd hT hconn
  have hS := serreGysin_exact_twistedHomology univ F τ (subset_univ _) hp hd hT (subset_univ _) m hm
  have hS' := serreGysin_exact_twistedHomology univ F τ (subset_univ _) hp hd hT (subset_univ _)
    (m + 1) (by lia)
  have hmono : Mono (serreGysinDifferential univ F τ (subset_univ _) hp hd hT (m + 1 - d - 1)
      (m + 1) (by lia)) :=
    (hS'.exact 2).mono_g (hz (m + 1) (h0 _ (by lia)))
  obtain ⟨n, rfl⟩ : ∃ n, m = n + d := ⟨m - d, by lia⟩
  have key : ∀ (a : ℕ) (ha : n + d + 1 = a + d + 1)
      (_ : Mono (serreGysinDifferential univ F τ (subset_univ _) hp hd hT a (n + d + 1) ha)),
      Epi (serreGysinDifferential univ F τ (subset_univ _) hp hd hT a (n + d + 1) ha) := by
    intro a ha hmono
    obtain rfl : a = n := by lia
    exact (ModuleCat.epi_iff_surjective _).2
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hrank a)).1
        ((ModuleCat.mono_iff_injective _).1 hmono))
  have hepi := key (n + d - d) (by lia) (by
    have h : n + d + 1 - d - 1 = n + d - d := by lia
    revert hmono
    generalize_proofs h₁ h₂
    revert h₁ h₂
    rw [h]
    exact fun _ _ h ↦ h)
  have h1 : serreGysinToHomology univ F τ (subset_univ _) hp hd hT (subset_univ _) (n + d - d)
      (n + d) (by lia) = 0 := by
    have h2 : serreGysinDifferential univ F τ (subset_univ _) hp hd hT (n + d - d) (n + d + 1)
        (by lia) ≫ serreGysinToHomology univ F τ (subset_univ _) hp hd hT (subset_univ _)
          (n + d - d) (n + d) (by lia) = 0 := hS.toIsComplex.zero 0
    exact (cancel_epi _).1 (h2.trans comp_zero.symm)
  exact (hS.exact 1).isZero_X₂ h1 (hz _ (h0 _ (by lia)))

end Field

section SimplyConnected

variable {E B : TopCat.{0}} (F : Type) [Field F] {p : E ⟶ B}

/-- A one-dimensional module over a field is isomorphic to the field. -/
noncomputable def lineIso {M : ModuleCat.{0} F} (hM : Module.finrank F M = 1) :
    M ≅ ModuleCat.of F F :=
  have : Module.Finite F M := Module.finite_of_finrank_eq_succ hM
  (LinearEquiv.ofFinrankEq M F (hM.trans (Module.finrank_self F).symm)).toModuleIso

/-- `AtlasOfSpheres.Gysin.isZero_homology_of_simplyConnected` over a CW complex. -/
theorem isZero_homology_of_cwComplex [T2Space B] [CWComplex (univ : Set B)]
    [SimplyConnectedSpace B] (hp : serreFibrations p) {d : ℕ} (hd : 1 ≤ d)
    (hconn : ∀ b, PathConnectedSpace (p.fiber b))
    (hF : ∀ b, ∀ q : ℕ, q ≠ 0 → q ≠ d → IsZero (((singularHomologyFunctor (ModuleCat.{0} F) q).obj
      (ModuleCat.of F F)).obj (p.fiber b)))
    (hF' : ∀ b, Module.finrank F (((singularHomologyFunctor (ModuleCat.{0} F) d).obj
      (ModuleCat.of F F)).obj (p.fiber b)) = 1)
    (h0 : ∀ m : ℕ, m ≠ 0 → ((singularHomologyFunctor (ModuleCat.{0} F) m).obj
      (ModuleCat.of F F)).map p = 0)
    (hfin : ∀ n, Module.Finite F (((singularHomologyFunctor (ModuleCat.{0} F) n).obj
      (ModuleCat.of F F)).obj B))
    (hrank : ∀ n, Module.finrank F (((singularHomologyFunctor (ModuleCat.{0} F) (n + d + 1)).obj
      (ModuleCat.of F F)).obj B) = Module.finrank F (((singularHomologyFunctor (ModuleCat.{0} F)
        n).obj (ModuleCat.of F F)).obj B)) (m : ℕ) (hm : d + 1 ≤ m) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} F) m).obj (ModuleCat.of F F)).obj E) := by
  obtain ⟨b⟩ : Nonempty B := inferInstance
  have hpath (x : B) : Nonempty (MoorePathBetween B b x) :=
    nonempty_moorePathBetween_iff.2 (PathConnectedSpace.joined b x)
  let e (q n : ℕ) := twistedHomologyIsoSingularHomology (E := E) (B := B) F (p := p.hom) hp b q n
  have h₁ : Module.finrank F (((singularHomologyFunctor (ModuleCat.{0} F) 0).obj
      (ModuleCat.of F F)).obj (p.fiber b)) = 1 :=
    have := hconn b
    TauCeti.finrank_singularHomology₀_eq_one _
  let e₀ (n : ℕ) := e 0 n ≪≫
    ((singularHomologyFunctor (ModuleCat.{0} F) n).mapIso (lineIso F h₁)).app B
  let e₁ (n : ℕ) := e d n ≪≫
    ((singularHomologyFunctor (ModuleCat.{0} F) n).mapIso (lineIso F (hF' b))).app B
  refine isZero_homology_of_finrank_eq (E := E) (B := B) F (fun n j ↦ (hpath (map n j 0)).some)
    (p := p.hom) hp hd (fun n q hq hq' ↦ ?_) hconn h0
    (fun n ↦ have := hfin n; Module.Finite.equiv (e₁ n).toLinearEquiv.symm)
    (fun n ↦ have := hfin n; Module.Finite.equiv (e₀ n).toLinearEquiv.symm)
    (fun n ↦ (e₀ _).toLinearEquiv.finrank_eq.trans
      ((hrank n).trans (e₁ n).toLinearEquiv.finrank_eq.symm)) m hm
  exact (((singularHomologyFunctor (ModuleCat.{0} F) n).map_isZero (hF b q hq hq')).obj B).of_iso
    (e q n)

/-- *Nothing is left above the fibre.* Let `p : E → B` be a Serre fibration over a simply connected
space whose fibres have the homology of `Sᵈ` over the field `F`. If `p_* = 0` in positive degrees
and `H_{n+d+1}(B)` and `H_n(B)` have the same finite dimension for all `n`, then `H_m(E) = 0` for
`m ≥ d + 1`. -/
theorem isZero_homology_of_simplyConnected [SimplyConnectedSpace B] (hp : serreFibrations p)
    {d : ℕ} (hd : 1 ≤ d) (hconn : ∀ b, PathConnectedSpace (p.fiber b))
    (hF : ∀ b, ∀ q : ℕ, q ≠ 0 → q ≠ d → IsZero (((singularHomologyFunctor (ModuleCat.{0} F) q).obj
      (ModuleCat.of F F)).obj (p.fiber b)))
    (hF' : ∀ b, Module.finrank F (((singularHomologyFunctor (ModuleCat.{0} F) d).obj
      (ModuleCat.of F F)).obj (p.fiber b)) = 1)
    (h0 : ∀ m : ℕ, m ≠ 0 → ((singularHomologyFunctor (ModuleCat.{0} F) m).obj
      (ModuleCat.of F F)).map p = 0)
    (hfin : ∀ n, Module.Finite F (((singularHomologyFunctor (ModuleCat.{0} F) n).obj
      (ModuleCat.of F F)).obj B))
    (hrank : ∀ n, Module.finrank F (((singularHomologyFunctor (ModuleCat.{0} F) (n + d + 1)).obj
      (ModuleCat.of F F)).obj B) = Module.finrank F (((singularHomologyFunctor (ModuleCat.{0} F)
        n).obj (ModuleCat.of F F)).obj B)) (m : ℕ) (hm : d + 1 ≤ m) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} F) m).obj (ModuleCat.of F F)).obj E) := by
  let W := sigmaCWApproximation B
  let g : W ⟶ B := sigmaCWApproximationMap B
  have hg : g.hom.IsWeakHomotopyEquivalence := isWeakHomotopyEquivalence_sigmaCWApproximationMap B
  have : SimplyConnectedSpace W := ((hg.isNConnected 2).simplyConnectedSpace_iff le_rfl).2 ‹_›
  have h₁ (n : ℕ) : IsIso (((singularHomologyFunctor (ModuleCat.{0} F) n).obj
      (ModuleCat.of F F)).map g) := hg.isIso_singularHomologyMap (ModuleCat.of F F) n
  have h₂ (n : ℕ) : IsIso (((singularHomologyFunctor (ModuleCat.{0} F) n).obj
      (ModuleCat.of F F)).map (_root_.TopCat.pullbackSnd g p)) :=
    (isWeakHomotopyEquivalence_pullbackSnd hp hg).isIso_singularHomologyMap (ModuleCat.of F F) n
  let e (n : ℕ) := asIso (((singularHomologyFunctor (ModuleCat.{0} F) n).obj
    (ModuleCat.of F F)).map g)
  let i (n : ℕ) (w : W) := ((singularHomologyFunctor (ModuleCat.{0} F) n).obj
    (ModuleCat.of F F)).mapIso (p.fiberPullbackFstIso g w)
  refine (isZero_homology_of_cwComplex F (mem_serreFibrations_pullbackFst hp g) hd
    (fun w ↦ ?_) (fun w q hq hq' ↦ (hF _ q hq hq').of_iso (i q w))
    (fun w ↦ (i d w).toLinearEquiv.finrank_eq.trans (hF' _)) (fun n hn ↦ ?_)
    (fun n ↦ have := hfin n; Module.Finite.equiv (e n).toLinearEquiv.symm)
    (fun n ↦ (e _).toLinearEquiv.finrank_eq.trans
      ((hrank n).trans (e n).toLinearEquiv.finrank_eq.symm)) m hm).of_iso
    (asIso (((singularHomologyFunctor (ModuleCat.{0} F) m).obj (ModuleCat.of F F)).map
      (_root_.TopCat.pullbackSnd g p))).symm
  · have := hconn (g w)
    exact (_root_.TopCat.homeoOfIso (p.fiberPullbackFstIso g w)).symm.surjective.pathConnectedSpace
      (_root_.TopCat.homeoOfIso (p.fiberPullbackFstIso g w)).symm.continuous
  · rw [← cancel_mono (e n).hom, zero_comp]
    refine (Functor.map_comp _ _ _).symm.trans ?_
    rw [← (_root_.TopCat.isPullback_pullbackSnd_pullbackFst g p).w, Functor.map_comp, h0 n hn,
      comp_zero]

/-- *Above the fibre, where the base has no homology*: `H_{m-d}(B) ≅ H_m(E)` for `m ≥ d + 1` with
`H_m(B) = H_{m+1}(B) = 0`, over a CW complex. -/
theorem nonempty_homologyIso_of_cwComplex [T2Space B] [CWComplex (univ : Set B)]
    [SimplyConnectedSpace B] (hp : serreFibrations p) {d : ℕ} (hd : 1 ≤ d)
    (hconn : ∀ b, PathConnectedSpace (p.fiber b))
    (hF : ∀ b, ∀ q : ℕ, q ≠ 0 → q ≠ d → IsZero (((singularHomologyFunctor (ModuleCat.{0} F) q).obj
      (ModuleCat.of F F)).obj (p.fiber b)))
    (hF' : ∀ b, Module.finrank F (((singularHomologyFunctor (ModuleCat.{0} F) d).obj
      (ModuleCat.of F F)).obj (p.fiber b)) = 1) (n m : ℕ) (hm : d + 1 ≤ m) (hn : n + d = m)
    (h₀ : IsZero (((singularHomologyFunctor (ModuleCat.{0} F) m).obj (ModuleCat.of F F)).obj B))
    (h₁ : IsZero (((singularHomologyFunctor (ModuleCat.{0} F) (m + 1)).obj
      (ModuleCat.of F F)).obj B)) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} F) n).obj (ModuleCat.of F F)).obj B ≅
      ((singularHomologyFunctor (ModuleCat.{0} F) m).obj (ModuleCat.of F F)).obj E) := by
  obtain ⟨b⟩ : Nonempty B := inferInstance
  have hpath (x : B) : Nonempty (MoorePathBetween B b x) :=
    nonempty_moorePathBetween_iff.2 (PathConnectedSpace.joined b x)
  let e (q n : ℕ) := twistedHomologyIsoSingularHomology (E := E) (B := B) F (p := p.hom) hp b q n
  have h₂ : Module.finrank F (((singularHomologyFunctor (ModuleCat.{0} F) 0).obj
      (ModuleCat.of F F)).obj (p.fiber b)) = 1 :=
    have := hconn b
    TauCeti.finrank_singularHomology₀_eq_one _
  let e₀ (n : ℕ) := e 0 n ≪≫
    ((singularHomologyFunctor (ModuleCat.{0} F) n).mapIso (lineIso F h₂)).app B
  let e₁ := e d n ≪≫
    ((singularHomologyFunctor (ModuleCat.{0} F) n).mapIso (lineIso F (hF' b))).app B
  have hT (n q : ℕ) (hq : q ≠ 0) (hq' : q ≠ d) :=
    (((singularHomologyFunctor (ModuleCat.{0} F) n).map_isZero (hF b q hq hq')).obj B).of_iso
      (e q n)
  obtain rfl : n = m - d := by lia
  have hS := serreGysin_exact_twistedHomology (E := E) (B := B) univ F
    (fun n j ↦ (hpath (map n j 0)).some) (subset_univ _) (p := p.hom) hp hd hT (subset_univ _) m hm
  have hmono := (hS.exact 0).mono_g ((h₁.of_iso (e₀ _)).eq_of_src _ _)
  have hepi := (hS.exact 1).epi_f ((h₀.of_iso (e₀ _)).eq_of_tgt _ _)
  let t := serreGysinToHomology (E := E) (B := B) univ F (fun n j ↦ (hpath (map n j 0)).some)
    (subset_univ _) (p := p.hom) hp hd hT (subset_univ _) (m - d) m (by lia)
  have hm' : Mono t := hmono
  have he' : Epi t := hepi
  let u := @asIso _ _ _ _ t (isIso_of_mono_of_epi t)
  exact ⟨e₁.symm ≪≫ u⟩

/-- *Above the fibre, where the base has no homology*, over a simply connected space: if the fibres
of the Serre fibration `p : E → B` have the homology of `Sᵈ` over the field `F` and
`H_m(B) = H_{m+1}(B) = 0`, `m ≥ d + 1`, then `H_{m-d}(B) ≅ H_m(E)`. -/
theorem nonempty_homologyIso_of_simplyConnected [SimplyConnectedSpace B] (hp : serreFibrations p)
    {d : ℕ} (hd : 1 ≤ d) (hconn : ∀ b, PathConnectedSpace (p.fiber b))
    (hF : ∀ b, ∀ q : ℕ, q ≠ 0 → q ≠ d → IsZero (((singularHomologyFunctor (ModuleCat.{0} F) q).obj
      (ModuleCat.of F F)).obj (p.fiber b)))
    (hF' : ∀ b, Module.finrank F (((singularHomologyFunctor (ModuleCat.{0} F) d).obj
      (ModuleCat.of F F)).obj (p.fiber b)) = 1) (n m : ℕ) (hm : d + 1 ≤ m) (hn : n + d = m)
    (h₀ : IsZero (((singularHomologyFunctor (ModuleCat.{0} F) m).obj (ModuleCat.of F F)).obj B))
    (h₁ : IsZero (((singularHomologyFunctor (ModuleCat.{0} F) (m + 1)).obj
      (ModuleCat.of F F)).obj B)) :
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} F) n).obj (ModuleCat.of F F)).obj B ≅
      ((singularHomologyFunctor (ModuleCat.{0} F) m).obj (ModuleCat.of F F)).obj E) := by
  let W := sigmaCWApproximation B
  let g : W ⟶ B := sigmaCWApproximationMap B
  have hg : g.hom.IsWeakHomotopyEquivalence := isWeakHomotopyEquivalence_sigmaCWApproximationMap B
  have : SimplyConnectedSpace W := ((hg.isNConnected 2).simplyConnectedSpace_iff le_rfl).2 ‹_›
  have i₁ (n : ℕ) : IsIso (((singularHomologyFunctor (ModuleCat.{0} F) n).obj
      (ModuleCat.of F F)).map g) := hg.isIso_singularHomologyMap (ModuleCat.of F F) n
  have i₂ : IsIso (((singularHomologyFunctor (ModuleCat.{0} F) m).obj
      (ModuleCat.of F F)).map (_root_.TopCat.pullbackSnd g p)) :=
    (isWeakHomotopyEquivalence_pullbackSnd hp hg).isIso_singularHomologyMap (ModuleCat.of F F) m
  let e (n : ℕ) := asIso (((singularHomologyFunctor (ModuleCat.{0} F) n).obj
    (ModuleCat.of F F)).map g)
  let i (n : ℕ) (w : W) := ((singularHomologyFunctor (ModuleCat.{0} F) n).obj
    (ModuleCat.of F F)).mapIso (p.fiberPullbackFstIso g w)
  obtain ⟨t⟩ := nonempty_homologyIso_of_cwComplex F (mem_serreFibrations_pullbackFst hp g) hd
    (fun w ↦ by
      have := hconn (g w)
      exact (_root_.TopCat.homeoOfIso
        (p.fiberPullbackFstIso g w)).symm.surjective.pathConnectedSpace
          (_root_.TopCat.homeoOfIso (p.fiberPullbackFstIso g w)).symm.continuous)
    (fun w q hq hq' ↦ (hF _ q hq hq').of_iso (i q w))
    (fun w ↦ (i d w).toLinearEquiv.finrank_eq.trans (hF' _)) n m hm hn
    (h₀.of_iso (e m)) (h₁.of_iso (e (m + 1)))
  exact ⟨(e n).symm ≪≫ t ≪≫ asIso (((singularHomologyFunctor (ModuleCat.{0} F) m).obj
    (ModuleCat.of F F)).map (_root_.TopCat.pullbackSnd g p))⟩

end SimplyConnected

end AtlasOfSpheres.Gysin
