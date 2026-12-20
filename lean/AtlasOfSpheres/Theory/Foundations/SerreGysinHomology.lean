import AtlasOfSpheres.Theory.Foundations.SerreGysin
import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.FiberHomology

/-!
# The exact sequence of a fibration with two rows apart, in homology

`AtlasOfSpheres.Gysin.serreGysin_exact` is an exact sequence of objects of the Serre spectral
sequence and of its abutment. This file names these objects: the abutment is the singular homology
of the total space, and the second page is the homology of the base with coefficients in the local
system of the homology of the fibres.

* **The abutment** (`AtlasOfSpheres.Gysin.serreGysinAbutmentXIso`). In degree `-m`, the abutment of
  `AtlasOfSpheres.Gysin.serreGysinSpectralSequence` is `H_m(E; R)`
  (`TauCeti.chainFiltrationAbutmentIso`).
* **The second page** (`AtlasOfSpheres.Gysin.serreGysinPageTwoXIsoTwistedHomology`). For a Serre
  fibration `p : E → B` and a CW complex `K ⊆ B` containing a path component, the object at
  `(-n - d, d - q)` of the page `2` is `H_n(K; H_q(F))`
  (`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology`).
* **The rows** (`AtlasOfSpheres.Gysin.serreGysinRowIso`). If `H_n(K; H_q(F))` vanishes for
  `q ∉ {0, d}`, the page `d + 1` is the page `2` on the two rows
  (`CategoryTheory.SpectralSequence.pageXIsoPageTwoOfTwoRowsApart`).
* **The exact sequence** (`AtlasOfSpheres.Gysin.serreGysin_exact_twistedHomology`). Then, for
  `m ≥ d + 1` and `p` with values in `K`, the sequence
  `H_{m+1}(K; H_0(F)) ⟶ H_{m-d}(K; H_d(F)) ⟶ H_m(E) ⟶ H_m(K; H_0(F)) ⟶ H_{m-d-1}(K; H_d(F))`
  is exact, the outer maps being the differential `d^{d+1}`
  (`AtlasOfSpheres.Gysin.serreGysinDifferential`) and the middle ones the edge maps
  (`AtlasOfSpheres.Gysin.serreGysinToHomology`, `AtlasOfSpheres.Gysin.serreGysinFromHomology`).
  For a sphere bundle with fibre `S^d` over a simply connected base this is the Gysin sequence,
  once the local systems are trivialised.

TauCeti states the second page for spaces in `Type` and a commutative ring in `Type`, so the last
three items are stated there.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Example 5.C (the Gysin sequence).
-/

universe u

open CategoryTheory Limits Set Topology Topology.RelCWComplex AlgebraicTopology TauCeti
  TauCeti.TopCat

namespace AtlasOfSpheres.Gysin

/-! ### The abutment -/

section Abutment

variable {E B : _root_.TopCat.{u}} [T2Space B] (K : Set B) [CWComplex K] (p : E ⟶ B)
  (R : Type u) [Ring R]

/-- **The abutment is the homology of the total space.** In degree `k = -m`, the abutment of
`serreGysinSpectralSequence` is the singular homology `H_m(E; R)`
(`TauCeti.chainFiltrationAbutmentIso`). -/
noncomputable def serreGysinAbutmentXIso (d k : ℤ) (m : ℕ) (hk : k = -m) :
    (serreGysinAbutment K p R d k).X ≅
      (((singularChainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).obj E).homology
        m :=
  eqToIso (by subst hk; rfl) ≪≫ chainFiltrationAbutmentIso _ (monotone_preimageSkeleton p) m

end Abutment

/-! ### The second page -/

section TwistedHomology

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B] [T2Space B] {b : B} (K : Set B)
  [CWComplex K] (R : Type) [CommRing R]
  (τ : ∀ (n : ℕ) (j : cell K n), MoorePathBetween B b (map n j 0)) (hC : pathComponent b ⊆ K)
  {p : C(E, B)} (hp : serreFibrations (TopCat.ofHom p))

/-- **The second page is homology with local coefficients.** For a Serre fibration `p` and a CW
complex `K` containing the path component of `b`, the object at `(-n - d, d - q)` of the page `2`
of `serreGysinSpectralSequence` is `H_n(K; H_q(F))`, the homology of `K` with coefficients in the
local system of the homology of the fibres of `p`
(`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology`). -/
noncomputable def serreGysinPageTwoXIsoTwistedHomology (d : ℤ) (n q : ℕ) :
    ((serreGysinSpectralSequence K (TopCat.ofHom p) R d).page 2 le_rfl).X (-n - d, d - q) ≅
      (complexBasePair K).twistedHomology (serreFiberLocalSystemOn (B := TopCat.of B) K R hp q)
        n :=
  serreGysinPageTwoXIso K (TopCat.ofHom p) R d n q (gysinEquiv d (-n - d, d - q))
      (by simp only [gysinEquiv_apply]; lia) (by simp only [gysinEquiv_apply]; lia) ≪≫
    serreSpectralSequenceSecondPageXIsoTwistedHomology R τ hC hp n q _
      (by simp only [gysinEquiv_apply]; lia) (by simp only [gysinEquiv_apply]; lia)

variable {K R hp} in
include τ hC in
/-- **Vanishing of the Serre spectral sequence from homology with local coefficients.** If
`H_n(K; H_q(F))` vanishes, so does the classical `E²_{n,q}`, the object at `ab` with
`ab.2 = n - 1` and `ab.1 + ab.2 = -(q + n)` on the page `3` of the Serre spectral sequence. -/
theorem isZero_serreSpectralSequence_page_three_X_of_twistedHomology {d : ℤ}
    (hT : ∀ n q : ℕ, (q : ℤ) ≠ 0 → (q : ℤ) ≠ d → IsZero ((complexBasePair K).twistedHomology
      (serreFiberLocalSystemOn (B := TopCat.of B) K R hp q) n))
    (n q : ℕ) (h₀ : (q : ℤ) ≠ 0) (hd : (q : ℤ) ≠ d) (ab : ℤ × ℤ) (hb : ab.2 = n - 1)
    (ha : ab.1 + ab.2 = -(q + n)) :
    IsZero (((serreSpectralSequence K (TopCat.ofHom p) R).page 3).X ab) :=
  (hT n q h₀ hd).of_iso (serreSpectralSequenceSecondPageXIsoTwistedHomology R τ hC hp n q ab hb ha)

variable {K R hp} in
include τ hC in
/-- **Two rows in homology with local coefficients.** If `H_n(K; H_q(F))` vanishes for all `n` and
all `q ∉ {0, d}`, the page `2` of `serreGysinSpectralSequence` vanishes outside the rows `0`
and `d`. -/
theorem isZero_serreGysin_page_two_X_of_twistedHomology {d : ℤ}
    (hT : ∀ n q : ℕ, (q : ℤ) ≠ 0 → (q : ℤ) ≠ d → IsZero ((complexBasePair K).twistedHomology
      (serreFiberLocalSystemOn (B := TopCat.of B) K R hp q) n))
    (pq : ℤ × ℤ) (h₀ : pq.2 ≠ 0) (hd : pq.2 ≠ d) :
    IsZero (((serreGysinSpectralSequence K (TopCat.ofHom p) R d).page 2 le_rfl).X pq) := by
  -- Elaborated in one term, the unification of the hypothesis times out.
  have h₁ := isZero_serreSpectralSequence_page_three_X_of_twistedHomology τ hC hT
  have h₂ := isZero_serreGysin_page_two_X (p := TopCat.ofHom p) K R hp d
  exact h₂ h₁ pq h₀ hd

/-! ### Two rows `d` apart -/

variable {d : ℕ} (hd : 1 ≤ d)
  (hT : ∀ n q : ℕ, q ≠ 0 → q ≠ d → IsZero ((complexBasePair K).twistedHomology
    (serreFiberLocalSystemOn (B := TopCat.of B) K R hp q) n))

include hd hT

omit hd hT in
/-- The vanishing hypothesis in the integer form `isZero_serreGysin_page_two_X_of_twistedHomology`
takes. -/
lemma isZero_twistedHomology_int
    (hT : ∀ n q : ℕ, q ≠ 0 → q ≠ d → IsZero ((complexBasePair K).twistedHomology
      (serreFiberLocalSystemOn (B := TopCat.of B) K R hp q) n))
    (n q : ℕ) (h₀ : (q : ℤ) ≠ 0) (hq : (q : ℤ) ≠ d) :
    IsZero ((complexBasePair K).twistedHomology
      (serreFiberLocalSystemOn (B := TopCat.of B) K R hp q) n) :=
  hT n q (by exact_mod_cast h₀) (by exact_mod_cast hq)

/-- **The two rows of the page `d + 1`.** If `H_n(K; H_q(F))` vanishes for `q ∉ {0, d}`, the
object at `(-n - d, d - q)` of the page `d + 1` of `serreGysinSpectralSequence`, for `q = 0` or
`q = d`, is `H_n(K; H_q(F))`: no differential of the pages `2, …, d` starts or ends there. -/
noncomputable def serreGysinRowIso (n q : ℕ) (hq : q = 0 ∨ q = d) :
    ((serreGysinSpectralSequence K (TopCat.ofHom p) R d).page (d + 1)).X (-n - d, d - q) ≅
      (complexBasePair K).twistedHomology (serreFiberLocalSystemOn (B := TopCat.of B) K R hp q)
        n :=
  SpectralSequence.pageXIsoPageTwoOfTwoRowsApart (by lia)
      (isZero_serreGysin_page_two_X_of_twistedHomology τ hC
        (isZero_twistedHomology_int K R hp hT)) _ (by dsimp only; lia) ≪≫
    serreGysinPageTwoXIsoTwistedHomology K R τ hC hp d n q

/-- **The differential `d^{d+1}` between the two rows.** The differential
`H_{n'}(K; H_0(F)) ⟶ H_n(K; H_d(F))`, `n' = n + d + 1`, of the page `d + 1` of the Serre spectral
sequence, read through `serreGysinRowIso`. -/
noncomputable def serreGysinDifferential (n n' : ℕ) (_ : n' = n + d + 1) :
    (complexBasePair K).twistedHomology (serreFiberLocalSystemOn (B := TopCat.of B) K R hp 0) n' ⟶
      (complexBasePair K).twistedHomology (serreFiberLocalSystemOn (B := TopCat.of B) K R hp d)
        n :=
  (serreGysinRowIso K R τ hC hp hd hT n' 0 (Or.inl rfl)).inv ≫
    ((serreGysinSpectralSequence K (TopCat.ofHom p) R d).page (d + 1)).d _ _ ≫
    (serreGysinRowIso K R τ hC hp hd hT n d (Or.inr rfl)).hom

variable (hpK : range p ⊆ K)

/-- **The edge map to the homology of the total space.** The composite
`H_n(K; H_d(F)) ≅ E_{d+1}^{-m,0} ⟶ H_m(E)`, `m = n + d`, of `serreGysinRowIso` and
`CategoryTheory.SpectralSequence.Convergence.twoRowsApartToAbutment`. -/
noncomputable def serreGysinToHomology (n m : ℕ) (h : n + d = m) :
    (complexBasePair K).twistedHomology (serreFiberLocalSystemOn (B := TopCat.of B) K R hp d) n ⟶
      (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj
        (TopCat.of E)).homology m := by
  have hpK' : range (TopCat.ofHom p) ⊆ K := hpK
  have hE := isZero_serreGysin_page_two_X_of_twistedHomology τ hC
    (isZero_twistedHomology_int K R hp hT)
  have hd' : (1 : ℤ) ≤ d := by lia
  -- Elaborated as one term against the expected type, the composite times out.
  let V := serreGysinConvergence K (TopCat.ofHom p) R hpK' d
  let f := V.twoRowsApartToAbutment hd' hE (mem_univ (-(m : ℤ) - 1 + 1))
  let e := ((serreGysinSpectralSequence K (TopCat.ofHom p) R d).page (d + 1)).XIsoOfEq
    (by ext <;> dsimp only <;> lia : ((-n - d : ℤ), (d - d : ℤ)) = (-(m : ℤ) - 1 + 1, 0))
  let g := (serreGysinRowIso K R τ hC hp hd hT n d (Or.inr rfl)).inv ≫ e.hom ≫ f ≫
    (serreGysinAbutmentXIso K (TopCat.ofHom p) R d (-(m : ℤ) - 1 + 1) m (by lia)).hom
  exact g

/-- **The edge map from the homology of the total space.** The composite
`H_m(E) ⟶ E_{d+1}^{-m-d,d} ≅ H_m(K; H_0(F))` of
`CategoryTheory.SpectralSequence.Convergence.twoRowsApartFromAbutment` and `serreGysinRowIso`. -/
noncomputable def serreGysinFromHomology (m : ℕ) :
    (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj
        (TopCat.of E)).homology m ⟶
      (complexBasePair K).twistedHomology (serreFiberLocalSystemOn (B := TopCat.of B) K R hp 0)
        m := by
  have hpK' : range (TopCat.ofHom p) ⊆ K := hpK
  have hE := isZero_serreGysin_page_two_X_of_twistedHomology τ hC
    (isZero_twistedHomology_int K R hp hT)
  have hd' : (1 : ℤ) ≤ d := by lia
  -- Elaborated as one term against the expected type, the composite times out.
  let V := serreGysinConvergence K (TopCat.ofHom p) R hpK' d
  let f := V.twoRowsApartFromAbutment hd' hE (mem_univ (-(m : ℤ) - 1 + 1))
  let e := ((serreGysinSpectralSequence K (TopCat.ofHom p) R d).page (d + 1)).XIsoOfEq
    (by ext <;> dsimp only <;> lia :
      ((-(m : ℤ) - 1 + 1 - d : ℤ), (d : ℤ)) = (-(m : ℤ) - d, (d : ℤ) - ((0 : ℕ) : ℤ)))
  let g := (serreGysinAbutmentXIso K (TopCat.ofHom p) R d (-(m : ℤ) - 1 + 1) m (by lia)).inv ≫
    f ≫ e.hom ≫ (serreGysinRowIso K R τ hC hp hd hT m 0 (Or.inl rfl)).hom
  exact g

/-- **The exact sequence of a Serre fibration with two rows `d` apart, in homology.** Let
`p : E → B` be a Serre fibration with values in a CW complex `K ⊆ B` that contains the path
component of `b`, and `d ≥ 1` such that `H_n(K; H_q(F))` vanishes for `q ∉ {0, d}`. Then for
`m ≥ d + 1` the sequence
`H_{m+1}(K; H_0(F)) ⟶ H_{m-d}(K; H_d(F)) ⟶ H_m(E) ⟶ H_m(K; H_0(F)) ⟶ H_{m-d-1}(K; H_d(F))`
is exact, the outer maps being the differential `d^{d+1}`. -/
theorem serreGysin_exact_twistedHomology (m : ℕ) (hm : d + 1 ≤ m) :
    (ComposableArrows.mk₄ (serreGysinDifferential K R τ hC hp hd hT (m - d) (m + 1) (by lia))
      (serreGysinToHomology K R τ hC hp hd hT hpK (m - d) m (by lia))
      (serreGysinFromHomology K R τ hC hp hd hT hpK m)
      (serreGysinDifferential K R τ hC hp hd hT (m - d - 1) m (by lia))).Exact := by
  have hpK' : range (TopCat.ofHom p) ⊆ K := hpK
  have hE := isZero_serreSpectralSequence_page_three_X_of_twistedHomology τ hC
    (isZero_twistedHomology_int K R hp hT)
  have hd' : (1 : ℤ) ≤ d := by lia
  -- Applied in one step, the elaboration of `serreGysin_exact` times out.
  have h₀ := serreGysin_exact (p := TopCat.ofHom p) (d := d) K R hp hpK'
  have hS := h₀ hd' hE (-(m : ℤ) - 1)
  refine ComposableArrows.exact_of_iso ?_ hS
  refine ComposableArrows.isoMk₄
    (HomologicalComplex.XIsoOfEq ((serreGysinSpectralSequence K (TopCat.ofHom p) R d).page (d + 1))
      (by ext <;> dsimp only <;> lia : ((-(m : ℤ) - 1 - d, (d : ℤ)) : ℤ × ℤ) =
        (-((m + 1 : ℕ) : ℤ) - d, (d : ℤ) - ((0 : ℕ) : ℤ))) ≪≫
      serreGysinRowIso K R τ hC hp hd hT (m + 1) 0 (Or.inl rfl))
    (HomologicalComplex.XIsoOfEq ((serreGysinSpectralSequence K (TopCat.ofHom p) R d).page (d + 1))
      (by ext <;> dsimp only <;> lia : ((-(m : ℤ) - 1 + 1, 0) : ℤ × ℤ) =
        (-((m - d : ℕ) : ℤ) - d, (d : ℤ) - (d : ℤ))) ≪≫
      serreGysinRowIso K R τ hC hp hd hT (m - d) d (Or.inr rfl))
    (serreGysinAbutmentXIso K (TopCat.ofHom p) R d (-(m : ℤ) - 1 + 1) m (by lia))
    (HomologicalComplex.XIsoOfEq ((serreGysinSpectralSequence K (TopCat.ofHom p) R d).page (d + 1))
      (by ext <;> dsimp only <;> lia : ((-(m : ℤ) - 1 + 1 - d, (d : ℤ)) : ℤ × ℤ) =
        (-(m : ℤ) - d, (d : ℤ) - ((0 : ℕ) : ℤ))) ≪≫
      serreGysinRowIso K R τ hC hp hd hT m 0 (Or.inl rfl))
    (HomologicalComplex.XIsoOfEq ((serreGysinSpectralSequence K (TopCat.ofHom p) R d).page (d + 1))
      (by ext <;> dsimp only <;> lia : ((-(m : ℤ) - 1 + 2, 0) : ℤ × ℤ) =
        (-((m - d - 1 : ℕ) : ℤ) - d, (d : ℤ) - (d : ℤ))) ≪≫
      serreGysinRowIso K R τ hC hp hd hT (m - d - 1) d (Or.inr rfl)) ?_ ?_ ?_ ?_
  all_goals
    dsimp [serreGysinDifferential, serreGysinToHomology, serreGysinFromHomology]
    simp

end TwistedHomology

end AtlasOfSpheres.Gysin
