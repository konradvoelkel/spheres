import AtlasOfSpheres.ForTauCeti.Algebra.Homology.SpectralSequence.ShiftFiltration
import AtlasOfSpheres.ForTauCeti.Algebra.Homology.SpectralSequence.TwoRowsApart
import TauCeti.AlgebraicTopology.Singular.Fibration.Convergence
import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Reindex
import TauCeti.Algebra.Homology.SpectralSequence.Filtered.BoundedBelow

/-!
# The Serre spectral sequence in the coordinates of the Gysin sequence

Let `p : E ⟶ B` be a map into a CW complex `K ⊆ B`. TauCeti's Serre spectral sequence
(`TauCeti.TopCat.serreSpectralSequence`) is the spectral sequence of the filtration of `E` by the
preimages of the skeleta, in the native indexing of the spectral sequence of a filtered cochain
complex: the classical `E^r_{n,q}` sits at `(-2n - q + 1, n - 1)` on the page `r + 1`
(`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology`).

This file reads it in the coordinates in which two rows `d` apart give the Gysin sequence
(`CategoryTheory.SpectralSequence.Convergence.twoRowsApart_exact`), and proves that it converges
there in every degree.

* **Convergence** (`AtlasOfSpheres.Gysin.serreStrongConvergence`). With no hypothesis on `p` and no
  finiteness of `K`, the Serre spectral sequence converges strongly in every degree to the
  homology of `E`, filtered by the images of the homology of the preimages of the skeleta. This is
  Weibel's Classical Convergence Theorem for the filtration of the singular chains
  (`CochainComplex.filtrationStrongConvergenceOfBoundedBelow`): the stage `-1` is the chains of
  the empty set, and every singular chain lies in the chains of the preimage of a finite skeleton.
* **The coordinates** (`AtlasOfSpheres.Gysin.gysinEquiv`). For an integer `d`, the classical
  `E^r_{n,q}` sits at `(-n - d, d - q)` on the page `r` of
  `AtlasOfSpheres.Gysin.serreGysinSpectralSequence`, a cohomological spectral sequence from the
  page `2` (`AtlasOfSpheres.Gysin.serreGysinPageTwoXIso`): the fibre rows `q = d` and `q = 0`
  become the rows `0` and `d`, the differential `d^{d+1} : E_{n,0} ⟶ E_{n-d-1,d}` runs from the
  row `d` to the row `0`, and the total degree is minus the homological degree.
* **Convergence in these coordinates** (`AtlasOfSpheres.Gysin.serreGysinConvergence`). The
  reindexing keeps the convergence (`CategoryTheory.SpectralSequence.Convergence.reindex`) with a
  filtration degree `2P + Q + d + 1` at `(P, Q)`; renumbering the filtration of the abutment in
  degree `N` by `N + d + 1` (`CategoryTheory.SpectralSequence.Convergence.shiftFil`) turns it into
  the standard cohomological one.
* **The exact sequence** (`AtlasOfSpheres.Gysin.serreGysin_exact`). If the classical `E²_{n,q}`
  vanishes for `q ∉ {0, d}`, the sequence of `twoRowsApart_exact` is exact. In classical degrees,
  with `m = -(N + 1)`, it is `E_{m+1,0} ⟶ E_{m-d,d} ⟶ H_m(E) ⟶ E_{m,0} ⟶ E_{m-d-1,d}`, the
  outer maps being `d^{d+1}`. The identification of the abutment with `H_m(E)`
  (`TauCeti.chainFiltrationAbutmentIso`) and of `E²` with homology with local coefficients are the
  next step.

## References

* J.-P. Serre, *Homologie singulière des espaces fibrés. Applications*, Ann. of Math. 54 (1951),
  425–505, Chapter II.
* C. A. Weibel, *An introduction to homological algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, Theorem 5.5.1.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Example 5.C (the Gysin sequence).
-/

universe u

open CategoryTheory Limits Set AlgebraicTopology TauCeti TauCeti.TopCat

namespace AtlasOfSpheres.Gysin

/-! ### The coordinates -/

/-- **The coordinates of the Gysin sequence.** The bijection `(P, Q) ↦ (2P + Q + d + 1, -P - d - 1)`
of `ℤ × ℤ`. It carries the position `(-n - d, d - q)` to the position `(-2n - q + 1, n - 1)` of
the classical `E_{n,q}` in the native indexing of the spectral sequence of a filtered complex; for
`d = 0` it is TauCeti's `CochainComplex.decreasingFiltrationBidegreeEquiv`. -/
def gysinEquiv (d : ℤ) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun pq := (2 * pq.1 + pq.2 + d + 1, -pq.1 - d - 1)
  invFun ab := (-ab.2 - d - 1, ab.1 + 2 * ab.2 + d + 1)
  left_inv pq := by ext <;> dsimp <;> lia
  right_inv ab := by ext <;> dsimp <;> lia

/-- The formula of `gysinEquiv d`. -/
@[simp]
lemma gysinEquiv_apply (d : ℤ) (pq : ℤ × ℤ) :
    gysinEquiv d pq = (2 * pq.1 + pq.2 + d + 1, -pq.1 - d - 1) :=
  rfl

/-- `gysinEquiv d` carries the differentials `(r, 1 - r)` of the page `r` of a cohomological
spectral sequence to the differentials `(r + 1, -r)` of the page `r + 1` of the spectral sequence
of a filtered complex. -/
lemma gysinEquiv_rel_iff (d r : ℤ) (i j : ℤ × ℤ) :
    (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel i j ↔
      (ComplexShape.up' ((r + 1, 1 - (r + 1)) : ℤ × ℤ)).Rel (gysinEquiv d i) (gysinEquiv d j) := by
  obtain ⟨p, q⟩ := i
  obtain ⟨p', q'⟩ := j
  simp only [ComplexShape.up', gysinEquiv_apply, Prod.mk_add_mk, Prod.mk.injEq]
  lia

variable {E B : _root_.TopCat.{u}} [T2Space B] (K : Set B) [Topology.CWComplex K] (p : E ⟶ B)
  (R : Type u) [Ring R]

/-! ### Convergence -/

/-- **Strong convergence of the Serre spectral sequence in every degree.** For any map `p : E ⟶ B`
with values in a CW complex `K`, with no finiteness or dimension bound on `K`, the spectral
sequence of the filtration of `E` by the preimages of the skeleta converges strongly in every
degree to the filtered abutment, the homology of `E` (`TauCeti.chainFiltrationAbutmentIso`)
filtered by the images of the homology of the preimages of the skeleta. -/
noncomputable def serreStrongConvergence (hpK : range p ⊆ K) :
    (serreSpectralSequence K p R).StrongConvergence (BidegreeAssignment.cohomological 2) univ
      (serreSpectralObject K p R).filteredAbutment :=
  have hbot : IsZero ((chainFiltration ((singularChainComplexFunctor (ModuleCat.{u} R)).obj
      (ModuleCat.of R R)) (preimageSkeleton K p) (-1) : CochainComplex (ModuleCat.{u} R) ℤ)) := by
    rw [singularChainFiltration_eq_bot _ (preimageSkeleton_eq_empty p (by lia : (-1 : ℤ) < 0))]
    exact .of_iso (isZero_zero _) Subobject.botCoeIsoZero
  have hK (S : Set E) (hS : IsCompact S) : ∃ q, S ⊆ preimageSkeleton K p q :=
    exists_subset_preimageSkeleton_of_isCompact p.hom.continuous hpK hS
  CochainComplex.filtrationStrongConvergenceOfBoundedBelow _
    (monotone_chainFiltration _ (monotone_preimageSkeleton p)) univ
    (fun n _ ↦ ⟨-1, (HomologicalComplex.eval _ _ n).map_isZero hbot,
      (HomologicalComplex.eval _ _ (n + 1)).map_isZero hbot⟩)
    (fun n _ ↦ exists_mem_range_singularChainFiltration_arrow _ (monotone_preimageSkeleton p) hK n)
    (fun n _ ↦
      exists_mem_range_singularChainFiltration_arrow _ (monotone_preimageSkeleton p) hK (n - 1))

/-! ### The Serre spectral sequence in the coordinates of the Gysin sequence -/

/-- **The Serre spectral sequence in the coordinates of the Gysin sequence.** The Serre spectral
sequence of `p` over the CW complex `K` reindexed along `gysinEquiv d` and a shift of the pages by
`1`: a cohomological spectral sequence from the page `2` whose object at `(-n - d, d - q)` on the
page `r` is the classical `E^r_{n,q}`. -/
noncomputable def serreGysinSpectralSequence (d : ℤ) :
    SpectralSequence (ModuleCat.{u} R) (fun r ↦ ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 2 :=
  (serreSpectralSequence K p R).reindex 1 (gysinEquiv d) (gysinEquiv_rel_iff d) (by lia)

/-- The object at `(P, Q)` on the page `r` of `serreGysinSpectralSequence` is the object at
`gysinEquiv d (P, Q)` on the page `r + 1` of the Serre spectral sequence. -/
noncomputable def serreGysinPageXIso (d r : ℤ) (hr : 2 ≤ r) (pq ab : ℤ × ℤ)
    (h : gysinEquiv d pq = ab) :
    ((serreGysinSpectralSequence K p R d).page r hr).X pq ≅
      ((serreSpectralSequence K p R).page (r + 1)).X ab :=
  SpectralSequence.reindexPageXIso _ _ _ _ _ r (r + 1) hr rfl pq ab h

/-- **The second page in the coordinates of the Gysin sequence.** The object at `(-n - d, d - q)`
on the page `2` of `serreGysinSpectralSequence` is the classical `E²_{n,q}`, the object at
`(a, b)` with `b = n - 1` and `a + b = -(q + n)` on the page `3` of the Serre spectral sequence.
For a Serre fibration and natural `n` and `q`, this is the homology `H_n(B; H_q(F))` with local
coefficients (`TauCeti.TopCat.serreSpectralSequenceSecondPageXIsoTwistedHomology`). -/
noncomputable def serreGysinPageTwoXIso (d n q : ℤ) (ab : ℤ × ℤ) (hb : ab.2 = n - 1)
    (ha : ab.1 + ab.2 = -(q + n)) :
    ((serreGysinSpectralSequence K p R d).page 2 le_rfl).X (-n - d, d - q) ≅
      ((serreSpectralSequence K p R).page 3).X ab :=
  serreGysinPageXIso K p R d 2 le_rfl _ ab (by ext <;> simp <;> lia)

/-- The filtration of the abutment of `serreGysinSpectralSequence` in degree `N`: the filtration of
`H_{-N}(E)` by the images of the homology of the preimages of the skeleta, renumbered so that the
graded piece at `(P, N - P)` is the classical `F_s / F_{s-1}` with `s = -P - d`. -/
noncomputable def serreGysinAbutment (d N : ℤ) : FilteredObject (ModuleCat.{u} R) ℤᵒᵖ :=
  ((serreSpectralObject K p R).filteredAbutment N).shiftFil (N + d + 1)

/-- **Convergence of the Serre spectral sequence in the coordinates of the Gysin sequence.** With
the standard cohomological bidegree assignment `(P, Q) ↦ (P, P + Q)`, the spectral sequence
`serreGysinSpectralSequence` converges in every degree to `serreGysinAbutment`. -/
noncomputable def serreGysinConvergence (hpK : range p ⊆ K) (d : ℤ) :
    (serreGysinSpectralSequence K p R d).Convergence
      (BidegreeAssignment.cohomological 2) univ (serreGysinAbutment K p R d) :=
  ((serreStrongConvergence K p R hpK).toConvergence.reindex 1 (gysinEquiv d)
    (gysinEquiv_rel_iff d) (by lia)).shiftFil (fun N ↦ N + d + 1)
    (fun _ ↦ by simp only [BidegreeAssignment.comap_deg, BidegreeAssignment.cohomological_deg,
      gysinEquiv_apply]; lia)
    (fun _ ↦ by simp only [BidegreeAssignment.comap_fil, BidegreeAssignment.comap_deg,
      BidegreeAssignment.cohomological_fil, BidegreeAssignment.cohomological_deg,
      gysinEquiv_apply]; lia)

/-! ### Two rows `d` apart -/

variable {p} in
/-- **Vanishing outside two rows.** If the classical `E²_{n,q}` of the Serre spectral sequence of a
Serre fibration vanishes for all natural `n` and `q ∉ {0, d}`, the page `2` of
`serreGysinSpectralSequence` vanishes outside the rows `0` and `d`. Negative `n` or `q` need no
hypothesis: there the Serre spectral sequence vanishes from its first page on
(`TauCeti.TopCat.isZero_serreSpectralSequence_page_two_X`). -/
theorem isZero_serreGysin_page_two_X (hp : serreFibrations p) (d : ℤ)
    (hE : ∀ n q : ℕ, (q : ℤ) ≠ 0 → (q : ℤ) ≠ d → ∀ ab : ℤ × ℤ, ab.2 = n - 1 →
      ab.1 + ab.2 = -(q + n) → IsZero (((serreSpectralSequence K p R).page 3).X ab))
    (pq : ℤ × ℤ) (h₀ : pq.2 ≠ 0) (hd : pq.2 ≠ d) :
    IsZero (((serreGysinSpectralSequence K p R d).page 2 le_rfl).X pq) := by
  obtain ⟨P, Q⟩ := pq
  refine IsZero.of_iso ?_ (serreGysinPageXIso K p R d 2 le_rfl (P, Q) _ rfl)
  set ab := gysinEquiv d (P, Q) with hab
  have h3 (h : IsZero (((serreSpectralSequence K p R).page 2).X ab)) :
      IsZero (((serreSpectralSequence K p R).page 3).X ab) :=
    SpectralSequence.isZero_page_X_of_le _ le_rfl h 3 (by lia)
  rcases lt_or_ge (-P - d) 0 with hn | hn
  · exact h3 (isZero_serreSpectralSequence_page_two_X_of_snd_le_neg_two R K ab
      (by simp only [hab, gysinEquiv_apply]; lia))
  rcases lt_or_ge (d - Q) 0 with hq | hq
  · exact h3 (isZero_serreSpectralSequence_page_two_X hp R K ab
      (by simp only [hab, gysinEquiv_apply]; lia))
  obtain ⟨n, hn'⟩ := Int.eq_ofNat_of_zero_le hn
  obtain ⟨q, hq'⟩ := Int.eq_ofNat_of_zero_le hq
  exact hE n q (by lia) (by lia) ab (by simp only [hab, gysinEquiv_apply]; lia)
    (by simp only [hab, gysinEquiv_apply]; lia)

variable {p} in
/-- **The exact sequence of a Serre fibration with two rows `d` apart.** Let `p : E ⟶ B` be a Serre
fibration with values in a CW complex `K`, and `d ≥ 1`, such that the classical `E²_{n,q}` of its
Serre spectral sequence vanishes for `q ∉ {0, d}`. Then in the coordinates of
`serreGysinSpectralSequence`, for every `N`, the sequence
`E_{d+1}^{N-d,d} ⟶ E_{d+1}^{N+1,0} ⟶ H^{N+1} ⟶ E_{d+1}^{N+1-d,d} ⟶ E_{d+1}^{N+2,0}` is exact, the
outer maps being the differentials `d_{d+1}` and `H^{N+1}` the abutment `H_{-(N+1)}(E)`. In
classical degrees, with `m = -(N + 1)`, it is
`E²_{m+1,0} ⟶ E²_{m-d,d} ⟶ H_m(E) ⟶ E²_{m,0} ⟶ E²_{m-d-1,d}`. -/
theorem serreGysin_exact (hp : serreFibrations p) (hpK : range p ⊆ K) {d : ℤ} (hd : 1 ≤ d)
    (hE : ∀ n q : ℕ, (q : ℤ) ≠ 0 → (q : ℤ) ≠ d → ∀ ab : ℤ × ℤ, ab.2 = n - 1 →
      ab.1 + ab.2 = -(q + n) → IsZero (((serreSpectralSequence K p R).page 3).X ab)) (N : ℤ) :
    (ComposableArrows.mk₄
      (((serreGysinSpectralSequence K p R d).page (d + 1)).d (N - d, d) (N + 1, 0))
      ((serreGysinConvergence K p R hpK d).twoRowsApartToAbutment hd
        (isZero_serreGysin_page_two_X K R hp d hE) (mem_univ (N + 1)))
      ((serreGysinConvergence K p R hpK d).twoRowsApartFromAbutment hd
        (isZero_serreGysin_page_two_X K R hp d hE) (mem_univ (N + 1)))
      (((serreGysinSpectralSequence K p R d).page (d + 1)).d (N + 1 - d, d) (N + 2, 0))).Exact :=
  (serreGysinConvergence K p R hpK d).twoRowsApart_exact hd
    (isZero_serreGysin_page_two_X K R hp d hE) (mem_univ (N + 1))

end AtlasOfSpheres.Gysin
