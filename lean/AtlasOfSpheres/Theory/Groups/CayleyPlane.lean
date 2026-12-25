import AtlasOfSpheres.Theory.Groups.OctonionCubeRoot

/-!
# The Cayley plane as an orbit of `F₄`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data.

The Cayley plane `𝕆P²` is the set of the idempotents of trace `1` of the compact Albert algebra
(`cayleyPlane`). In coordinates its equations are `x₀ + x₁ + x₂ = 1`, `N(aᵢ) = xᵢ₊₁ xᵢ₊₂` and
$\overline{a_{i+1} a_{i+2}} = x_i a_i$ (`mem_cayleyPlane_iff`). Where `x₀ ≠ 0`, an explicit
element of `F₄` moves `E₀ = diag(1, 0, 0)` to a given point (`cayleySection`): two real rotations
reach the point with the same diagonal and real entries, a twist by a cube root and a triality
element turn its entries into the right directions.

## Main results

* `cayleySection_smul`: `cayleySection X` moves `E₀` to `X`.
* `exists_smul_albE0`: `F₄` acts transitively on the Cayley plane.

## Generality

Over `ℝ`: the section takes square roots and angles. The equations hold over any field in which `2`
is invertible, with the same proof.

## References

That `F₄` acts transitively on `𝕆P²`, with stabilizer `Spin(9)`, is classical; the proof was written
for this file and follows no source. The stabilizer is not identified here.
-/

namespace AtlasOfSpheres

open TauCeti TauCeti.CayleyDickson
open scoped Quaternion

/-- The first diagonal idempotent `E₀`. -/
noncomputable def albE0 : Albert := ⟨![1, 0, 0], 0⟩

/-- The second diagonal idempotent `E₁`. -/
noncomputable def albE1 : Albert := ⟨![0, 1, 0], 0⟩

/-- The Hermitian matrix with the octonion `a` as its entry of index `0`. -/
noncomputable def albF0 (a : DivisionOctonionReal) : Albert := ⟨0, ![a, 0, 0]⟩

/-- The Hermitian matrix with the octonion `a` as its entry of index `1`. -/
noncomputable def albF1 (a : DivisionOctonionReal) : Albert := ⟨0, ![0, a, 0]⟩

/-- The Cayley plane `𝕆P²`: the idempotents of trace `1` of the Albert algebra. -/
def cayleyPlane : Set Albert := {X | X * X = X ∧ CompactAlbertAlgebra.trace X = 1}

/-- The equations of the Cayley plane in coordinates. -/
lemma mem_cayleyPlane_iff {X : Albert} : X ∈ cayleyPlane ↔
    X.diag 0 + X.diag 1 + X.diag 2 = 1 ∧
    (normSq (X.offDiag 0) = X.diag 1 * X.diag 2 ∧ normSq (X.offDiag 1) = X.diag 2 * X.diag 0 ∧
      normSq (X.offDiag 2) = X.diag 0 * X.diag 1) ∧
    star (X.offDiag 1 * X.offDiag 2) = X.diag 0 • X.offDiag 0 ∧
    star (X.offDiag 2 * X.offDiag 0) = X.diag 1 • X.offDiag 1 ∧
    star (X.offDiag 0 * X.offDiag 1) = X.diag 2 • X.offDiag 2 := by
  have hd (i) := CompactAlbertAlgebra.mul_self_diag X i
  have ho (i) := CompactAlbertAlgebra.mul_self_offDiag X i
  have hd0 := hd 0; have hd1 := hd 1; have hd2 := hd 2
  have ho0 := ho 0; have ho1 := ho 1; have ho2 := ho 2
  simp only [Fin.reduceAdd, Fin.isValue] at hd0 hd1 hd2 ho0 ho1 ho2
  simp only [cayleyPlane, Set.mem_ofPred_eq, CompactAlbertAlgebra.trace_apply, Fin.sum_univ_three]
  constructor
  · rintro ⟨h, ht⟩
    rw [h] at hd0 hd1 hd2 ho0 ho1 ho2
    refine ⟨ht, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · linear_combination (hd0 - hd1 - hd2 + (X.diag 0 - X.diag 1 - X.diag 2) * ht) / 2
    · linear_combination (hd1 - hd2 - hd0 + (X.diag 1 - X.diag 2 - X.diag 0) * ht) / 2
    · linear_combination (hd2 - hd0 - hd1 + (X.diag 2 - X.diag 0 - X.diag 1) * ht) / 2
    · rw [show X.diag 1 + X.diag 2 = 1 - X.diag 0 by linarith, ← sub_eq_iff_eq_add'] at ho0
      rw [← ho0]; module
    · rw [show X.diag 2 + X.diag 0 = 1 - X.diag 1 by linarith, ← sub_eq_iff_eq_add'] at ho1
      rw [← ho1]; module
    · rw [show X.diag 0 + X.diag 1 = 1 - X.diag 2 by linarith, ← sub_eq_iff_eq_add'] at ho2
      rw [← ho2]; module
  · rintro ⟨ht, ⟨n0, n1, n2⟩, s0, s1, s2⟩
    refine ⟨CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_), ht⟩
    · match i with
      | 0 =>
        refine hd0.trans ?_
        rw [n1, n2]; linear_combination X.diag 0 * ht
      | 1 =>
        refine hd1.trans ?_
        rw [n2, n0]; linear_combination X.diag 1 * ht
      | 2 =>
        refine hd2.trans ?_
        rw [n0, n1]; linear_combination X.diag 2 * ht
    · match i with
      | 0 =>
        refine ho0.trans ?_
        rw [s0, ← add_smul, show X.diag 1 + X.diag 2 + X.diag 0 = 1 by linarith, one_smul]
      | 1 =>
        refine ho1.trans ?_
        rw [s1, ← add_smul, show X.diag 2 + X.diag 0 + X.diag 1 = 1 by linarith, one_smul]
      | 2 =>
        refine ho2.trans ?_
        rw [s2, ← add_smul, show X.diag 0 + X.diag 1 + X.diag 2 = 1 by linarith, one_smul]

/-- `F₄` maps the Cayley plane to itself. -/
lemma smul_mem_cayleyPlane (g : F4) {X : Albert} (h : X ∈ cayleyPlane) : g • X ∈ cayleyPlane :=
  ⟨by rw [← F4.smul_mul', h.1], (g.trace_smul X).trans h.2⟩

/-- The diagonal entries of a point of the Cayley plane are not negative. -/
lemma diag_nonneg {X : Albert} (h : X ∈ cayleyPlane) (i : Fin 3) : 0 ≤ X.diag i := by
  have h1 := CompactAlbertAlgebra.mul_self_diag X i
  rw [h.1] at h1
  rw [h1]
  have := normSq_nonneg (x := X.offDiag (i + 1))
  have := normSq_nonneg (x := X.offDiag (i + 2))
  positivity

/-- `E₀` lies in the Cayley plane. -/
lemma albE0_mem : albE0 ∈ cayleyPlane := by simp [mem_cayleyPlane_iff, albE0]

/-- `E₁` lies in the Cayley plane. -/
lemma albE1_mem : albE1 ∈ cayleyPlane := by simp [mem_cayleyPlane_iff, albE1]

/-- A point of the Cayley plane with `x₀ ≠ 0` is determined by its diagonal and two entries. -/
lemma cayleyPlane_ext {X Y : Albert} (hX : X ∈ cayleyPlane) (hY : Y ∈ cayleyPlane)
    (h0 : X.diag 0 ≠ 0) (hd : X.diag = Y.diag) (h1 : X.offDiag 1 = Y.offDiag 1)
    (h2 : X.offDiag 2 = Y.offDiag 2) : X = Y := by
  refine CompactAlbertAlgebra.ext hd (funext fun i ↦ ?_)
  fin_cases i
  · have hx := (mem_cayleyPlane_iff.1 hX).2.2.1
    have hy := (mem_cayleyPlane_iff.1 hY).2.2.1
    rw [h1, h2, hy, ← hd] at hx
    exact (smul_right_injective _ h0 hx).symm
  · exact h1
  · exact h2

/-! ## The sections -/

/-- The element of `F₄` that fixes the entry `1` at the place `k` and sends the entry `1` at the
place `k + 1` to `v³`. -/
noncomputable def F4.twist (k : Fin 3) (v : DivisionOctonionReal) : F4 :=
  F4.triality k v * F4.triality (k + 2) (star v)

/-- A triality element fixes the diagonal entries. -/
lemma F4.triality_smul_diag (k z) (X : Albert) : (F4.triality k z • X).diag = X.diag := rfl

/-- `twist k v` fixes the diagonal entries. -/
lemma F4.twist_smul_diag (k v) (X : Albert) : (F4.twist k v • X).diag = X.diag := rfl

/-- A triality element acts on the octonion entries by the triality maps of the direction of `z`. -/
lemma F4.triality_smul_offDiag' (k : Fin 3) (z : DivisionOctonionReal) (X : Albert) (i : Fin 3) :
    (F4.triality k z • X).offDiag i = trialityMap (octDir z) (i - k) (X.offDiag i) := rfl

/-- The triality element of a unit octonion acts on the entries by its triality maps. -/
lemma F4.triality_smul_offDiag (k : Fin 3) {z : DivisionOctonionReal} (hz : ‖z‖ = 1) (X : Albert)
    (i : Fin 3) : (F4.triality k z • X).offDiag i = trialityMap z (i - k) (X.offDiag i) := by
  rw [F4.triality_smul, octDir_of_norm hz]

/-- `twist k v` acts on an entry by two triality maps. -/
lemma F4.twist_smul_offDiag (k : Fin 3) {v : DivisionOctonionReal} (hv : ‖v‖ = 1) (X : Albert)
    (i : Fin 3) : (F4.twist k v • X).offDiag i =
      trialityMap v (i - k) (trialityMap (star v) (i - (k + 2)) (X.offDiag i)) := by
  have hv' : ‖star v‖ = 1 := by rw [norm_star, hv]
  rw [F4.twist, mul_smul, F4.triality_smul_offDiag k hv, F4.triality_smul_offDiag _ hv']

/-- `twist k v` fixes the entry `r · 1` at the place `k`. -/
lemma F4.twist_smul_offDiag_self (k : Fin 3) {v : DivisionOctonionReal} (hv : ‖v‖ = 1)
    {X : Albert} {r : ℝ} (hX : X.offDiag k = r • 1) : (F4.twist k v • X).offDiag k = r • 1 := by
  rw [F4.twist_smul_offDiag k hv, hX, sub_self, show k - (k + 2) = 1 by simp; rfl, map_smul,
    map_smul, trialityMap_one, trialityMap_zero, one_mul, self_mul_star, normSq_of_norm hv,
    one_smul]

/-- `twist k v` sends the entry `r · 1` at the place `j = k + 1` to `r · v³`. -/
lemma F4.twist_smul_offDiag_succ {k j : Fin 3} (hj : j = k + 1) {v : DivisionOctonionReal}
    (hv : ‖v‖ = 1) {X : Albert} {r : ℝ} (hX : X.offDiag j = r • 1) :
    (F4.twist k v • X).offDiag j = r • (v * v * v) := by
  rw [F4.twist_smul_offDiag k hv, hX, hj, show k + 1 - k = 1 by simp,
    show k + 1 - (k + 2) = 2 by rw [add_sub_add_left_eq_sub]; rfl, map_smul,
    map_smul, trialityMap_one, trialityMap_two, star_star, mul_one]

/-- `twist k v` depends continuously on `v ≠ 0`. -/
lemma continuousOn_twist (k : Fin 3) : ContinuousOn (F4.twist k) {0}ᶜ := by
  refine (continuousOn_triality k).mul ((continuousOn_triality (k + 2)).comp
    (contDiff_star (n := 0)).continuous.continuousOn fun v hv ↦ ?_)
  simpa using hv

/-- The rotations that move `E₀` to the real points of the Cayley plane. -/
lemma rot_shift_smul (φ ψ : ℝ) :
    (F4.rot φ * (F4.shift * F4.rot ψ * F4.shift * F4.shift)) • albE0 =
      ⟨![Real.cos ψ ^ 2, Real.cos φ ^ 2 * Real.sin ψ ^ 2, Real.sin φ ^ 2 * Real.sin ψ ^ 2],
        ![(Real.cos φ * Real.sin φ * Real.sin ψ ^ 2) • 1,
          (Real.sin φ * (Real.cos ψ * Real.sin ψ)) • 1,
          (Real.cos φ * (Real.cos ψ * Real.sin ψ)) • 1]⟩ := by
  simp only [mul_smul, F4.shift_smul, F4.rot_smul, albertRot_apply, albE0]
  refine CompactAlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · fin_cases i <;> simp
  · fin_cases i <;> simp [CayleyDickson.star_smul, smul_smul]

/-- The section of the orbit map `F₄ → 𝕆P²`, `g ↦ g E₀`, over the points with `x₀ ≠ 0`. -/
noncomputable def cayleySection (X : Albert) : F4 :=
  F4.triality 1 (X.offDiag 1) *
    F4.twist 1 (octCbrt (octDir (X.offDiag 2) * star (octDir (X.offDiag 1)))) *
    (F4.rot (Real.arccos (√(X.diag 1) / √(1 - X.diag 0))) *
      (F4.shift * F4.rot (Real.arccos √(X.diag 0)) * F4.shift * F4.shift))

/-- The norm of an octonion from its norm form. -/
lemma norm_eq_of_normSq {a : DivisionOctonionReal} {r : ℝ} (hr : 0 ≤ r) (h : normSq a = r ^ 2) :
    ‖a‖ = r := by
  rw [norm_eq_sqrt_normSq, h, Real.sqrt_sq hr]

/-- An angle with a given cosine and sine, up to a common factor. -/
lemma cos_sin_arccos_div {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.cos (Real.arccos (√x / √(x + y))) * √(x + y) = √x ∧
      Real.sin (Real.arccos (√x / √(x + y))) * √(x + y) = √y := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0]
  · have hs := Real.sqrt_pos.2 h
    have hle : √x / √(x + y) ≤ 1 := by
      rw [div_le_one hs]; exact Real.sqrt_le_sqrt (by linarith)
    have h0 : 0 ≤ √x / √(x + y) := by positivity
    rw [Real.cos_arccos (by linarith) hle, Real.sin_arccos, div_mul_cancel₀ _ hs.ne']
    refine ⟨rfl, ?_⟩
    rw [← Real.sqrt_mul (by rw [sub_nonneg]; nlinarith), div_pow, Real.sq_sqrt hx,
      Real.sq_sqrt h.le]
    congr 1
    field_simp
    ring

/-- The real point of the Cayley plane that `cayleySection X` passes through. -/
lemma cayleySection_smul_eq {X : Albert} (hX : X ∈ cayleyPlane) : ∃ r : ℝ,
    cayleySection X • albE0 = F4.triality 1 (X.offDiag 1) •
      F4.twist 1 (octCbrt (octDir (X.offDiag 2) * star (octDir (X.offDiag 1)))) •
        (⟨![X.diag 0, X.diag 1, X.diag 2],
          ![r • 1, ‖X.offDiag 1‖ • 1, ‖X.offDiag 2‖ • 1]⟩ : Albert) := by
  obtain ⟨ht, ⟨-, n1, n2⟩, -⟩ := mem_cayleyPlane_iff.1 hX
  have p0 := diag_nonneg hX 0
  have p1 := diag_nonneg hX 1
  have p2 := diag_nonneg hX 2
  have hs : 1 - X.diag 0 = X.diag 1 + X.diag 2 := by linarith
  have hle : √(X.diag 0) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hcψ : Real.cos (Real.arccos √(X.diag 0)) = √(X.diag 0) :=
    Real.cos_arccos (by linarith [Real.sqrt_nonneg (X.diag 0)]) hle
  have hsψ : Real.sin (Real.arccos √(X.diag 0)) = √(X.diag 1 + X.diag 2) := by
    rw [Real.sin_arccos, Real.sq_sqrt p0, hs]
  obtain ⟨hc, hd⟩ := cos_sin_arccos_div p1 p2
  have hb := rot_shift_smul (Real.arccos (√(X.diag 1) / √(1 - X.diag 0)))
    (Real.arccos √(X.diag 0))
  rw [hcψ, hsψ, hs] at hb
  have m1 : ‖X.offDiag 1‖ = √(X.diag 2) * √(X.diag 0) :=
    norm_eq_of_normSq (by positivity) (by rw [mul_pow, Real.sq_sqrt p2, Real.sq_sqrt p0, n1])
  have m2 : ‖X.offDiag 2‖ = √(X.diag 1) * √(X.diag 0) :=
    norm_eq_of_normSq (by positivity)
      (by rw [mul_pow, Real.sq_sqrt p1, Real.sq_sqrt p0, n2, mul_comm])
  have e1 : Real.sin (Real.arccos (√(X.diag 1) / √(X.diag 1 + X.diag 2))) *
      (√(X.diag 0) * √(X.diag 1 + X.diag 2)) = ‖X.offDiag 1‖ := by
    rw [m1]; linear_combination √(X.diag 0) * hd
  have e2 : Real.cos (Real.arccos (√(X.diag 1) / √(X.diag 1 + X.diag 2))) *
      (√(X.diag 0) * √(X.diag 1 + X.diag 2)) = ‖X.offDiag 2‖ := by
    rw [m2]; linear_combination √(X.diag 0) * hc
  rw [e1, e2, Real.sq_sqrt p0, ← mul_pow, hc, Real.sq_sqrt p1, ← mul_pow, hd,
    Real.sq_sqrt p2] at hb
  exact ⟨_, by rw [cayleySection, mul_smul, mul_smul, hs, hb]⟩

/-- **The section is a section**: `cayleySection X` sends `E₀` to `X` if `x₀ ≠ 0`. -/
theorem cayleySection_smul {X : Albert} (hX : X ∈ cayleyPlane) (h0 : X.diag 0 ≠ 0) :
    cayleySection X • albE0 = X := by
  have hu1 := norm_octDir (X.offDiag 1)
  have hz : ‖octDir (X.offDiag 2) * star (octDir (X.offDiag 1))‖ = 1 := by
    rw [norm_mul, norm_star, hu1, norm_octDir, one_mul]
  have hv := norm_octCbrt hz
  have hmem : cayleySection X • albE0 ∈ cayleyPlane := smul_mem_cayleyPlane _ albE0_mem
  obtain ⟨r, hr⟩ := cayleySection_smul_eq hX
  have hdiag : (cayleySection X • albE0).diag = X.diag := by
    rw [hr, F4.triality_smul_diag, F4.twist_smul_diag]
    funext i
    fin_cases i <;> rfl
  refine cayleyPlane_ext hmem hX (by rwa [hdiag]) hdiag ?_ ?_
  · rw [hr, F4.triality_smul_offDiag', F4.twist_smul_offDiag_self 1 hv rfl, sub_self, map_smul,
      trialityMap_zero, mul_one, norm_smul_octDir]
  · rw [hr, F4.triality_smul_offDiag',
      F4.twist_smul_offDiag_succ (k := 1) (j := 2) rfl hv rfl,
      show (2 : Fin 3) - 1 = 1 from rfl, octCbrt_mul_mul hz, map_smul, trialityMap_one,
      mul_star_mul_right, normSq_of_norm hu1, one_smul, norm_smul_octDir]

/-- **`F₄` acts transitively on the Cayley plane.**

Proof: some diagonal entry of `X` is not `0`; a cyclic permutation moves it to the first place,
where `cayleySection` applies. -/
theorem exists_smul_albE0 {X : Albert} (hX : X ∈ cayleyPlane) : ∃ g : F4, g • albE0 = X := by
  have key (g : F4) (h : (g • X).diag 0 ≠ 0) : ∃ g : F4, g • albE0 = X :=
    ⟨g⁻¹ * cayleySection (g • X), by
      rw [mul_smul, cayleySection_smul (smul_mem_cayleyPlane g hX) h, inv_smul_smul]⟩
  have ht := (mem_cayleyPlane_iff.1 hX).1
  by_cases h0 : X.diag 0 = 0
  · by_cases h1 : X.diag 1 = 0
    · refine key (F4.shift * F4.shift) ?_
      rw [mul_smul]
      change X.diag 2 ≠ 0
      intro h2
      rw [h0, h1, h2] at ht
      norm_num at ht
    · exact key F4.shift h1
  · exact key 1 (by rwa [one_smul])

end AtlasOfSpheres
