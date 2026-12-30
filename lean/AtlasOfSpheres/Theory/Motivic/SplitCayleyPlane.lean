import TauCeti.Algebra.AlbertAlgebra.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.LinearCombination

/-!
# The points of the octonionic plane `OP² = F₄/Spin₉` over a commutative ring

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The algebra of section 0 of `proofs/motivic-op2-cells.md`, on TauCeti's split octonions
`TauCeti.Octonion R` (Zorn's vector matrices) and split Albert algebra `TauCeti.AlbertAlgebra R`.
A point of `OP²` over `R` is an element of the Albert algebra of rank one and trace one: with the
diagonal `d` and the octonion entries `x`, the six equations `d (i+1) * d (i+2) = N (x i)` and
`conj (x (i+1) * x (i+2)) = d i • x i`, and `d 0 + d 1 + d 2 = 1` (`IsRankOne`). Where `2` is
invertible these are the idempotents of trace one (`isRankOne_iff_mul_self`). The note writes
`α = d` and `c = x` with the indices `1, 2, 3`; here they are `0, 1, 2`.

## Main definitions and results

* `IsRankOne`; `rot`, the cyclic permutation of the indices, which preserves it.
* `chart`, the points with `d 0` invertible as pairs `(y₁, y₂)` of octonions with
  `1 + N y₁ + N y₂` invertible, and `chart_surj`: every such point is one. The charts at `0, 1, 2`
  cover the plane.
* `InZ`, the points with `d 0 = 0` and `x 1 = x 2 = 0`, and `zEquivQuadric`: they are the quadric
  `Q₈` of Asok, Doran and Fasel, `∑ xᵢ yᵢ = z (1 + z)` in `𝔸⁹`.
* `InL`, a maximal isotropic subspace `b = 0, w = 0` of each octonion, and `InA`: the points with
  `d 0 = 1` and `x 1, x 2 ∈ L`, an affine space `𝔸⁸` inside the chart at `0`
  (`aEquivAffine`), with `d 1 = d 2 = 0`.
* `aIdeal`, the ideal of the closed set `A`: a point lies in the complement `U` of `A` when it is
  the unit ideal (`InU`). Points of `Z`, and points with `d 1` or `d 2` invertible, lie in `U`.

## Generality

Every commutative ring `R`, fields of characteristic `2` included, except `isRankOne_iff_mul_self`,
which needs `2` invertible because the Albert product does. Nothing here uses a base field.

## References

* The split Albert algebra and its idempotents: TauCeti's `AlbertAlgebra/Basic.lean`.
* The quadric `Q_{2n}`: A. Asok, B. Doran, J. Fasel, arXiv:1408.0413, introduction.
-/

universe u

namespace AtlasOfSpheres.OP2

open TauCeti Matrix

variable {R : Type*} [CommRing R]

/-- The point of rank one and trace one: the diagonal sums to `1`, and the sharp `x^#` vanishes. -/
structure IsRankOne (A : AlbertAlgebra R) : Prop where
  /-- The trace is one. -/
  trace : A.diag 0 + A.diag 1 + A.diag 2 = 1
  /-- The diagonal equations. -/
  diag : ∀ i : Fin 3, A.diag (i + 1) * A.diag (i + 2) = Octonion.norm (A.offDiag i)
  /-- The off-diagonal equations. -/
  off : ∀ i : Fin 3,
    Octonion.conj (A.offDiag (i + 1) * A.offDiag (i + 2)) = A.diag i • A.offDiag i

/-- The base change of an element of the Albert algebra along a ring map. -/
def map {S : Type*} [CommRing S] (f : R →+* S) (A : AlbertAlgebra R) : AlbertAlgebra S :=
  ⟨f ∘ A.diag, fun i ↦ Octonion.map f (A.offDiag i)⟩

@[simp] lemma map_diag {S : Type*} [CommRing S] (f : R →+* S) (A : AlbertAlgebra R) (i : Fin 3) :
    (map f A).diag i = f (A.diag i) := rfl

@[simp] lemma map_offDiag {S : Type*} [CommRing S] (f : R →+* S) (A : AlbertAlgebra R)
    (i : Fin 3) : (map f A).offDiag i = Octonion.map f (A.offDiag i) := rfl

/-- The norm of octonions commutes with base change. -/
lemma norm_map {S : Type*} [CommRing S] (f : R →+* S) (x : Octonion R) :
    Octonion.norm (Octonion.map f x) = f (Octonion.norm x) := by
  simp [Octonion.norm_def, RingHom.map_dotProduct]

/-- Conjugation commutes with base change. -/
lemma conj_map {S : Type*} [CommRing S] (f : R →+* S) (x : Octonion R) :
    Octonion.conj (Octonion.map f x) = Octonion.map f (Octonion.conj x) := by
  refine Octonion.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_) <;> simp

/-- Base change preserves the points of the plane. -/
lemma IsRankOne.map {S : Type*} [CommRing S] (f : R →+* S) {A : AlbertAlgebra R}
    (h : IsRankOne A) : IsRankOne (OP2.map f A) where
  trace := by simp [← map_add, h.trace]
  diag i := by simp [norm_map, ← map_mul, h.diag i]
  off i := by
    rw [map_offDiag, map_offDiag, map_offDiag, ← map_mul (Octonion.map f), conj_map, h.off i]
    exact (Octonion.map_smul f _ _).trans (by rfl)

/-! ## The idempotents -/

/-- *The points are the idempotents of trace one* where `2` is invertible. -/
theorem isRankOne_iff_mul_self [Invertible (2 : R)] (A : AlbertAlgebra R) :
    IsRankOne A ↔ A * A = A ∧ A.diag 0 + A.diag 1 + A.diag 2 = 1 := by
  have key : ∀ (ht : A.diag 0 + A.diag 1 + A.diag 2 = 1),
      (∀ i : Fin 3, (A * A).diag i = A.diag i ↔
        A.diag i * (A.diag (i + 1) + A.diag (i + 2))
          = Octonion.norm (A.offDiag (i + 1)) + Octonion.norm (A.offDiag (i + 2))) := by
    intro ht i
    have hs : A.diag (i + 1) + A.diag (i + 2) = 1 - A.diag i := by
      fin_cases i <;> simp [show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
        show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] <;>
        linear_combination ht
    rw [AlbertAlgebra.mul_self_diag, hs]
    constructor <;> intro h <;> linear_combination (-1 : R) * h
  have offkey : ∀ (ht : A.diag 0 + A.diag 1 + A.diag 2 = 1) (i : Fin 3),
      (A * A).offDiag i = A.offDiag i ↔
        Octonion.conj (A.offDiag (i + 1) * A.offDiag (i + 2)) = A.diag i • A.offDiag i := by
    intro ht i
    have hs : A.diag (i + 1) + A.diag (i + 2) = 1 - A.diag i := by
      fin_cases i <;> simp [show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
        show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] <;>
        linear_combination ht
    rw [AlbertAlgebra.mul_self_offDiag, hs, sub_smul, one_smul]
    constructor <;> intro h
    · rw [← sub_eq_zero] at h ⊢
      rw [← h]; abel
    · rw [h]; abel
  constructor
  · intro h
    refine ⟨AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_), h.trace⟩
    · refine (key h.trace i).2 ?_
      have h1 := h.diag (i + 1)
      have h2 := h.diag (i + 2)
      fin_cases i <;> simp [show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
        show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at h1 h2 ⊢ <;>
        linear_combination h1 + h2
    · exact (offkey h.trace i).2 (h.off i)
  · rintro ⟨hm, ht⟩
    have hd (i : Fin 3) := (key ht i).1 (by rw [hm])
    refine ⟨ht, fun i ↦ ?_, fun i ↦ (offkey ht i).1 (by rw [hm])⟩
    have h0 := hd 0
    have h1 := hd 1
    have h2 := hd 2
    simp [show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
        show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at h0 h1 h2
    have half : ∀ a : R, a + a = 0 → a = 0 := fun a ha ↦ by
      have : (2 : R) * a = 0 := by rw [two_mul]; exact ha
      simpa using congrArg (⅟(2 : R) * ·) this
    fin_cases i <;> simp [show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
        show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    · refine sub_eq_zero.1 (half _ ?_)
      linear_combination h1 + h2 - h0
    · refine sub_eq_zero.1 (half _ ?_)
      linear_combination h2 + h0 - h1
    · refine sub_eq_zero.1 (half _ ?_)
      linear_combination h0 + h1 - h2

/-! ## The cyclic permutation -/

/-- The cyclic permutation of the three indices, moving index `0` to `1`. -/
def rot (A : AlbertAlgebra R) : AlbertAlgebra R :=
  ⟨fun i ↦ A.diag (i + 2), fun i ↦ A.offDiag (i + 2)⟩

@[simp] lemma rot_diag (A : AlbertAlgebra R) (i : Fin 3) : (rot A).diag i = A.diag (i + 2) := rfl

@[simp] lemma rot_offDiag (A : AlbertAlgebra R) (i : Fin 3) :
    (rot A).offDiag i = A.offDiag (i + 2) := rfl

lemma rot_rot_rot (A : AlbertAlgebra R) : rot (rot (rot A)) = A := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;> rfl

lemma map_rot {S : Type*} [CommRing S] (f : R →+* S) (A : AlbertAlgebra R) :
    map f (rot A) = rot (map f A) := rfl

/-- The cyclic permutation preserves the points of the plane. -/
lemma IsRankOne.rot {A : AlbertAlgebra R} (h : IsRankOne A) : IsRankOne (OP2.rot A) where
  trace := by
    change A.diag 2 + A.diag 0 + A.diag 1 = 1
    linear_combination h.trace
  diag i := by
    have := h.diag (i + 2)
    fin_cases i <;> exact this
  off i := by
    have := h.off (i + 2)
    fin_cases i <;> exact this

/-! ## The charts -/

/-- The point of the chart at `0` with coordinates `(y₁, y₂)` and `t = (1 + N y₁ + N y₂)⁻¹`. -/
def chart (y₁ y₂ : Octonion R) (t : R) : AlbertAlgebra R :=
  ⟨![t, t * Octonion.norm y₂, t * Octonion.norm y₁],
    ![t • Octonion.conj (y₁ * y₂), t • y₁, t • y₂]⟩

@[simp] lemma chart_diag0 (y₁ y₂ : Octonion R) (t : R) : (chart y₁ y₂ t).diag 0 = t := rfl
@[simp] lemma chart_diag1 (y₁ y₂ : Octonion R) (t : R) :
    (chart y₁ y₂ t).diag 1 = t * Octonion.norm y₂ := rfl
@[simp] lemma chart_diag2 (y₁ y₂ : Octonion R) (t : R) :
    (chart y₁ y₂ t).diag 2 = t * Octonion.norm y₁ := rfl
@[simp] lemma chart_off1 (y₁ y₂ : Octonion R) (t : R) : (chart y₁ y₂ t).offDiag 1 = t • y₁ := rfl
@[simp] lemma chart_off2 (y₁ y₂ : Octonion R) (t : R) : (chart y₁ y₂ t).offDiag 2 = t • y₂ := rfl

@[simp] lemma chart_off0 (y₁ y₂ : Octonion R) (t : R) :
    (chart y₁ y₂ t).offDiag 0 = t • Octonion.conj (y₁ * y₂) := rfl

/-- The chart consists of points of the plane, whenever `t (1 + N y₁ + N y₂) = 1`. -/
lemma isRankOne_chart {y₁ y₂ : Octonion R} {t : R}
    (ht : t * (1 + Octonion.norm y₁ + Octonion.norm y₂) = 1) : IsRankOne (chart y₁ y₂ t) where
  trace := by
    change t + t * Octonion.norm y₂ + t * Octonion.norm y₁ = 1
    linear_combination ht
  diag i := by
    fin_cases i
    · change (t * Octonion.norm y₂) * (t * Octonion.norm y₁)
        = Octonion.norm (t • Octonion.conj (y₁ * y₂))
      rw [Octonion.norm_smul, Octonion.norm_conj, Octonion.norm_mul]
      ring
    · change (t * Octonion.norm y₁) * t = Octonion.norm (t • y₁)
      rw [Octonion.norm_smul]
      ring
    · change t * (t * Octonion.norm y₂) = Octonion.norm (t • y₂)
      rw [Octonion.norm_smul]
      ring
  off i := by
    fin_cases i
    · change Octonion.conj ((t • y₁) * (t • y₂)) = t • (t • Octonion.conj (y₁ * y₂))
      rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul]
    · change Octonion.conj ((t • y₂) * (t • Octonion.conj (y₁ * y₂)))
        = (t * Octonion.norm y₂) • (t • y₁)
      rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, Octonion.conj_mul,
        Octonion.conj_conj, Octonion.mul_mul_conj]
      simp only [smul_smul]
      congr 1
      ring
    · change Octonion.conj ((t • Octonion.conj (y₁ * y₂)) * (t • y₁))
        = (t * Octonion.norm y₁) • (t • y₂)
      rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, Octonion.conj_mul,
        Octonion.conj_conj, Octonion.conj_mul_mul]
      simp only [smul_smul]
      congr 1
      ring

/-- *Every point with `d 0` invertible is in the chart*, with `y = (x₁, x₂) / d 0`. -/
theorem chart_surj {A : AlbertAlgebra R} (h : IsRankOne A) (u : R) (hu : u * A.diag 0 = 1) :
    A = chart (u • A.offDiag 1) (u • A.offDiag 2) (A.diag 0) ∧
      A.diag 0 * (1 + Octonion.norm (u • A.offDiag 1) + Octonion.norm (u • A.offDiag 2)) = 1 := by
  have h1 : A.diag 2 * A.diag 0 = Octonion.norm (A.offDiag 1) := h.diag 1
  have h2 : A.diag 0 * A.diag 1 = Octonion.norm (A.offDiag 2) := h.diag 2
  have h0 : Octonion.conj (A.offDiag 1 * A.offDiag 2) = A.diag 0 • A.offDiag 0 := h.off 0
  have n1 : Octonion.norm (u • A.offDiag 1) = u * A.diag 2 := by
    rw [Octonion.norm_smul, ← h1]; linear_combination (u * A.diag 2) * hu
  have n2 : Octonion.norm (u • A.offDiag 2) = u * A.diag 1 := by
    rw [Octonion.norm_smul, ← h2]; linear_combination (u * A.diag 1) * hu
  have sm (i : Fin 3) : A.diag 0 • (u • A.offDiag i) = A.offDiag i := by
    rw [smul_smul, mul_comm, hu, one_smul]
  refine ⟨AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_), ?_⟩
  · fin_cases i
    · rfl
    · change A.diag 1 = A.diag 0 * Octonion.norm (u • A.offDiag 2)
      rw [n2]; linear_combination (-A.diag 1) * hu
    · change A.diag 2 = A.diag 0 * Octonion.norm (u • A.offDiag 1)
      rw [n1]; linear_combination (-A.diag 2) * hu
  · fin_cases i
    · change A.offDiag 0
        = A.diag 0 • Octonion.conj ((u • A.offDiag 1) * (u • A.offDiag 2))
      rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, h0]
      simp only [smul_smul]
      have : A.diag 0 * (u * (u * A.diag 0)) = 1 := by
        linear_combination (u * A.diag 0 + 1) * hu
      rw [this, one_smul]
    · exact (sm 1).symm
    · exact (sm 2).symm
  · rw [n1, n2]
    linear_combination h.trace + (A.diag 1 + A.diag 2) * hu

/-- The charts at `0`, `1`, `2` cover the plane: their functions `d i` generate the unit ideal. -/
lemma span_diag_eq_top {A : AlbertAlgebra R} (h : IsRankOne A) :
    Ideal.span {A.diag 0, A.diag 1, A.diag 2} = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← h.trace]
  exact add_mem (add_mem (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
    (Ideal.subset_span (by simp))

/-! ## The line of the plane: the quadric `Q₈` -/

/-- `Z`: the points with `d 0 = 0` and `x 1 = x 2 = 0`. -/
structure InZ (A : AlbertAlgebra R) : Prop where
  /-- The plane point. -/
  rankOne : IsRankOne A
  /-- `α₁ = 0`. -/
  diag0 : A.diag 0 = 0
  /-- `c₂ = 0`. -/
  off1 : A.offDiag 1 = 0
  /-- `c₃ = 0`. -/
  off2 : A.offDiag 2 = 0

/-- The points of the quadric `Q_{2n} = {∑ xᵢ yᵢ = z (1 + z)} ⊂ 𝔸^{2n+1}` of Asok, Doran and
Fasel. -/
def Quadric (R : Type*) [CommRing R] (n : ℕ) : Type _ :=
  {p : (Fin n → R) × (Fin n → R) × R // p.1 ⬝ᵥ p.2.1 = p.2.2 * (1 + p.2.2)}

/-- *`Z` is the quadric `Q₈`*: `z = -d 1`, the coordinates of `x 0` with one sign. -/
def zEquivQuadric : {A : AlbertAlgebra R // InZ A} ≃ Quadric R 4 where
  toFun A := ⟨(![(A.1.offDiag 0).a, (A.1.offDiag 0).v 0, (A.1.offDiag 0).v 1,
      (A.1.offDiag 0).v 2], ![-(A.1.offDiag 0).b, (A.1.offDiag 0).w 0, (A.1.offDiag 0).w 1,
      (A.1.offDiag 0).w 2], -A.1.diag 1), by
    have h0 : A.1.diag 1 * A.1.diag 2 = Octonion.norm (A.1.offDiag 0) := A.2.rankOne.diag 0
    have ht := A.2.rankOne.trace
    rw [A.2.diag0, zero_add] at ht
    rw [Octonion.norm_def] at h0
    simp only [dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      dotProduct, Fin.sum_univ_three] at h0 ⊢
    linear_combination h0 - A.1.diag 1 * ht⟩
  invFun p := ⟨⟨![0, -p.1.2.2, 1 + p.1.2.2],
      ![⟨p.1.1 0, -p.1.2.1 0, ![p.1.1 1, p.1.1 2, p.1.1 3], ![p.1.2.1 1, p.1.2.1 2, p.1.2.1 3]⟩,
        0, 0]⟩,
    { rankOne :=
        { trace := by
            change (0 : R) + -p.1.2.2 + (1 + p.1.2.2) = 1
            ring
          diag := fun i ↦ by
            have hp := p.2
            simp only [dotProduct, Fin.sum_univ_four] at hp
            fin_cases i
            · change (-p.1.2.2) * (1 + p.1.2.2) = Octonion.norm (⟨p.1.1 0, -p.1.2.1 0,
                ![p.1.1 1, p.1.1 2, p.1.1 3], ![p.1.2.1 1, p.1.2.1 2, p.1.2.1 3]⟩ : Octonion R)
              rw [Octonion.norm_def]
              simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
              linear_combination hp
            · change (1 + p.1.2.2) * 0 = Octonion.norm (0 : Octonion R)
              simp
            · change 0 * (-p.1.2.2) = Octonion.norm (0 : Octonion R)
              simp
          off := fun i ↦ by
            fin_cases i
            · change Octonion.conj ((0 : Octonion R) * 0) = (0 : R) • _
              simp
            · change Octonion.conj ((0 : Octonion R) * _) = (-p.1.2.2) • (0 : Octonion R)
              simp
            · change Octonion.conj (_ * (0 : Octonion R)) = (1 + p.1.2.2) • (0 : Octonion R)
              simp }
      diag0 := rfl
      off1 := rfl
      off2 := rfl }⟩
  left_inv A := by
    have ht := A.2.rankOne.trace
    rw [A.2.diag0, zero_add] at ht
    refine Subtype.ext (AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
    · fin_cases i
      · exact A.2.diag0.symm
      · change - -A.1.diag 1 = A.1.diag 1
        ring
      · change 1 + -A.1.diag 1 = A.1.diag 2
        linear_combination (-1 : R) * ht
    · fin_cases i
      · refine Octonion.ext rfl (neg_neg _) (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;>
          fin_cases j <;> rfl
      · exact A.2.off1.symm
      · exact A.2.off2.symm
  right_inv p := by
    refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_))
    · fin_cases i <;> rfl
    · fin_cases i
      · exact neg_neg _
      all_goals rfl
    · exact neg_neg _

/-! ## The closed set `A` and its complement `U` -/

/-- `L`: a maximal isotropic subspace of the norm of an octonion, `b = 0` and `w = 0`. -/
def InL (c : Octonion R) : Prop := c.b = 0 ∧ c.w = 0

lemma InL.norm_eq_zero {c : Octonion R} (h : InL c) : Octonion.norm c = 0 := by
  rw [Octonion.norm_def, h.1, h.2]
  simp [dotProduct]

/-- The octonion of `L` with the given coordinates. -/
def ofL (a : R) (v : Fin 3 → R) : Octonion R := ⟨a, 0, v, 0⟩

lemma inL_ofL (a : R) (v : Fin 3 → R) : InL (ofL a v) := ⟨rfl, rfl⟩

/-- `A`: the points with `d 0 = 1` and `x 1, x 2 ∈ L`. -/
structure InA (A : AlbertAlgebra R) : Prop where
  /-- The plane point. -/
  rankOne : IsRankOne A
  /-- `α₁ = 1`. -/
  diag0 : A.diag 0 = 1
  /-- `c₂ ∈ L`. -/
  off1 : InL (A.offDiag 1)
  /-- `c₃ ∈ L`. -/
  off2 : InL (A.offDiag 2)

/-- A point of `A` is in the chart, with `t = 1`. -/
lemma InA.eq_chart {A : AlbertAlgebra R} (h : InA A) :
    A = chart (A.offDiag 1) (A.offDiag 2) 1 := by
  have := (chart_surj h.rankOne 1 (by rw [h.diag0, one_mul])).1
  simpa only [one_smul, h.diag0] using this

/-- A point of `A` has `d 1 = d 2 = 0`: it is in neither of the other two charts. -/
lemma InA.diag1_diag2 {A : AlbertAlgebra R} (h : InA A) : A.diag 1 = 0 ∧ A.diag 2 = 0 := by
  have e := h.eq_chart
  constructor
  · rw [e, chart_diag1, h.off2.norm_eq_zero, mul_zero]
  · rw [e, chart_diag2, h.off1.norm_eq_zero, mul_zero]

/-- *`A` is an affine space `𝔸⁸`*: the coordinates of `x 1` and `x 2` in `L`. -/
def aEquivAffine : {A : AlbertAlgebra R // InA A} ≃ (Fin 2 → R × (Fin 3 → R)) where
  toFun A i := ((A.1.offDiag (i.succ)).a, (A.1.offDiag (i.succ)).v)
  invFun f := ⟨chart (ofL (f 0).1 (f 0).2) (ofL (f 1).1 (f 1).2) 1,
    { rankOne := isRankOne_chart (by
        rw [(inL_ofL _ _).norm_eq_zero, (inL_ofL _ _).norm_eq_zero]; ring)
      diag0 := rfl
      off1 := by rw [chart_off1, one_smul]; exact inL_ofL _ _
      off2 := by rw [chart_off2, one_smul]; exact inL_ofL _ _ }⟩
  left_inv A := by
    have l1 : ofL (A.1.offDiag 1).a (A.1.offDiag 1).v = A.1.offDiag 1 :=
      Octonion.ext rfl A.2.off1.1.symm rfl A.2.off1.2.symm
    have l2 : ofL (A.1.offDiag 2).a (A.1.offDiag 2).v = A.1.offDiag 2 :=
      Octonion.ext rfl A.2.off2.1.symm rfl A.2.off2.2.symm
    refine Subtype.ext ?_
    change chart (ofL (A.1.offDiag 1).a (A.1.offDiag 1).v)
      (ofL (A.1.offDiag 2).a (A.1.offDiag 2).v) 1 = A.1
    rw [l1, l2]
    exact A.2.eq_chart.symm
  right_inv f := by
    funext i
    fin_cases i
    · change ((chart _ _ 1).offDiag 1 |>.a, (chart _ _ 1).offDiag 1 |>.v) = f 0
      rw [chart_off1, one_smul]
      rfl
    · change ((chart _ _ 1).offDiag 2 |>.a, (chart _ _ 1).offDiag 2 |>.v) = f 1
      rw [chart_off2, one_smul]
      rfl

/-- The functions that cut out `A`. -/
def aGenerators (A : AlbertAlgebra R) : Set R :=
  {A.diag 0 - 1, (A.offDiag 1).b, (A.offDiag 1).w 0, (A.offDiag 1).w 1, (A.offDiag 1).w 2,
    (A.offDiag 2).b, (A.offDiag 2).w 0, (A.offDiag 2).w 1, (A.offDiag 2).w 2}

/-- A point lies in `U`, the complement of `A`, when the functions of `A` have no common zero. -/
def InU (A : AlbertAlgebra R) : Prop := Ideal.span (aGenerators A) = ⊤

lemma aGenerators_map {S : Type*} [CommRing S] (f : R →+* S) (A : AlbertAlgebra R) :
    aGenerators (map f A) = f '' aGenerators A := by
  simp only [aGenerators, map_diag, map_offDiag, Set.image_insert_eq, Set.image_singleton,
    map_sub, map_one]
  rfl

/-- Base change preserves `U`. -/
lemma InU.map {S : Type*} [CommRing S] (f : R →+* S) {A : AlbertAlgebra R} (h : InU A) :
    InU (OP2.map f A) := by
  rw [InU, aGenerators_map, ← Ideal.map_span, h, Ideal.map_top]

/-- `Z ⊂ U`. -/
lemma InZ.inU {A : AlbertAlgebra R} (h : InZ A) : InU A := by
  refine Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (s := aGenerators A)
    (a := A.diag 0 - 1) (by simp [aGenerators])) ?_
  rw [h.diag0, zero_sub]
  exact isUnit_one.neg

/-- A point with `d 1` or `d 2` invertible is in `U`: the charts at `1` and `2` miss `A`. -/
lemma inU_of_isUnit {A : AlbertAlgebra R} (h : IsRankOne A)
    (hu : IsUnit (A.diag 1) ∨ IsUnit (A.diag 2)) : InU A := by
  set I := Ideal.span (aGenerators A) with hI
  have mem (a : R) (ha : a ∈ aGenerators A) : a ∈ I := Ideal.subset_span ha
  have hd0 : A.diag 0 - 1 ∈ I := mem _ (by simp [aGenerators])
  have hN (i : Fin 3) (hb : (A.offDiag i).b ∈ I) (hw : ∀ j, (A.offDiag i).w j ∈ I) :
      Octonion.norm (A.offDiag i) ∈ I := by
    rw [Octonion.norm_def]
    refine sub_mem (I.mul_mem_left _ hb) ?_
    exact I.sum_mem fun j _ ↦ I.mul_mem_left _ (hw j)
  have key (d : R) (hd : A.diag 0 * d ∈ I) : d ∈ I := by
    have : d = A.diag 0 * d - (A.diag 0 - 1) * d := by ring
    rw [this]
    exact sub_mem hd (I.mul_mem_right _ hd0)
  rcases hu with hu | hu
  · have hn : Octonion.norm (A.offDiag 2) ∈ I :=
      hN 2 (mem _ (by simp [aGenerators])) fun j ↦ mem _ (by fin_cases j <;> simp [aGenerators])
    have h2 : A.diag 0 * A.diag 1 = Octonion.norm (A.offDiag 2) := h.diag 2
    exact Ideal.eq_top_of_isUnit_mem _ (key _ (h2 ▸ hn)) hu
  · have hn : Octonion.norm (A.offDiag 1) ∈ I :=
      hN 1 (mem _ (by simp [aGenerators])) fun j ↦ mem _ (by fin_cases j <;> simp [aGenerators])
    have h1 : A.diag 2 * A.diag 0 = Octonion.norm (A.offDiag 1) := h.diag 1
    exact Ideal.eq_top_of_isUnit_mem _ (key _ (by rw [mul_comm, h1]; exact hn)) hu

end AtlasOfSpheres.OP2
