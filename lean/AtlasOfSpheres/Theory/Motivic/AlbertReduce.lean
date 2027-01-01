import AtlasOfSpheres.Theory.Motivic.AlbertWeyl
import Mathlib.RingTheory.LocalRing.Basic

/-!
# Reduction of octonions by long root elements over a local ring

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

## Main definitions and results

* `mk d e y`: the element of the split Albert algebra with diagonal `d` and with the octonion with
  coordinates `y` in the entry `e`.
* `K L`: the elements of the Chevalley group `H A` that fix the diagonal idempotents and the basis
  octonions in the list `L`.
* `redA`, ..., `redG`: over a local ring a vector that satisfies stated conditions, for example to
  have an invertible coordinate, is brought to a basis vector by elements of `K L`, for seven lists
  `L` that grow. This is Gaussian elimination.

## Generality

Commutative local rings for `redA`, `redC`, `redE`, `redF`; every commutative ring for the rest.

## References

None was read for this file.
-/

universe u

open TauCeti Matrix AtlasOfSpheres.Sparse AtlasOfSpheres.AlbertF4 AtlasOfSpheres.Chevalley

namespace AtlasOfSpheres.OP2.RootGroup

noncomputable section

variable {A : Type u} [CommRing A]

/-- The element with diagonal `d` and with one octonion, in the entry `e`. -/
def mk (d : Fin 3 → A) (e : Fin 3) (y : Fin 8 → A) : AlbertAlgebra A := ⟨d, Pi.single e (ofCrd y)⟩

omit [CommRing A] in
lemma octCrd_ofCrd (y : Fin 8 → A) : octCrd (ofCrd y) = y := by
  funext j
  fin_cases j <;> rfl

omit [CommRing A] in
lemma ofCrd_octCrd (x : Octonion A) : ofCrd (octCrd x) = x :=
  oct_ext rfl rfl (fun j ↦ by fin_cases j <;> rfl) fun j ↦ by fin_cases j <;> rfl

lemma octCrd_zero : octCrd (0 : Octonion A) = 0 := by
  funext j
  fin_cases j <;> rfl

lemma mk_offDiag_self (d : Fin 3 → A) (e) (y : Fin 8 → A) : (mk d e y).offDiag e = ofCrd y :=
  Pi.single_eq_same _ _

lemma mk_offDiag_ne (d : Fin 3 → A) {e e'} (h : e' ≠ e) (y : Fin 8 → A) :
    (mk d e y).offDiag e' = 0 := Pi.single_eq_of_ne h _

/-- The basis octonion `p.2` in the entry `p.1`. -/
def B (p : Fin 3 × Fin 8) : AlbertAlgebra A := mk 0 p.1 (Pi.single p.2 1)

/-- The diagonal idempotents. -/
def E (i : Fin 3) : AlbertAlgebra A := ⟨Pi.single i 1, 0⟩

/-- The elements of the Chevalley group that fix the diagonal idempotents and the basis octonions
of the list. -/
def K (L : List (Fin 3 × Fin 8)) (h : F4 A) : Prop :=
  h ∈ H A ∧ (∀ i, h.1 (E i) = E i) ∧ ∀ p ∈ L, h.1 (B p) = B p

lemma K.one (L : List (Fin 3 × Fin 8)) : K L (1 : F4 A) := ⟨one_mem _, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

lemma K.mul {L : List (Fin 3 × Fin 8)} {h h' : F4 A} (k : K L h) (k' : K L h') : K L (h * h') :=
  ⟨mul_mem k.1 k'.1, fun i ↦ by rw [F4.mul_apply, k'.2.1, k.2.1],
    fun p hp ↦ by rw [F4.mul_apply, k'.2.2 p hp, k.2.2 p hp]⟩

/-- The long root `n` does not change the basis octonions of the list. -/
def ok (n : Fin 24) (L : List (Fin 3 × Fin 8)) : Bool :=
  L.all fun p ↦ (tb n p.1).1.2.1 ≠ p.2 ∧ (tb n p.1).2.2.1 ≠ p.2

/-- The vector `y` in the entry `e` can be brought to one with the property `P`. -/
def R (L : List (Fin 3 × Fin 8)) (e : Fin 3) (y : Fin 8 → A) (P : (Fin 8 → A) → Prop) : Prop :=
  ∃ h, K L h ∧ ∃ y', P y' ∧ ∀ d, h.1 (mk d e y) = mk d e y'

lemma R.of {L e y} {P : (Fin 8 → A) → Prop} (h : P y) : R L e y P :=
  ⟨1, K.one L, y, h, fun _ ↦ rfl⟩

lemma eff_zero (n e j) : eff n e (0 : Fin 8 → A) j = 0 := by simp [eff]

/-- One step with a long root element. -/
lemma R.op {L e} {y : Fin 8 → A} {P} (n : Fin 24) (s : A) (hn : ok n L = true)
    (H : ∀ y', (∀ j, y' j = y j + s * eff n e y j) → R L e y' P) : R L e y P := by
  obtain ⟨h, hh, k⟩ := exists_long n s
  have a (d) (e) (y y' : Fin 8 → A) (hy : ∀ j, y' j = y j + s * eff n e y j) :
      h.1 (mk d e y) = mk d e y' := by
    refine AlbertAlgebra.ext (k _).1 (funext fun e' ↦ ?_)
    rw [← ofCrd_octCrd ((h.1 (mk d e y)).offDiag e'), ← ofCrd_octCrd ((mk d e y').offDiag e')]
    refine congrArg ofCrd (funext fun j ↦ ?_)
    rw [(k _).2]
    by_cases c : e' = e
    · subst c
      rw [mk_offDiag_self, mk_offDiag_self, octCrd_ofCrd, octCrd_ofCrd, hy]
    · rw [mk_offDiag_ne d c, mk_offDiag_ne d c, octCrd_zero, eff_zero, mul_zero, add_zero]
  obtain ⟨h', k', y₂, p, q⟩ := H _ fun _ ↦ rfl
  refine ⟨h' * h, k'.mul ⟨hh, fun i ↦ ?_, fun p hp ↦ a _ _ _ _ fun j ↦ ?_⟩, y₂, p, fun d ↦ ?_⟩
  · refine AlbertAlgebra.ext (k _).1 (funext fun e' ↦ ?_)
    rw [← ofCrd_octCrd ((h.1 (E i)).offDiag e')]
    refine (congrArg ofCrd (funext fun j ↦ ?_)).trans (ofCrd_octCrd (0 : Octonion A))
    rw [(k _).2]
    change octCrd (0 : Octonion A) j + s * eff n e' (octCrd (0 : Octonion A)) j = _
    rw [octCrd_zero, eff_zero, mul_zero, add_zero]
  · have := List.all_eq_true.1 hn p hp
    rw [decide_eq_true_eq] at this
    rw [eff, Pi.single_eq_of_ne this.1, Pi.single_eq_of_ne this.2]
    simp
  · rw [F4.mul_apply, a d e y _ fun _ ↦ rfl, q]

set_option hygiene false in
/-- Evaluation of a step at all coordinates; the results are named `h0`, ..., `h7`. -/
macro "ev" h:ident : tactic => `(tactic|
  (have h0 := $h 0; have h1 := $h 1; have h2 := $h 2; have h3 := $h 3
   have h4 := $h 4; have h5 := $h 5; have h6 := $h 6; have h7 := $h 7
   clear $h
   simp [eff, tb] at h0 h1 h2 h3 h4 h5 h6 h7))

lemma isUnit_add [IsLocalRing A] {a b : A} (ha : ¬ IsUnit a) (hb : IsUnit b) : IsUnit (a + b) := by
  by_contra h
  have := IsLocalRing.nonunits_add h (show -a ∈ nonunits A from fun k ↦ ha (by simpa using k.neg))
  exact this (by simpa using hb)

/-! ### The entry `0`: a vector with an invertible coordinate -/

/-- The goal of `redA`. -/
def PA (y : Fin 8 → A) : Prop := y 1 = 1 ∧ ∀ j, j ≠ 0 → j ≠ 1 → y j = 0

private lemma redA1 {y : Fin 8 → A} (h : y 1 = 1) : R [] 0 y PA := by
  refine R.op 8 (y 2) (by decide) fun a ha ↦ ?_
  ev ha
  refine R.op 5 (-a 3) (by decide) fun b hb ↦ ?_
  ev hb
  refine R.op 17 (-b 4) (by decide) fun c hc ↦ ?_
  ev hc
  refine R.op 6 (c 5) (by decide) fun d hd ↦ ?_
  ev hd
  refine R.op 3 (-d 6) (by decide) fun f hf ↦ ?_
  ev hf
  refine R.op 18 (-f 7) (by decide) fun g hg ↦ ?_
  ev hg
  refine R.of ⟨by simp [*], fun j j0 j1 ↦ ?_⟩
  fin_cases j
  · exact absurd rfl j0
  · exact absurd rfl j1
  all_goals simp [*]

private lemma redA2 {y : Fin 8 → A} (h : y 2 = 1) : R [] 0 y PA := by
  refine R.op 11 (1 - y 1) (by decide) fun a ha ↦ ?_
  ev ha
  exact redA1 (by rw [h1, h]; ring)

private lemma redA3 {y : Fin 8 → A} (h : IsUnit (y 1)) : R [] 0 y PA := by
  obtain ⟨c, hc⟩ := h.exists_left_inv
  refine R.op 8 ((y 2 - 1) * c) (by decide) fun a ha ↦ ?_
  ev ha
  exact redA2 (by rw [h2]; linear_combination (1 - y 2) * hc)

/-- Over a local ring a vector with an invertible coordinate is brought to one with coordinates
`n, 1, 0, 0, 0, 0, 0, 0`. -/
theorem redA [IsLocalRing A] {y : Fin 8 → A} (h : ∃ j, IsUnit (y j)) : R [] 0 y PA := by
  have key {y : Fin 8 → A} (j : Fin 8) (hj : j ≠ 0) (h : IsUnit (y j)) : R [] 0 y PA := by
    by_cases u : IsUnit (y 1)
    · exact redA3 u
    fin_cases j
    · exact absurd rfl hj
    · exact redA3 h
    · refine R.op 11 1 (by decide) fun a ha ↦ ?_
      ev ha
      exact redA3 (h1 ▸ isUnit_add u h)
    · refine R.op 7 1 (by decide) fun a ha ↦ ?_
      ev ha
      exact redA3 (h1 ▸ isUnit_add u h.neg)
    · refine R.op 15 1 (by decide) fun a ha ↦ ?_
      ev ha
      exact redA3 (h1 ▸ isUnit_add u h.neg)
    · refine R.op 4 1 (by decide) fun a ha ↦ ?_
      ev ha
      exact redA3 (h1 ▸ isUnit_add u h)
    · refine R.op 2 1 (by decide) fun a ha ↦ ?_
      ev ha
      exact redA3 (h1 ▸ isUnit_add u h.neg)
    · refine R.op 19 1 (by decide) fun a ha ↦ ?_
      ev ha
      exact redA3 (h1 ▸ isUnit_add u h.neg)
  obtain ⟨j, hj⟩ := h
  by_cases j0 : j = 0
  · subst j0
    by_cases u : IsUnit (y 2)
    · exact key 2 (by decide) u
    refine R.op 4 1 (by decide) fun a ha ↦ ?_
    ev ha
    exact key 2 (by decide) (h2 ▸ isUnit_add u hj)
  · exact key j j0 hj

/-- A vector with first coordinate `1` is brought to one with coordinates `1, n, 0, 0, 0, 0, 0, 0`,
by elements that fix `(0, 1)`. -/
theorem redB {y : Fin 8 → A} (h : y 0 = 1) :
    R [(0, 1)] 0 y fun y ↦ y 0 = 1 ∧ ∀ j, j ≠ 0 → j ≠ 1 → y j = 0 := by
  refine R.op 4 (-y 2) (by decide) fun a ha ↦ ?_
  ev ha
  refine R.op 2 (a 3) (by decide) fun b hb ↦ ?_
  ev hb
  refine R.op 19 (b 4) (by decide) fun c hc ↦ ?_
  ev hc
  refine R.op 11 (-c 5) (by decide) fun d hd ↦ ?_
  ev hd
  refine R.op 7 (d 6) (by decide) fun f hf ↦ ?_
  ev hf
  refine R.op 15 (f 7) (by decide) fun g hg ↦ ?_
  ev hg
  refine R.of ⟨by simp [*], fun j j0 j1 ↦ ?_⟩
  fin_cases j
  · exact absurd rfl j0
  · exact absurd rfl j1
  all_goals simp [*]

/-! ### The entry `1` -/

private lemma redC1 {y : Fin 8 → A} (h : y 0 = 1)
    (z : y 1 = 0 ∧ y 5 = 0 ∧ y 6 = 0 ∧ y 7 = 0) :
    R [(0, 0), (0, 1)] 1 y
      fun y ↦ y 0 = 1 ∧ ∀ j, j ≠ 0 → y j = 0 := by
  refine R.op 14 (-y 2) (by decide) fun a ha ↦ ?_
  ev ha
  refine R.op 10 (a 3) (by decide) fun b hb ↦ ?_
  ev hb
  refine R.op 12 (b 4) (by decide) fun c hc ↦ ?_
  ev hc
  refine R.of ⟨by simp [*], fun j j0 ↦ ?_⟩
  fin_cases j <;> simp [*] at j0 ⊢

private lemma redC2 {y : Fin 8 → A} (h : IsUnit (y 2) ∨ IsUnit (y 3) ∨ IsUnit (y 4))
    (z : y 1 = 0 ∧ y 5 = 0 ∧ y 6 = 0 ∧ y 7 = 0) :
    R [(0, 0), (0, 1)] 1 y
      fun y ↦ y 0 = 1 ∧ ∀ j, j ≠ 0 → y j = 0 := by
  rcases h with h | h | h
  · obtain ⟨c, hc⟩ := h.exists_left_inv
    refine R.op 16 ((y 0 - 1) * c) (by decide) fun a ha ↦ ?_
    ev ha
    refine redC1 ?_ (by simp [*])
    rw [h0]
    linear_combination (1 - y 0) * hc
  · obtain ⟨c, hc⟩ := h.exists_left_inv
    refine R.op 13 ((1 - y 0) * c) (by decide) fun a ha ↦ ?_
    ev ha
    refine redC1 ?_ (by simp [*])
    rw [h0]
    linear_combination (1 - y 0) * hc
  · obtain ⟨c, hc⟩ := h.exists_left_inv
    refine R.op 9 ((1 - y 0) * c) (by decide) fun a ha ↦ ?_
    ev ha
    refine redC1 ?_ (by simp [*])
    rw [h0]
    linear_combination (1 - y 0) * hc

/-- The vector is brought to the basis vector `0`. -/
theorem redC [IsLocalRing A] {y : Fin 8 → A}
    (h : IsUnit (y 0) ∨ IsUnit (y 2) ∨ IsUnit (y 3) ∨ IsUnit (y 4))
    (z : y 1 = 0 ∧ y 5 = 0 ∧ y 6 = 0 ∧ y 7 = 0) :
    R [(0, 0), (0, 1)] 1 y
      fun y ↦ y 0 = 1 ∧ ∀ j, j ≠ 0 → y j = 0 := by
  by_cases u : IsUnit (y 2)
  · exact redC2 (.inl u) z
  rcases h with h | h
  · refine R.op 14 1 (by decide) fun a ha ↦ ?_
    ev ha
    exact redC2 (.inl (h2 ▸ isUnit_add u h)) (by simp [*])
  · exact redC2 h z

/-! ### The entry `1`, second vector -/

/-- The vector is brought to the basis vector `1`. -/
theorem redD {y : Fin 8 → A} (h : y 1 = 1)
    (z : y 0 = 0 ∧ y 2 = 0 ∧ y 3 = 0 ∧ y 4 = 0) :
    R [(0, 0), (0, 1), (1, 0)] 1 y
      fun y ↦ y 1 = 1 ∧ ∀ j, j ≠ 1 → y j = 0 := by
  refine R.op 16 (y 5) (by decide) fun a ha ↦ ?_
  ev ha
  refine R.op 13 (-a 6) (by decide) fun b hb ↦ ?_
  ev hb
  refine R.op 9 (-b 7) (by decide) fun c hc ↦ ?_
  ev hc
  refine R.of ⟨by simp [*], fun j j0 ↦ ?_⟩
  fin_cases j <;> simp [*] at j0 ⊢

/-! ### The entry `0`, the vector `2` -/

private lemma redE1 {y : Fin 8 → A} (h : y 2 = 1)
    (z : y 0 = 0 ∧ y 1 = 0 ∧ y 5 = 0 ∧ y 6 = 0 ∧ y 7 = 0) :
    R [(0, 0), (0, 1), (1, 0), (1, 1)] 0 y
      fun y ↦ y 2 = 1 ∧ ∀ j, j ≠ 2 → y j = 0 := by
  refine R.op 0 (-y 3) (by decide) fun a ha ↦ ?_
  ev ha
  refine R.op 21 (a 4) (by decide) fun b hb ↦ ?_
  ev hb
  refine R.of ⟨by simp [*], fun j j0 ↦ ?_⟩
  fin_cases j <;> simp [*] at j0 ⊢

private lemma redE2 {y : Fin 8 → A} (h : IsUnit (y 3) ∨ IsUnit (y 4))
    (z : y 0 = 0 ∧ y 1 = 0 ∧ y 5 = 0 ∧ y 6 = 0 ∧ y 7 = 0) :
    R [(0, 0), (0, 1), (1, 0), (1, 1)] 0 y
      fun y ↦ y 2 = 1 ∧ ∀ j, j ≠ 2 → y j = 0 := by
  rcases h with h | h
  · obtain ⟨c, hc⟩ := h.exists_left_inv
    refine R.op 1 ((y 2 - 1) * c) (by decide) fun a ha ↦ ?_
    ev ha
    refine redE1 ?_ (by simp [*])
    rw [h2]
    linear_combination (1 - y 2) * hc
  · obtain ⟨c, hc⟩ := h.exists_left_inv
    refine R.op 20 ((1 - y 2) * c) (by decide) fun a ha ↦ ?_
    ev ha
    refine redE1 ?_ (by simp [*])
    rw [h2]
    linear_combination (1 - y 2) * hc

/-- The vector is brought to the basis vector `2`. -/
theorem redE [IsLocalRing A] {y : Fin 8 → A}
    (h : IsUnit (y 2) ∨ IsUnit (y 3) ∨ IsUnit (y 4))
    (z : y 0 = 0 ∧ y 1 = 0 ∧ y 5 = 0 ∧ y 6 = 0 ∧ y 7 = 0) :
    R [(0, 0), (0, 1), (1, 0), (1, 1)] 0 y
      fun y ↦ y 2 = 1 ∧ ∀ j, j ≠ 2 → y j = 0 := by
  by_cases u : IsUnit (y 3)
  · exact redE2 (.inl u) z
  rcases h with h | h
  · refine R.op 0 1 (by decide) fun a ha ↦ ?_
    ev ha
    exact redE2 (.inl (h3 ▸ isUnit_add u h)) (by simp [*])
  · exact redE2 h z

/-! ### The entry `0`, the vector `3` -/

private lemma redF1 {y : Fin 8 → A} (h : y 3 = 1)
    (z : y 0 = 0 ∧ y 1 = 0 ∧ y 5 = 0 ∧ y 6 = 0 ∧ y 7 = 0) :
    R [(0, 0), (0, 1), (1, 0), (1, 1), (0, 2)] 0 y
      fun y ↦ y 3 = 1 ∧ ∀ j, j ≠ 3 → y j = 0 := by
  refine R.op 1 (y 2) (by decide) fun a ha ↦ ?_
  ev ha
  refine R.op 23 (a 4) (by decide) fun b hb ↦ ?_
  ev hb
  refine R.of ⟨by simp [*], fun j j0 ↦ ?_⟩
  fin_cases j <;> simp [*] at j0 ⊢

private lemma redF2 {y : Fin 8 → A} (h : IsUnit (y 4))
    (z : y 0 = 0 ∧ y 1 = 0 ∧ y 5 = 0 ∧ y 6 = 0 ∧ y 7 = 0) :
    R [(0, 0), (0, 1), (1, 0), (1, 1), (0, 2)] 0 y
      fun y ↦ y 3 = 1 ∧ ∀ j, j ≠ 3 → y j = 0 := by
  obtain ⟨c, hc⟩ := h.exists_left_inv
  refine R.op 22 ((1 - y 3) * c) (by decide) fun a ha ↦ ?_
  ev ha
  refine redF1 ?_ (by simp [*])
  rw [h3]
  linear_combination (1 - y 3) * hc

/-- The vector is brought to the basis vector `3`. -/
theorem redF [IsLocalRing A] {y : Fin 8 → A}
    (h : IsUnit (y 3) ∨ IsUnit (y 4))
    (z : y 0 = 0 ∧ y 1 = 0 ∧ y 5 = 0 ∧ y 6 = 0 ∧ y 7 = 0) :
    R [(0, 0), (0, 1), (1, 0), (1, 1), (0, 2)] 0 y
      fun y ↦ y 3 = 1 ∧ ∀ j, j ≠ 3 → y j = 0 := by
  by_cases u : IsUnit (y 4)
  · exact redF2 u z
  rcases h with h | h
  · refine R.op 23 1 (by decide) fun a ha ↦ ?_
    ev ha
    exact redF2 (h4 ▸ isUnit_add u h.neg) (by simp [*])
  · exact redF2 h z

/-! ### The entry `0`, the vector `4` -/

/-- The vector is brought to the basis vector `4`. -/
theorem redG {y : Fin 8 → A} (h : y 4 = 1)
    (z : y 0 = 0 ∧ y 1 = 0 ∧ y 5 = 0 ∧ y 6 = 0 ∧ y 7 = 0) :
    R [(0, 0), (0, 1), (1, 0), (1, 1), (0, 2), (0, 3)] 0 y
      fun y ↦ y 4 = 1 ∧ ∀ j, j ≠ 4 → y j = 0 := by
  refine R.op 20 (-y 2) (by decide) fun a ha ↦ ?_
  ev ha
  refine R.op 22 (-a 3) (by decide) fun b hb ↦ ?_
  ev hb
  refine R.of ⟨by simp [*], fun j j0 ↦ ?_⟩
  fin_cases j <;> simp [*] at j0 ⊢

end

end AtlasOfSpheres.OP2.RootGroup
