module

public import AtlasOfSpheres.Theory.Equivariant.EquivariantRange
public import AtlasOfSpheres.Theory.Classical.Freudenthal
public import AtlasOfSpheres.ForTauCeti.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# The stabilization `π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{a-p,b-q}` from the two suspensions

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The stabilization `c2Stab` (`EquivariantStable.lean`) is a composite of trivial suspensions, sign
suspensions and the inclusion of a term into the colimit over the `ρ`-suspensions. So for a set
`R` of indices `(p, q, a, b)` that is closed under both suspensions (`C2SuspensionClosed`), **if**
the trivial and the sign suspension are bijective on `R` (`C2SuspensionsBijectiveOn R`), then
`c2Stab` is bijective on `R` (`C2SuspensionsBijectiveOn.c2Stab_bijective`).

* **Where the fixed points decide** (`C2FixedRange`: `a < p` and `a - b ≤ 2(p - q) - 2`) both
  suspensions are bijective: the fixed-point map is bijective for `a < p`, the fixed points of a
  trivial suspension are the suspension of the fixed points, those of a sign suspension are the
  fixed points, and the rest is Freudenthal's theorem for `S^{p-q}`. So `c2Stab` is bijective
  there (`c2Stab_bijective_of_lt`), without any hypothesis.
* **The stable range** of the equivariant suspension theorem, `a ≤ 2p - 2`,
  `a - b ≤ 2(p - q) - 2`, `a - b ≤ p - 2` (`C2StableRange`), is closed under both suspensions. At
  its edge (`C2EdgeRange`, the three bounds one larger) one `ρ`-suspension leads into the range, so
  if both suspensions are also surjective up to the edge (`C2SuspensionsSurjective`), `c2Stab` is
  surjective there. This reduces the atlas statements `c2_freudenthal_iso` and
  `c2_freudenthal_edge` to the two suspensions (`c2_freudenthal_iso_of_suspensions`,
  `c2_freudenthal_edge_of_suspensions`).

That the suspensions are bijective in the whole stable range, where `a ≥ p` and the free cells of
`S^{bσ}` matter (the equivariant Freudenthal theorem), is proved in `EquivariantFreudenthal.lean`
(`c2SuspensionsBijective`, `c2SuspensionsSurjective`).
-/

@[expose] public section

namespace AtlasOfSpheres

open CategoryTheory

/-! ## Sets of indices closed under the suspensions -/

/-- A set of indices `(p, q, a, b)` closed under the trivial and the sign suspension. -/
structure C2SuspensionClosed (R : ℕ → ℕ → ℕ → ℕ → Prop) : Prop where
  /-- Closed under the trivial suspension. -/
  succ : ∀ {p q a b : ℕ}, R p q a b → R (p + 1) q (a + 1) b
  /-- Closed under the sign suspension. -/
  sign : ∀ {p q a b : ℕ}, R p q a b → R (p + 1) (q + 1) (a + 1) (b + 1)

/-- A set of indices `R` is invariant under equalities of the four indices. -/
theorem c2Range_congr {R : ℕ → ℕ → ℕ → ℕ → Prop} {p q a b p' q' a' b' : ℕ} (hp : p = p')
    (hq : q = q') (ha : a = a') (hb : b = b') (h : R p q a b) : R p' q' a' b' := by
  subst hp hq ha hb
  exact h

/-- If `R` is closed under both suspensions and holds at the `n`-th term of the stabilizing
sequence, it holds at every later term. -/
theorem C2SuspensionClosed.term {R : ℕ → ℕ → ℕ → ℕ → Prop} (hR : C2SuspensionClosed R)
    {P Q A B n j : ℕ} (hnj : n ≤ j) (h : R (P + 2 * n) (Q + n) (A + 2 * n) (B + n)) :
    R (P + 2 * j) (Q + j) (A + 2 * j) (B + j) := by
  induction j, hnj using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact hR.sign (hR.succ ih)

/-- The stable range of the equivariant suspension theorem for `π^{C₂}_{a,b}(S^{p,q})`:
`a ≤ 2p - 2`, `a - b ≤ 2(p - q) - 2` and `a - b ≤ p - 2`, without subtraction. -/
def C2StableRange (p q a b : ℕ) : Prop :=
  a + 2 ≤ 2 * p ∧ a + 2 * q + 2 ≤ 2 * p + b ∧ a + 2 ≤ p + b

/-- The stable range is closed under both suspensions. -/
theorem c2StableRange_closed : C2SuspensionClosed C2StableRange where
  succ h := by unfold C2StableRange at *; omega
  sign h := by unfold C2StableRange at *; omega

/-- The edge of the stable range, included: `a ≤ 2p - 1`, `a - b ≤ 2(p - q) - 1` and
`a - b ≤ p - 1`. -/
def C2EdgeRange (p q a b : ℕ) : Prop :=
  a + 1 ≤ 2 * p ∧ a + 2 * q + 1 ≤ 2 * p + b ∧ a + 1 ≤ p + b

/-- The edge of the stable range is closed under both suspensions. -/
theorem c2EdgeRange_closed : C2SuspensionClosed C2EdgeRange where
  succ h := by unfold C2EdgeRange at *; omega
  sign h := by unfold C2EdgeRange at *; omega

/-- One `ρ`-suspension moves the edge into the stable range: the trivial suspension improves the
first two conditions, the sign suspension the first and the third. -/
theorem C2EdgeRange.rho {P Q A B n : ℕ} (h : C2EdgeRange (P + 2 * n) (Q + n) (A + 2 * n) (B + n)) :
    C2StableRange (P + 2 * (n + 1)) (Q + (n + 1)) (A + 2 * (n + 1)) (B + (n + 1)) := by
  unfold C2EdgeRange at h; unfold C2StableRange; omega

/-- Where the fixed points decide: `a < p` and `a - b ≤ 2(p - q) - 2`. -/
def C2FixedRange (p q a b : ℕ) : Prop :=
  a < p ∧ a + 2 * q + 2 ≤ 2 * p + b

/-- The range where the fixed points decide is closed under both suspensions. -/
theorem c2FixedRange_closed : C2SuspensionClosed C2FixedRange where
  succ h := by unfold C2FixedRange at *; omega
  sign h := by unfold C2FixedRange at *; omega

/-! ## Casts -/

/-- The cast `π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{a',b'}(S^{p',q'})` along equalities of the indices is
bijective. -/
theorem C2Pi.cast_bijective {p q a b p' q' a' b' : ℕ} (hp : p = p') (hq : q = q') (ha : a = a')
    (hb : b = b') : Function.Bijective (C2Pi.cast hp hq ha hb) := by
  subst hp hq ha hb
  exact Function.bijective_id

/-- The cast homomorphism along equalities of the indices is bijective. -/
theorem C2Pi.castHom_bijective {p q a b p' q' a' b' : ℕ} [NeZero (a - b)] [NeZero (a' - b')]
    (hp : p = p') (hq : q = q') (ha : a = a') (hb : b = b') :
    Function.Bijective (C2Pi.castHom hp hq ha hb) := by
  subst hp hq ha hb
  exact Function.bijective_id

/-- The cast `π_i(Sⁿ) → π_{i'}(S^{n'})` along equalities of the indices is bijective. -/
theorem SpherePi.cast_bijective {n n' i i' : ℕ} (hn : n = n') (hi : i = i') :
    Function.Bijective (SpherePi.cast hn hi) := by
  subst hn hi
  exact Function.bijective_id

/-! ## From the suspensions to the stabilization -/

/-- Both suspensions are bijective on `R`. -/
structure C2SuspensionsBijectiveOn (R : ℕ → ℕ → ℕ → ℕ → Prop) : Prop where
  /-- The trivial suspension is bijective on `R`. -/
  trivial : ∀ (p q a b : ℕ) (hq : q ≤ p) (hb : b ≤ a), R p q a b →
    Function.Bijective (c2Suspension p q a b hq hb)
  /-- The sign suspension is bijective on `R`. -/
  sign : ∀ (p q a b : ℕ), q ≤ p → b ≤ a → R p q a b →
    Function.Bijective (c2SignSuspension p q a b)

namespace C2SuspensionsBijectiveOn

variable {R : ℕ → ℕ → ℕ → ℕ → Prop} (H : C2SuspensionsBijectiveOn R) (hR : C2SuspensionClosed R)
include H hR

/-- Iterated trivial suspensions are bijective on `R`, and stay in `R`. -/
theorem suspensionIter {p q a b : ℕ} (hq : q ≤ p) (hb : b ≤ a) (h : R p q a b)
    (k : ℕ) : Function.Bijective (c2SuspensionIter p q a b hq hb k) ∧ R (p + k) q (a + k) b := by
  induction k with
  | zero => exact ⟨Function.bijective_id, h⟩
  | succ k ih =>
    exact ⟨(H.trivial (p + k) q (a + k) b (by omega) (by omega) ih.2).comp ih.1, hR.succ ih.2⟩

/-- Iterated sign suspensions are bijective on `R`, and stay in `R`. -/
theorem signSuspensionIter {p q a b : ℕ} (hq : q ≤ p) (hb : b ≤ a) (h : R p q a b)
    (l : ℕ) : Function.Bijective (c2SignSuspensionIter p q a b l) ∧
      R (p + l) (q + l) (a + l) (b + l) := by
  induction l with
  | zero => exact ⟨Function.bijective_id, h⟩
  | succ l ih =>
    exact ⟨(H.sign (p + l) (q + l) (a + l) (b + l) (by omega) (by omega) ih.2).comp ih.1,
      hR.sign ih.2⟩

/-- The `ρ`-suspension between two terms of the stabilizing sequence is bijective on `R`. -/
theorem stableStep {P Q A B : ℕ} (hQ : Q ≤ P) (h2 : B + 2 ≤ A) (n : ℕ)
    (h : R (P + 2 * n) (Q + n) (A + 2 * n) (B + n)) :
    Function.Bijective (c2StableStep P Q A B hQ h2 n) := by
  have : NeZero (A + 2 * n - (B + n)) := ⟨by omega⟩
  have : NeZero (A + 2 * (n + 1) - (B + (n + 1))) := ⟨by omega⟩
  have : NeZero (A + 2 * n + 2 - (B + n + 1)) := ⟨by omega⟩
  have : NeZero (A + 2 * n + 1 - (B + n)) := ⟨by omega⟩
  have : NeZero (A + 2 * n + 1 + 1 - (B + n + 1)) := ⟨by omega⟩
  have h1 := H.trivial (P + 2 * n) (Q + n) (A + 2 * n) (B + n) (by omega) (by omega) h
  have h2' := H.sign (P + 2 * n + 1) (Q + n) (A + 2 * n + 1) (B + n) (by omega) (by omega)
    (hR.succ h)
  rw [← coe_c2SuspensionHom] at h1
  rw [← coe_c2SignSuspensionHom] at h2'
  exact (C2Pi.castHom_bijective (p' := P + 2 * (n + 1)) (q' := Q + (n + 1))
    (a' := A + 2 * (n + 1)) (b' := B + (n + 1)) (by ring) (by ring) (by ring) (by ring)).comp
    (h2'.comp h1)

/-- The inclusion of a term in `R` into the stable stem is bijective. -/
theorem ι_bijective (s w : ℤ) (n : ℕ)
    (h : R ((c2StableStart s w).1 + 2 * n) ((c2StableStart s w).2.1 + n)
      ((c2StableStart s w).2.2.1 + 2 * n) ((c2StableStart s w).2.2.2 + n)) :
    Function.Bijective (C2StablePi.ι s w n) :=
  Functor.bijective_ι_ofSequence (c2StableStep _ _ _ _ (c2StableStart_le s w)
    (c2StableStart_two_le s w)) (Limits.colimit.isColimit _) fun j hj ↦
      H.stableStep hR (c2StableStart_le s w) (c2StableStart_two_le s w) j (hR.term hj h)

/-- **The stabilization is bijective on `R`**, if both suspensions are. -/
theorem c2Stab_bijective {p q a b : ℕ} {s w : ℤ} (hq : q ≤ p) (hb : b ≤ a)
    (hs : (a : ℤ) - p = s) (hw : (b : ℤ) - q = w) (h : R p q a b) :
    Function.Bijective (c2Stab p q a b s w hq hb hs hw) := by
  have hi := c2Stab_indices p q a b s w hq hs hw
  simp only at hi
  obtain ⟨e1, e2, e3, e4⟩ := hi
  have h1 := H.suspensionIter hR hq hb h
    ((c2StableStart s w).1 + 2 * c2StabIndex p q - p -
      ((c2StableStart s w).2.1 + c2StabIndex p q - q))
  have h2 := H.signSuspensionIter hR (by omega) (by omega) h1.2
    ((c2StableStart s w).2.1 + c2StabIndex p q - q)
  have h3 := C2Pi.cast_bijective e1 e2 e3 e4
  have h4 := H.ι_bijective hR s w (c2StabIndex p q) (c2Range_congr (by omega) (by omega) (by omega) (by omega) h2.2)
  exact (h4.comp Additive.ofMul.bijective).comp (h3.comp (h2.1.comp h1.1))

end C2SuspensionsBijectiveOn

/-! ## Where the fixed points decide -/

/-- For `a < p` and `a - b ≤ 2(p - q) - 2` both suspensions are bijective: on fixed points they are
the suspension of `S^{p-q}` and the identity, and the fixed-point map is bijective. -/
theorem c2SuspensionsBijectiveOn_fixedRange : C2SuspensionsBijectiveOn C2FixedRange where
  trivial p q a b hq hb h := by
    obtain ⟨h1, h2⟩ := h
    have hφ := c2FixedPoints_bijective (p := p) (q := q) (a := a) (b := b) hq hb (.inr h1)
    have hφ' := c2FixedPoints_bijective (p := p + 1) (q := q) (a := a + 1) (b := b) (by omega)
      (by omega) (.inr (by omega))
    rcases Nat.eq_zero_or_pos (a - b) with h0 | h0
    · -- both sides are `π₀` or `π₁` of a sphere of larger dimension: one point
      have s1 : Subsingleton (C2Pi p q a b) :=
        have := subsingleton_spherePi_of_lt (n := p - q) (i := a - b) (by omega)
        hφ.1.subsingleton
      have s2 : Subsingleton (C2Pi (p + 1) q (a + 1) b) :=
        have := subsingleton_spherePi_of_lt (n := p + 1 - q) (i := a + 1 - b) (by omega)
        hφ'.1.subsingleton
      exact ⟨fun x y _ ↦ Subsingleton.elim x y,
        fun y ↦ ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩⟩
    · obtain ⟨m, hm⟩ : ∃ m, a - b = m + 1 := ⟨a - b - 1, by omega⟩
      have : NeZero (p - q) := ⟨by omega⟩
      have hsusp := Freudenthal.bijective_sphereSuspensionHom (n := p - q) (k := m) (by omega) (by omega)
      have key : SpherePi.cast (by omega : p + 1 - q = p - q + 1) (by omega : a + 1 - b = m + 2) ∘
          c2FixedPoints (p + 1) q (a + 1) b ∘ c2Suspension p q a b hq hb =
          TauCeti.sphereSuspensionHom (p - q) m ∘ SpherePi.cast rfl hm ∘ c2FixedPoints p q a b :=
        funext fun x ↦ c2FixedPoints_c2Suspension p q a b m hq hb hm x
      have hall : Function.Bijective (SpherePi.cast (by omega : p + 1 - q = p - q + 1)
          (by omega : a + 1 - b = m + 2) ∘ c2FixedPoints (p + 1) q (a + 1) b ∘
          c2Suspension p q a b hq hb) := by
        rw [key]
        exact hsusp.comp ((SpherePi.cast_bijective _ _).comp hφ)
      exact (Function.Bijective.of_comp_iff' ((SpherePi.cast_bijective _ _).comp hφ') _).1 hall
  sign p q a b hq hb h := by
    obtain ⟨h1, h2⟩ := h
    have hφ := c2FixedPoints_bijective (p := p) (q := q) (a := a) (b := b) hq hb (.inr h1)
    have hφ' := c2FixedPoints_bijective (p := p + 1) (q := q + 1) (a := a + 1) (b := b + 1)
      (by omega) (by omega) (.inr (by omega))
    have key : c2FixedPoints (p + 1) (q + 1) (a + 1) (b + 1) ∘ c2SignSuspension p q a b =
        SpherePi.cast (by omega) (by omega) ∘ c2FixedPoints p q a b :=
      funext fun x ↦ c2FixedPoints_c2SignSuspension p q a b x
    have hall : Function.Bijective
        (c2FixedPoints (p + 1) (q + 1) (a + 1) (b + 1) ∘ c2SignSuspension p q a b) := by
      rw [key]
      exact (SpherePi.cast_bijective _ _).comp hφ
    exact (Function.Bijective.of_comp_iff' hφ' _).1 hall

/-- **The stabilization is bijective for `a < p` and `a - b ≤ 2(p - q) - 2`**: there the fixed
points decide, unstably and stably. -/
theorem c2Stab_bijective_of_lt {p q a b : ℕ} {s w : ℤ} (hq : q ≤ p) (hb : b ≤ a)
    (hs : (a : ℤ) - p = s) (hw : (b : ℤ) - q = w) (h1 : a < p) (h2 : a + 2 * q + 2 ≤ 2 * p + b) :
    Function.Bijective (c2Stab p q a b s w hq hb hs hw) :=
  c2SuspensionsBijectiveOn_fixedRange.c2Stab_bijective c2FixedRange_closed hq hb hs hw ⟨h1, h2⟩

/-! ## The stable range and its edge -/

/-- The hypothesis of the stable range: both suspensions are bijective in it. -/
abbrev C2SuspensionsBijective : Prop := C2SuspensionsBijectiveOn C2StableRange

/-- The hypothesis at the edge: both suspensions are surjective up to the edge of the stable
range. -/
structure C2SuspensionsSurjective : Prop where
  /-- The trivial suspension is surjective up to the edge of the stable range. -/
  trivial : ∀ (p q a b : ℕ) (hq : q ≤ p) (hb : b ≤ a), C2EdgeRange p q a b →
    Function.Surjective (c2Suspension p q a b hq hb)
  /-- The sign suspension is surjective up to the edge of the stable range. -/
  sign : ∀ (p q a b : ℕ), q ≤ p → b ≤ a → C2EdgeRange p q a b →
    Function.Surjective (c2SignSuspension p q a b)

namespace C2SuspensionsSurjective

variable (H' : C2SuspensionsSurjective)
include H'

/-- Iterated trivial suspensions are surjective at the edge, and stay at the edge. -/
theorem suspensionIter {p q a b : ℕ} (hq : q ≤ p) (hb : b ≤ a) (h : C2EdgeRange p q a b)
    (k : ℕ) : Function.Surjective (c2SuspensionIter p q a b hq hb k) ∧
      C2EdgeRange (p + k) q (a + k) b := by
  induction k with
  | zero => exact ⟨Function.surjective_id, h⟩
  | succ k ih =>
    exact ⟨(H'.trivial (p + k) q (a + k) b (by omega) (by omega) ih.2).comp ih.1,
      c2EdgeRange_closed.succ ih.2⟩

/-- Iterated sign suspensions are surjective at the edge, and stay at the edge. -/
theorem signSuspensionIter {p q a b : ℕ} (hq : q ≤ p) (hb : b ≤ a) (h : C2EdgeRange p q a b)
    (l : ℕ) : Function.Surjective (c2SignSuspensionIter p q a b l) ∧
      C2EdgeRange (p + l) (q + l) (a + l) (b + l) := by
  induction l with
  | zero => exact ⟨Function.surjective_id, h⟩
  | succ l ih =>
    exact ⟨(H'.sign (p + l) (q + l) (a + l) (b + l) (by omega) (by omega) ih.2).comp ih.1,
      c2EdgeRange_closed.sign ih.2⟩

/-- The `ρ`-suspension between two terms of the stabilizing sequence is surjective at the edge. -/
theorem stableStep {P Q A B : ℕ} (hQ : Q ≤ P) (h2 : B + 2 ≤ A) (n : ℕ)
    (h : C2EdgeRange (P + 2 * n) (Q + n) (A + 2 * n) (B + n)) :
    Function.Surjective (c2StableStep P Q A B hQ h2 n) := by
  have : NeZero (A + 2 * n - (B + n)) := ⟨by omega⟩
  have : NeZero (A + 2 * (n + 1) - (B + (n + 1))) := ⟨by omega⟩
  have : NeZero (A + 2 * n + 2 - (B + n + 1)) := ⟨by omega⟩
  have : NeZero (A + 2 * n + 1 - (B + n)) := ⟨by omega⟩
  have : NeZero (A + 2 * n + 1 + 1 - (B + n + 1)) := ⟨by omega⟩
  have h1 := H'.trivial (P + 2 * n) (Q + n) (A + 2 * n) (B + n) (by omega) (by omega) h
  have h2' := H'.sign (P + 2 * n + 1) (Q + n) (A + 2 * n + 1) (B + n) (by omega) (by omega)
    (c2EdgeRange_closed.succ h)
  rw [← coe_c2SuspensionHom] at h1
  rw [← coe_c2SignSuspensionHom] at h2'
  exact (C2Pi.castHom_bijective (p' := P + 2 * (n + 1)) (q' := Q + (n + 1))
    (a' := A + 2 * (n + 1)) (b' := B + (n + 1)) (by ring) (by ring) (by ring) (by ring)).2.comp
    (h2'.comp h1)

variable (H : C2SuspensionsBijective)
include H

/-- The inclusion of a term at the edge of the stable range into the stable stem is surjective. -/
theorem ι_surjective (s w : ℤ) (n : ℕ)
    (h : C2EdgeRange ((c2StableStart s w).1 + 2 * n) ((c2StableStart s w).2.1 + n)
      ((c2StableStart s w).2.2.1 + 2 * n) ((c2StableStart s w).2.2.2 + n)) :
    Function.Surjective (C2StablePi.ι s w n) :=
  Functor.surjective_ι_ofSequence (c2StableStep _ _ _ _ (c2StableStart_le s w)
    (c2StableStart_two_le s w)) (Limits.colimit.isColimit _) fun j hj ↦
      hj.eq_or_lt.elim
        (fun e ↦ e ▸ H'.stableStep (c2StableStart_le s w) (c2StableStart_two_le s w) n h)
        fun hlt ↦ (H.stableStep c2StableRange_closed (c2StableStart_le s w)
          (c2StableStart_two_le s w) j (c2StableRange_closed.term hlt h.rho)).2

/-- **The stabilization is surjective up to the edge of the stable range**, if both suspensions
are, and are bijective in the range. -/
theorem c2Stab_surjective {p q a b : ℕ} {s w : ℤ} (hq : q ≤ p) (hb : b ≤ a)
    (hs : (a : ℤ) - p = s) (hw : (b : ℤ) - q = w) (h : C2EdgeRange p q a b) :
    Function.Surjective (c2Stab p q a b s w hq hb hs hw) := by
  have hi := c2Stab_indices p q a b s w hq hs hw
  simp only at hi
  obtain ⟨e1, e2, e3, e4⟩ := hi
  have h1 := H'.suspensionIter hq hb h
    ((c2StableStart s w).1 + 2 * c2StabIndex p q - p -
      ((c2StableStart s w).2.1 + c2StabIndex p q - q))
  have h2 := H'.signSuspensionIter (by omega) (by omega) h1.2
    ((c2StableStart s w).2.1 + c2StabIndex p q - q)
  have h3 := (C2Pi.cast_bijective e1 e2 e3 e4).2
  have h4 := H'.ι_surjective H s w (c2StabIndex p q) (c2Range_congr (by omega) (by omega) (by omega) (by omega) h2.2)
  exact (h4.comp Additive.ofMul.surjective).comp (h3.comp (h2.1.comp h1.1))

end C2SuspensionsSurjective

/-- The atlas statement `c2_freudenthal_iso` (`Maps.lean`), from the two suspensions. -/
theorem c2_freudenthal_iso_of_suspensions (H : C2SuspensionsBijective) (p q a b : ℤ)
    (h : a ≤ (2 * p) - 2 ∧ a - b ≤ (2 * (p - q)) - 2 ∧ a - b ≤ p - 2) (h1 : q ≤ p) (h2 : 0 ≤ q)
    (h3 : 1 ≤ p) (h4 : b ≤ a) (h5 : 0 ≤ b) (h6 : 0 ≤ a) :
    Function.Bijective (c2Stab p.toNat q.toNat a.toNat b.toNat (-p + a) (-q + b) (by omega)
      (by omega) (by omega) (by omega)) :=
  H.c2Stab_bijective c2StableRange_closed _ _ _ _ (by unfold C2StableRange; omega)

/-- The atlas statement `c2_freudenthal_edge` (`Maps.lean`), from the two suspensions. -/
theorem c2_freudenthal_edge_of_suspensions (H : C2SuspensionsBijective)
    (H' : C2SuspensionsSurjective) (p q a b : ℤ)
    (h : a ≤ (2 * p) - 1 ∧ a - b ≤ (2 * (p - q)) - 1 ∧ a - b ≤ p - 1) (h1 : q ≤ p) (h2 : 0 ≤ q)
    (h3 : 1 ≤ p) (h4 : b ≤ a) (h5 : 0 ≤ b) (h6 : 0 ≤ a) :
    Function.Surjective (c2Stab p.toNat q.toNat a.toNat b.toNat (-p + a) (-q + b) (by omega)
      (by omega) (by omega) (by omega)) :=
  H'.c2Stab_surjective H _ _ _ _ (by unfold C2EdgeRange; omega)

end AtlasOfSpheres
