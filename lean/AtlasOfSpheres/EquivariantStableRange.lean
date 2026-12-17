import AtlasOfSpheres.EquivariantStable

/-!
# The stabilization `π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{a-p,b-q}` from the two suspensions

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The stabilization `c2Stab` (`EquivariantStable.lean`) is a composite of trivial suspensions, sign
suspensions and the inclusion of a term into the colimit over the `ρ`-suspensions. The stable range
of the equivariant suspension theorem,

`a ≤ 2p - 2`, `a - b ≤ 2(p - q) - 2`, `a - b ≤ p - 2`

(`C2StableRange`), is closed under both suspensions. So **if** the trivial and the sign suspension
are bijective in that range (`C2SuspensionsBijective`), then `c2Stab` is bijective there
(`C2SuspensionsBijective.c2Stab_bijective`). At the edge (`C2EdgeRange`, the three bounds one
larger) one `ρ`-suspension leads into the range, so if both suspensions are also surjective up to
the edge (`C2SuspensionsSurjective`), `c2Stab` is surjective there
(`C2SuspensionsSurjective.c2Stab_surjective`). This reduces the atlas statements
`c2_freudenthal_iso` and `c2_freudenthal_edge` to the two suspensions
(`c2_freudenthal_iso_of_suspensions`, `c2_freudenthal_edge_of_suspensions`).

Not proved here: that the suspensions are bijective in the range (the equivariant Freudenthal
theorem; the plan is in `research/lean-track-plan.md`, T5).
-/

namespace AtlasOfSpheres

open CategoryTheory

/-- The stable range of the equivariant suspension theorem for `π^{C₂}_{a,b}(S^{p,q})`:
`a ≤ 2p - 2`, `a - b ≤ 2(p - q) - 2` and `a - b ≤ p - 2`, without subtraction. -/
def C2StableRange (p q a b : ℕ) : Prop :=
  a + 2 ≤ 2 * p ∧ a + 2 * q + 2 ≤ 2 * p + b ∧ a + 2 ≤ p + b

theorem C2StableRange.succ {p q a b : ℕ} (h : C2StableRange p q a b) :
    C2StableRange (p + 1) q (a + 1) b := by
  unfold C2StableRange at *; omega

theorem C2StableRange.sign {p q a b : ℕ} (h : C2StableRange p q a b) :
    C2StableRange (p + 1) (q + 1) (a + 1) (b + 1) := by
  unfold C2StableRange at *; omega

theorem C2StableRange.mono_term {P Q A B n j : ℕ} (hnj : n ≤ j)
    (h : C2StableRange (P + 2 * n) (Q + n) (A + 2 * n) (B + n)) :
    C2StableRange (P + 2 * j) (Q + j) (A + 2 * j) (B + j) := by
  unfold C2StableRange at *; omega

/-- The edge of the stable range, included: `a ≤ 2p - 1`, `a - b ≤ 2(p - q) - 1` and
`a - b ≤ p - 1`. -/
def C2EdgeRange (p q a b : ℕ) : Prop :=
  a + 1 ≤ 2 * p ∧ a + 2 * q + 1 ≤ 2 * p + b ∧ a + 1 ≤ p + b

theorem C2StableRange.edge {p q a b : ℕ} (h : C2StableRange p q a b) : C2EdgeRange p q a b := by
  unfold C2StableRange at h; unfold C2EdgeRange; omega

theorem C2EdgeRange.succ {p q a b : ℕ} (h : C2EdgeRange p q a b) :
    C2EdgeRange (p + 1) q (a + 1) b := by
  unfold C2EdgeRange at *; omega

theorem C2EdgeRange.sign {p q a b : ℕ} (h : C2EdgeRange p q a b) :
    C2EdgeRange (p + 1) (q + 1) (a + 1) (b + 1) := by
  unfold C2EdgeRange at *; omega

/-- One `ρ`-suspension moves the edge into the stable range: the trivial suspension improves the
first two conditions, the sign suspension the first and the third. -/
theorem C2EdgeRange.rho {P Q A B n : ℕ} (h : C2EdgeRange (P + 2 * n) (Q + n) (A + 2 * n) (B + n)) :
    C2StableRange (P + 2 * (n + 1)) (Q + (n + 1)) (A + 2 * (n + 1)) (B + (n + 1)) := by
  unfold C2EdgeRange at h; unfold C2StableRange; omega

theorem C2Pi.cast_bijective {p q a b p' q' a' b' : ℕ} (hp : p = p') (hq : q = q') (ha : a = a')
    (hb : b = b') : Function.Bijective (C2Pi.cast hp hq ha hb) := by
  subst hp hq ha hb
  exact Function.bijective_id

theorem C2Pi.castHom_bijective {p q a b p' q' a' b' : ℕ} [NeZero (a - b)] [NeZero (a' - b')]
    (hp : p = p') (hq : q = q') (ha : a = a') (hb : b = b') :
    Function.Bijective (C2Pi.castHom hp hq ha hb) := by
  subst hp hq ha hb
  exact Function.bijective_id

/-- The hypothesis: both suspensions are bijective in the stable range. -/
structure C2SuspensionsBijective : Prop where
  /-- The trivial suspension is bijective in the stable range. -/
  trivial : ∀ (p q a b : ℕ) (hq : q ≤ p) (hb : b ≤ a), C2StableRange p q a b →
    Function.Bijective (c2Suspension p q a b hq hb)
  /-- The sign suspension is bijective in the stable range. -/
  sign : ∀ (p q a b : ℕ), q ≤ p → b ≤ a → C2StableRange p q a b →
    Function.Bijective (c2SignSuspension p q a b)

namespace C2SuspensionsBijective

variable (H : C2SuspensionsBijective)
include H

theorem suspensionIter {p q a b : ℕ} (hq : q ≤ p) (hb : b ≤ a) (h : C2StableRange p q a b)
    (k : ℕ) : Function.Bijective (c2SuspensionIter p q a b hq hb k) ∧
      C2StableRange (p + k) q (a + k) b := by
  induction k with
  | zero => exact ⟨Function.bijective_id, h⟩
  | succ k ih =>
    exact ⟨(H.trivial (p + k) q (a + k) b (by omega) (by omega) ih.2).comp ih.1, ih.2.succ⟩

theorem signSuspensionIter {p q a b : ℕ} (hq : q ≤ p) (hb : b ≤ a) (h : C2StableRange p q a b)
    (l : ℕ) : Function.Bijective (c2SignSuspensionIter p q a b l) ∧
      C2StableRange (p + l) (q + l) (a + l) (b + l) := by
  induction l with
  | zero => exact ⟨Function.bijective_id, h⟩
  | succ l ih =>
    exact ⟨(H.sign (p + l) (q + l) (a + l) (b + l) (by omega) (by omega) ih.2).comp ih.1,
      ih.2.sign⟩

/-- The `ρ`-suspension between two terms of the stabilizing sequence is bijective in the range. -/
theorem stableStep {P Q A B : ℕ} (hQ : Q ≤ P) (h2 : B + 2 ≤ A) (n : ℕ)
    (h : C2StableRange (P + 2 * n) (Q + n) (A + 2 * n) (B + n)) :
    Function.Bijective (c2StableStep P Q A B hQ h2 n) := by
  have : NeZero (A + 2 * n - (B + n)) := ⟨by omega⟩
  have : NeZero (A + 2 * (n + 1) - (B + (n + 1))) := ⟨by omega⟩
  have : NeZero (A + 2 * n + 2 - (B + n + 1)) := ⟨by omega⟩
  have : NeZero (A + 2 * n + 1 - (B + n)) := ⟨by omega⟩
  have : NeZero (A + 2 * n + 1 + 1 - (B + n + 1)) := ⟨by omega⟩
  have h1 := H.trivial (P + 2 * n) (Q + n) (A + 2 * n) (B + n) (by omega) (by omega) h
  have h2' := H.sign (P + 2 * n + 1) (Q + n) (A + 2 * n + 1) (B + n) (by omega) (by omega) h.succ
  exact (C2Pi.castHom_bijective (p' := P + 2 * (n + 1)) (q' := Q + (n + 1))
    (a' := A + 2 * (n + 1)) (b' := B + (n + 1)) (by ring) (by ring) (by ring) (by ring)).comp
    (h2'.comp h1)

/-- The inclusion of a term in the stable range into the stable stem is bijective. -/
theorem ι_bijective (s w : ℤ) (n : ℕ)
    (h : C2StableRange ((c2StableStart s w).1 + 2 * n) ((c2StableStart s w).2.1 + n)
      ((c2StableStart s w).2.2.1 + 2 * n) ((c2StableStart s w).2.2.2 + n)) :
    Function.Bijective (C2StablePi.ι s w n) := by
  have hQ := c2StableStart_le s w
  have h2 := c2StableStart_two_le s w
  have key : (c2StableSequence (c2StableStart s w).1 (c2StableStart s w).2.1
      (c2StableStart s w).2.2.1 (c2StableStart s w).2.2.2 hQ h2).IsEventuallyConstantFrom n := by
    intro j φ
    have hle : n ≤ j := leOfHom φ
    induction j, hle using Nat.le_induction with
    | base =>
      have : φ = 𝟙 _ := Subsingleton.elim _ _
      rw [this, CategoryTheory.Functor.map_id]
      infer_instance
    | succ j hj ih =>
      have e : φ = homOfLE hj ≫ homOfLE (Nat.le_add_right j 1) := Subsingleton.elim _ _
      rw [e, CategoryTheory.Functor.map_comp]
      have h1 := ih (homOfLE hj)
      have h3 : IsIso (c2StableStep (c2StableStart s w).1 (c2StableStart s w).2.1
          (c2StableStart s w).2.2.1 (c2StableStart s w).2.2.2 hQ h2 j) := by
        rw [ConcreteCategory.isIso_iff_bijective]
        exact H.stableStep hQ h2 j (h.mono_term hj)
      rw [c2StableSequence_map_succ]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h3
  have := key.isIso_ι_of_isColimit (Limits.colimit.isColimit _)
  exact (ConcreteCategory.isIso_iff_bijective _).1 this

/-- **The stabilization is bijective in the stable range**, if both suspensions are. -/
theorem c2Stab_bijective {p q a b : ℕ} {s w : ℤ} (hq : q ≤ p) (hb : b ≤ a)
    (hs : (a : ℤ) - p = s) (hw : (b : ℤ) - q = w) (h : C2StableRange p q a b) :
    Function.Bijective (c2Stab p q a b s w hq hb hs hw) := by
  have hi := c2Stab_indices p q a b s w hq hs hw
  simp only at hi
  obtain ⟨e1, e2, e3, e4⟩ := hi
  have h1 := H.suspensionIter hq hb h
    ((c2StableStart s w).1 + 2 * c2StabIndex p q - p -
      ((c2StableStart s w).2.1 + c2StabIndex p q - q))
  have h2 := H.signSuspensionIter (by omega) (by omega) h1.2
    ((c2StableStart s w).2.1 + c2StabIndex p q - q)
  have h3 := C2Pi.cast_bijective e1 e2 e3 e4
  have h4 := H.ι_bijective s w (c2StabIndex p q) (by
    have := h2.2
    unfold C2StableRange at *
    omega)
  exact (h4.comp Additive.ofMul.bijective).comp (h3.comp (h2.1.comp h1.1))

end C2SuspensionsBijective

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

theorem suspensionIter {p q a b : ℕ} (hq : q ≤ p) (hb : b ≤ a) (h : C2EdgeRange p q a b)
    (k : ℕ) : Function.Surjective (c2SuspensionIter p q a b hq hb k) ∧
      C2EdgeRange (p + k) q (a + k) b := by
  induction k with
  | zero => exact ⟨Function.surjective_id, h⟩
  | succ k ih =>
    exact ⟨(H'.trivial (p + k) q (a + k) b (by omega) (by omega) ih.2).comp ih.1, ih.2.succ⟩

theorem signSuspensionIter {p q a b : ℕ} (hq : q ≤ p) (hb : b ≤ a) (h : C2EdgeRange p q a b)
    (l : ℕ) : Function.Surjective (c2SignSuspensionIter p q a b l) ∧
      C2EdgeRange (p + l) (q + l) (a + l) (b + l) := by
  induction l with
  | zero => exact ⟨Function.surjective_id, h⟩
  | succ l ih =>
    exact ⟨(H'.sign (p + l) (q + l) (a + l) (b + l) (by omega) (by omega) ih.2).comp ih.1,
      ih.2.sign⟩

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
  have h2' := H'.sign (P + 2 * n + 1) (Q + n) (A + 2 * n + 1) (B + n) (by omega) (by omega) h.succ
  exact (C2Pi.castHom_bijective (p' := P + 2 * (n + 1)) (q' := Q + (n + 1))
    (a' := A + 2 * (n + 1)) (b' := B + (n + 1)) (by ring) (by ring) (by ring) (by ring)).2.comp
    (h2'.comp h1)

variable (H : C2SuspensionsBijective)
include H

/-- The inclusion of a term at the edge of the stable range into the stable stem is surjective. -/
theorem ι_surjective (s w : ℤ) (n : ℕ)
    (h : C2EdgeRange ((c2StableStart s w).1 + 2 * n) ((c2StableStart s w).2.1 + n)
      ((c2StableStart s w).2.2.1 + 2 * n) ((c2StableStart s w).2.2.2 + n)) :
    Function.Surjective (C2StablePi.ι s w n) := by
  have h1 := (H.ι_bijective s w (n + 1) h.rho).2
  have h0 := H'.stableStep (c2StableStart_le s w) (c2StableStart_two_le s w) n h
  have e : C2StablePi.ι s w n = c2StableStep (c2StableStart s w).1 (c2StableStart s w).2.1
      (c2StableStart s w).2.2.1 (c2StableStart s w).2.2.2 (c2StableStart_le s w)
      (c2StableStart_two_le s w) n ≫ C2StablePi.ι s w (n + 1) := by
    rw [← c2StableSequence_map_succ]
    exact (Limits.colimit.w _ (homOfLE (Nat.le_add_right n 1))).symm
  rw [e]
  exact h1.comp h0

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
  have h4 := H'.ι_surjective H s w (c2StabIndex p q) (by
    have := h2.2
    unfold C2EdgeRange at *
    omega)
  exact (h4.comp Additive.ofMul.surjective).comp (h3.comp (h2.1.comp h1.1))

end C2SuspensionsSurjective

/-- The atlas statement `c2_freudenthal_iso` (`Maps.lean`), from the two suspensions. -/
theorem c2_freudenthal_iso_of_suspensions (H : C2SuspensionsBijective) (p q a b : ℤ)
    (h : a ≤ (2 * p) - 2 ∧ a - b ≤ (2 * (p - q)) - 2 ∧ a - b ≤ p - 2) (h1 : q ≤ p) (h2 : 0 ≤ q)
    (h3 : 1 ≤ p) (h4 : b ≤ a) (h5 : 0 ≤ b) (h6 : 0 ≤ a) :
    Function.Bijective (c2Stab p.toNat q.toNat a.toNat b.toNat (-p + a) (-q + b) (by omega)
      (by omega) (by omega) (by omega)) :=
  H.c2Stab_bijective _ _ _ _ (by unfold C2StableRange; omega)

/-- The atlas statement `c2_freudenthal_edge` (`Maps.lean`), from the two suspensions. -/
theorem c2_freudenthal_edge_of_suspensions (H : C2SuspensionsBijective)
    (H' : C2SuspensionsSurjective) (p q a b : ℤ)
    (h : a ≤ (2 * p) - 1 ∧ a - b ≤ (2 * (p - q)) - 1 ∧ a - b ≤ p - 1) (h1 : q ≤ p) (h2 : 0 ≤ q)
    (h3 : 1 ≤ p) (h4 : b ≤ a) (h5 : 0 ≤ b) (h6 : 0 ≤ a) :
    Function.Surjective (c2Stab p.toNat q.toNat a.toNat b.toNat (-p + a) (-q + b) (by omega)
      (by omega) (by omega) (by omega)) :=
  H'.c2Stab_surjective H _ _ _ _ (by unfold C2EdgeRange; omega)

end AtlasOfSpheres
