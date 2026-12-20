module

public import AtlasOfSpheres.Theory.Equivariant.EquivariantSuspension

/-!
# Associativity of the smash products of representation spheres

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

In the stereographic coordinates of `RepSphereSmash.lean` the smash maps are strictly associative
and commutative up to the order of the coordinates. The two cases the suspensions of the motivic
spheres need: `(S^d ∧ S¹) ∧ S^{qσ}` and `(S^d ∧ S^{qσ}) ∧ S¹` have the same map to `S^{(d+1)+qσ}`
(`RepSphere.sphereSmash_smash_circle`), and so have `S^d ∧ (S^{qσ} ∧ S^σ)` and
`(S^d ∧ S^{qσ}) ∧ S^σ` to `S^{d+(q+1)σ}` (`RepSphere.sphereSmash_smash_sign`).
-/

@[expose] public section

noncomputable section

namespace AtlasOfSpheres

namespace RepSphere

variable {m n m' n' : ℕ}

/-- The coordinates of a point of `S^{m+nσ}`, the last one being `none`. -/
def coord (x : RepSphere m n) (o : Option (Fin n ⊕ Fin m)) : ℝ :=
  (toPSph m n x : EuclideanSpace ℝ (Option (Fin n ⊕ Fin m))) o

/-- Two points of `S^{m+nσ}` with the same coordinates are equal. -/
lemma ext_coord {x y : RepSphere m n} (h : ∀ o, coord x o = coord y o) : x = y :=
  (toPSph m n).injective (Subtype.ext (by ext o; exact h o))

/-- The depth of a point: `1 -` the last coordinate. -/
def dp (x : RepSphere m n) : ℝ := 1 - coord x none

/-- The depth of `x` is the depth `PSph.dep` of its image in `PSph`. -/
lemma dp_eq (x : RepSphere m n) : dp x = PSph.dep (toPSph m n x) := rfl

/-- The depth of a point other than the base point is positive. -/
lemma dp_pos {x : RepSphere m n} (hx : x ≠ pt m n) : 0 < dp x :=
  lt_of_le_of_ne (PSph.dep_nonneg _) fun h ↦ hx ((toPSph m n).injective
    (((PSph.dep_eq_zero_iff _).1 h.symm).trans toPSph_pt.symm))

/-- The depth of a point is at most `2`. -/
lemma dp_le_two (x : RepSphere m n) : dp x ≤ 2 := PSph.dep_le_two _

/-- The last coordinate of a smash product, in terms of the depths of the factors. -/
lemma coord_smash_none (x : RepSphere m n) (y : RepSphere m' n') :
    coord (smash m n m' n' (x, y)) none =
      1 - 2 * dp x * dp y / (2 * dp x + 2 * dp y - dp x * dp y) := by
  rw [coord, toPSph_smash, PSph.reindex_apply]
  rfl

/-- The coordinates of a smash product that come from the first factor are those of `x`, scaled
by `2 dp y / (2 dp x + 2 dp y - dp x dp y)`. -/
lemma coord_smash_inl (x : RepSphere m n) (y : RepSphere m' n') (k : Fin n ⊕ Fin m) :
    coord (smash m n m' n' (x, y)) (some (smashIndex m n m' n' (.inl k))) =
      2 * dp y * coord x (some k) / (2 * dp x + 2 * dp y - dp x * dp y) := by
  rw [coord, toPSph_smash, PSph.reindex_apply, Option.map_some, Equiv.symm_apply_apply]
  rfl

/-- The coordinates of a smash product that come from the second factor are those of `y`, scaled
by `2 dp x / (2 dp x + 2 dp y - dp x dp y)`. -/
lemma coord_smash_inr (x : RepSphere m n) (y : RepSphere m' n') (k : Fin n' ⊕ Fin m') :
    coord (smash m n m' n' (x, y)) (some (smashIndex m n m' n' (.inr k))) =
      2 * dp x * coord y (some k) / (2 * dp x + 2 * dp y - dp x * dp y) := by
  rw [coord, toPSph_smash, PSph.reindex_apply, Option.map_some, Equiv.symm_apply_apply]
  rfl

/-- The depth of a smash product is `2 dp x dp y / (2 dp x + 2 dp y - dp x dp y)`. -/
lemma dp_smash (x : RepSphere m n) (y : RepSphere m' n') :
    dp (smash m n m' n' (x, y)) = 2 * dp x * dp y / (2 * dp x + 2 * dp y - dp x * dp y) := by
  rw [dp, coord_smash_none, sub_sub_cancel]

/-- Reindexing along equal dimensions does not change the last coordinate. -/
lemma coord_congr_none (h₁ : m = m') (h₂ : n = n') (x : RepSphere m n) :
    coord (congr h₁ h₂ x) none = coord x none := by
  subst h₁ h₂
  rfl

/-- Reindexing along equal dimensions carries the sign coordinate `j` to the sign coordinate
`Fin.cast h₂ j`. -/
lemma coord_congr_inl (h₁ : m = m') (h₂ : n = n') (x : RepSphere m n) (j : Fin n) :
    coord (congr h₁ h₂ x) (some (.inl (Fin.cast h₂ j))) = coord x (some (.inl j)) := by
  subst h₁ h₂
  rfl

/-- Reindexing along equal dimensions carries the trivial coordinate `j` to the trivial coordinate
`Fin.cast h₁ j`. -/
lemma coord_congr_inr (h₁ : m = m') (h₂ : n = n') (x : RepSphere m n) (j : Fin m) :
    coord (congr h₁ h₂ x) (some (.inr (Fin.cast h₁ j))) = coord x (some (.inr j)) := by
  subst h₁ h₂
  rfl

section Sphere

variable {d q : ℕ} (s : RepSphere d 0) (g : RepSphere 0 q)

/-- The last coordinate of `s ∧ g` for `s ∈ S^d` and `g ∈ S^{qσ}`, in terms of the depths. -/
lemma coord_sphereSmash_none : coord (sphereSmash d q (s, g)) none =
    1 - 2 * dp s * dp g / (2 * dp s + 2 * dp g - dp s * dp g) :=
  (coord_congr_none _ _ _).trans (coord_smash_none s g)

/-- The sign coordinates of `s ∧ g` are those of `g`, scaled by
`2 dp s / (2 dp s + 2 dp g - dp s dp g)`. -/
lemma coord_sphereSmash_inl (j : Fin q) : coord (sphereSmash d q (s, g)) (some (.inl j)) =
    2 * dp s * coord g (some (.inl j)) / (2 * dp s + 2 * dp g - dp s * dp g) := by
  have h : j = Fin.cast (Nat.zero_add q) (Fin.natAdd 0 j) := Fin.ext (by simp)
  conv_lhs => rw [h]
  exact (coord_congr_inl (Nat.add_zero d) (Nat.zero_add q) _ _).trans (coord_smash_inr s g (.inl j))

/-- The trivial coordinates of `s ∧ g` are those of `s`, scaled by
`2 dp g / (2 dp s + 2 dp g - dp s dp g)`. -/
lemma coord_sphereSmash_inr (i : Fin d) : coord (sphereSmash d q (s, g)) (some (.inr i)) =
    2 * dp g * coord s (some (.inr i)) / (2 * dp s + 2 * dp g - dp s * dp g) :=
  (coord_congr_inr (Nat.add_zero d) (Nat.zero_add q) _ i).trans (coord_smash_inl s g (.inr i))

/-- The depth of `s ∧ g` is `2 dp s dp g / (2 dp s + 2 dp g - dp s dp g)`. -/
lemma dp_sphereSmash : dp (sphereSmash d q (s, g)) =
    2 * dp s * dp g / (2 * dp s + 2 * dp g - dp s * dp g) := by
  rw [dp, coord_sphereSmash_none, sub_sub_cancel]

end Sphere

/-! ### The two identities -/

section Frac

variable {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hA' : A ≤ 2)
  (hC' : C ≤ 2)

include hA hB hA' in
/-- The denominator `2A + 2B - AB` of a smash product is positive for `0 < A, B` and `A ≤ 2`. -/
lemma den_pos : 0 < 2 * A + 2 * B - A * B := by nlinarith

include hA hB hC hA' hC' in
/-- The common denominator `4AB + 4AC + 4BC - 4ABC` of an iterated smash product is positive. -/
lemma den_triple : 0 < 4 * A * B + 4 * A * C + 4 * B * C - 4 * A * B * C := by
  have h₁ : 0 < A * B := by positivity
  have h₂ : 0 < B * C := by positivity
  have h₃ : 0 < A * C := by positivity
  nlinarith [mul_nonneg h₁.le (sub_nonneg.2 hC'), mul_nonneg h₂.le (sub_nonneg.2 hA')]

include hA hB hA' in
/-- The denominator of an iterated smash product. -/
lemma den_iter : 2 * (2 * A * B / (2 * A + 2 * B - A * B)) + 2 * C -
    2 * A * B / (2 * A + 2 * B - A * B) * C =
      (4 * A * B + 4 * A * C + 4 * B * C - 4 * A * B * C) / (2 * A + 2 * B - A * B) := by
  have h := (den_pos hA hB hA').ne'
  obtain ⟨D, hD⟩ : ∃ D, D = 2 * A + 2 * B - A * B := ⟨_, rfl⟩
  rw [← hD] at h ⊢
  rw [eq_div_iff h]
  have h' : 2 * A * B / D * D = 2 * A * B := div_mul_cancel₀ _ h
  linear_combination (2 - C) * h' + 2 * C * hD

include hA hB hC hA' hC' in
/-- A coordinate coming from the middle factor of an iterated smash product, as a quotient with the
common denominator. -/
lemma coord_iter (X : ℝ) : 2 * C * (2 * B * X / (2 * A + 2 * B - A * B)) /
    (2 * (2 * A * B / (2 * A + 2 * B - A * B)) + 2 * C -
      2 * A * B / (2 * A + 2 * B - A * B) * C) =
    4 * B * C * X / (4 * A * B + 4 * A * C + 4 * B * C - 4 * A * B * C) := by
  have h := (den_pos hA hB hA').ne'
  have h' := (den_triple hA hB hC hA' hC').ne'
  rw [den_iter hA hB hA']
  generalize 2 * A + 2 * B - A * B = D at h ⊢
  generalize 4 * A * B + 4 * A * C + 4 * B * C - 4 * A * B * C = E at h' ⊢
  field_simp
  ring

include hA hB hC hA' hC' in
/-- A coordinate coming from the first factor of an iterated smash product, as a quotient with the
common denominator. -/
lemma coord_iter_mid (X : ℝ) : 2 * C * (2 * A * X / (2 * A + 2 * B - A * B)) /
    (2 * (2 * A * B / (2 * A + 2 * B - A * B)) + 2 * C -
      2 * A * B / (2 * A + 2 * B - A * B) * C) =
    4 * A * C * X / (4 * A * B + 4 * A * C + 4 * B * C - 4 * A * B * C) := by
  have h := (den_pos hA hB hA').ne'
  have h' := (den_triple hA hB hC hA' hC').ne'
  rw [den_iter hA hB hA']
  generalize 2 * A + 2 * B - A * B = D at h ⊢
  generalize 4 * A * B + 4 * A * C + 4 * B * C - 4 * A * B * C = E at h' ⊢
  field_simp
  ring

include hA hB hC hA' hC' in
/-- A coordinate coming from the smash of the first two factors in an iterated smash product, as a
quotient with the common denominator. -/
lemma coord_iter_last (X : ℝ) : 2 * (2 * A * B / (2 * A + 2 * B - A * B)) * X /
    (2 * (2 * A * B / (2 * A + 2 * B - A * B)) + 2 * C -
      2 * A * B / (2 * A + 2 * B - A * B) * C) =
    4 * A * B * X / (4 * A * B + 4 * A * C + 4 * B * C - 4 * A * B * C) := by
  have h := (den_pos hA hB hA').ne'
  have h' := (den_triple hA hB hC hA' hC').ne'
  rw [den_iter hA hB hA']
  generalize 2 * A + 2 * B - A * B = D at h ⊢
  generalize 4 * A * B + 4 * A * C + 4 * B * C - 4 * A * B * C = E at h' ⊢
  field_simp
  ring

end Frac

variable {d q : ℕ}

/-- **`(S^d ∧ S¹) ∧ S^{qσ}` and `(S^d ∧ S^{qσ}) ∧ S¹` have the same map to `S^{(d+1)+qσ}`.** -/
theorem sphereSmash_smash_circle (s : RepSphere d 0) (c : RepSphere 1 0) (g : RepSphere 0 q) :
    sphereSmash (d + 1) q (smash d 0 1 0 (s, c), g) =
      smash d q 1 0 (sphereSmash d q (s, g), c) := by
  have hl := (isSmash_sphereSmash (d + 1) q).apply_left
  have hr := (isSmash_sphereSmash (d + 1) q).apply_right
  have kl := (isSmash_sphereSmash d q).apply_left
  have kr := (isSmash_sphereSmash d q).apply_right
  by_cases hs : s = pt d 0
  · rw [hs, kl, (isSmash d 0 1 0).apply_left, (isSmash d q 1 0).apply_left]
    exact hl g
  by_cases hc : c = pt 1 0
  · rw [hc, (isSmash d 0 1 0).apply_right, (isSmash d q 1 0).apply_right]
    exact hl g
  by_cases hg : g = pt 0 q
  · rw [hg, kr, (isSmash d q 1 0).apply_left]
    exact hr _
  have pA := dp_pos hs
  have pB := dp_pos hc
  have pC := dp_pos hg
  have qA := dp_le_two s
  have qB := dp_le_two c
  have qC := dp_le_two g
  refine ext_coord fun o ↦ ?_
  rcases o with _ | j | i
  · refine (coord_sphereSmash_none _ g).trans ((coord_smash_none _ c).trans ?_).symm
    rw [dp_smash, dp_sphereSmash]
    have e₁ := coord_iter_last pA pB pC qA qC (dp g)
    have e₂ := coord_iter_last pA pC pB qA qB (dp c)
    rw [e₁, e₂]
    ring
  · refine (coord_sphereSmash_inl _ g j).trans ((coord_smash_inl _ c (.inl j)).trans ?_).symm
    rw [dp_smash, dp_sphereSmash, coord_sphereSmash_inl,
      coord_iter_last pA pB pC qA qC, coord_iter_mid pA pC pB qA qB]
    ring
  · refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · refine (coord_sphereSmash_inr _ g _).trans ((coord_smash_inr _ c (.inr 0)).trans ?_).symm
      rw [show coord (smash d 0 1 0 (s, c)) (some (.inr (Fin.last d))) = _ from
        coord_smash_inr s c (.inr 0), dp_smash, dp_sphereSmash,
        coord_iter_mid pA pB pC qA qC, coord_iter_last pA pC pB qA qB]
      ring
    · refine (coord_sphereSmash_inr _ g _).trans ((coord_smash_inl _ c (.inr i)).trans ?_).symm
      rw [show coord (smash d 0 1 0 (s, c)) (some (.inr i.castSucc)) = _ from
        coord_smash_inl s c (.inr i), dp_smash, dp_sphereSmash, coord_sphereSmash_inr,
        coord_iter pA pB pC qA qC, coord_iter pA pC pB qA qB]
      ring

/-- **`S^d ∧ (S^{qσ} ∧ S^σ)` and `(S^d ∧ S^{qσ}) ∧ S^σ` have the same map to `S^{d+(q+1)σ}`.** -/
theorem sphereSmash_smash_sign (s : RepSphere d 0) (g : RepSphere 0 q) (z : RepSphere 0 1) :
    sphereSmash d (q + 1) (s, smash 0 q 0 1 (g, z)) =
      smash d q 0 1 (sphereSmash d q (s, g), z) := by
  have hl := (isSmash_sphereSmash d (q + 1)).apply_left
  have hr := (isSmash_sphereSmash d (q + 1)).apply_right
  have kl := (isSmash_sphereSmash d q).apply_left
  have kr := (isSmash_sphereSmash d q).apply_right
  by_cases hs : s = pt d 0
  · rw [hs, kl, (isSmash d q 0 1).apply_left]
    exact hl _
  by_cases hz : z = pt 0 1
  · rw [hz, (isSmash 0 q 0 1).apply_right, (isSmash d q 0 1).apply_right]
    exact hr s
  by_cases hg : g = pt 0 q
  · rw [hg, kr, (isSmash d q 0 1).apply_left, (isSmash 0 q 0 1).apply_left]
    exact hr _
  have pA := dp_pos hs
  have pB := dp_pos hg
  have pC := dp_pos hz
  have qA := dp_le_two s
  have qB := dp_le_two g
  have qC := dp_le_two z
  have hd : 2 * dp s + 2 * (2 * dp g * dp z / (2 * dp g + 2 * dp z - dp g * dp z)) -
      dp s * (2 * dp g * dp z / (2 * dp g + 2 * dp z - dp g * dp z)) =
      2 * (2 * dp g * dp z / (2 * dp g + 2 * dp z - dp g * dp z)) + 2 * dp s -
        2 * dp g * dp z / (2 * dp g + 2 * dp z - dp g * dp z) * dp s := by ring
  refine ext_coord fun o ↦ ?_
  rcases o with _ | j | i
  · refine (coord_sphereSmash_none s _).trans ((coord_smash_none _ z).trans ?_).symm
    rw [dp_smash, dp_sphereSmash]
    have e₁ := coord_iter_last pA pB pC qA qC (dp z)
    have e₂ := coord_iter_last pB pC pA qB qA (dp s)
    rw [e₁, hd, mul_assoc 2 (dp s), mul_comm (dp s), ← mul_assoc 2, e₂]
    ring
  · refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · refine (coord_sphereSmash_inl s _ _).trans ((coord_smash_inr _ z (.inl 0)).trans ?_).symm
      rw [show coord (smash 0 q 0 1 (g, z)) (some (.inl (Fin.last q))) = _ from
        coord_smash_inr g z (.inl 0), dp_smash, dp_sphereSmash,
        coord_iter_last pA pB pC qA qC, hd, coord_iter_mid pB pC pA qB qA]
      ring
    · refine (coord_sphereSmash_inl s _ _).trans ((coord_smash_inl _ z (.inl j)).trans ?_).symm
      rw [show coord (smash 0 q 0 1 (g, z)) (some (.inl j.castSucc)) = _ from
        coord_smash_inl g z (.inl j), dp_smash, dp_sphereSmash, coord_sphereSmash_inl,
        coord_iter_mid pA pB pC qA qC, hd, coord_iter pB pC pA qB qA]
      ring
  · refine (coord_sphereSmash_inr s _ i).trans ((coord_smash_inl _ z (.inr i)).trans ?_).symm
    rw [dp_smash, dp_sphereSmash, coord_sphereSmash_inr, coord_iter pA pB pC qA qC, hd,
      coord_iter_last pB pC pA qB qA]
    ring

end RepSphere

end AtlasOfSpheres

end
