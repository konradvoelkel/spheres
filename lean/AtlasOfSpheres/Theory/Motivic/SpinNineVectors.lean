import AtlasOfSpheres.Theory.Motivic.AlbertTransitive

/-!
# The vectors of the spin group of rank nine, acting on pairs of octonions

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.
## Main definitions and results

* `act`: the matrices `(d₀, d₂, y)` of the split Albert algebra polar to the point
  `E = diag (0, 1, 0)`, of rank ten, acting on the pairs `(w₀, w₂)` of octonions, the other two
  entries. It is the cross product of the Albert algebra (`SpinNineStabilizer.lean`).
* `v9`: the nine-dimensional subspace `(a, -a, x)`; it acts as the vectors of a Clifford algebra of
  the form `a² + n(x)` (`act_act_v9`).
* `sq`: the adjoint of a pair, a matrix polar to `E`, and its polarization `sq₂`.
* `nB`: the bilinear form of the pairs, for which `act v` is selfadjoint (`nB_act`).

## Generality

Every commutative ring, `2` invertible or not.

## References

None was read for this file.
-/

universe u

namespace AtlasOfSpheres.OP2

open TauCeti Matrix

variable {R : Type*} [CommRing R]

/-- Identities of octonions, coordinate by coordinate. -/
macro "oct_ring" : tactic => `(tactic|
  (refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> (try fin_cases j) <;>
    simp [crossProduct, dotProduct, Fin.sum_univ_three, normB, Octonion.norm_def, vecHead,
      vecTail] <;> ring))

variable (R) in
/-- The matrices polar to `E`: `(d₀, d₂, y)`. -/
abbrev Vec10 : Type _ := R × R × Octonion R

variable (R) in
/-- The pairs of octonions `(w₀, w₂)`. -/
abbrev Pairs : Type _ := Octonion R × Octonion R

lemma conj_smul_mul (c : R) (x y : Octonion R) :
    Octonion.conj (c • x * y) = c • Octonion.conj (x * y) := by rw [smul_mul_assoc, map_smul]

lemma conj_mul_smul (c : R) (x y : Octonion R) :
    Octonion.conj (x * c • y) = c • Octonion.conj (x * y) := by rw [mul_smul_comm, map_smul]

/-- The action of the matrices polar to `E` on the pairs. -/
def act : Vec10 R →ₗ[R] Module.End R (Pairs R) :=
  LinearMap.mk₂ R (fun v w ↦ (Octonion.conj (v.2.2 * w.2) - v.1 • w.1,
      Octonion.conj (w.1 * v.2.2) - v.2.1 • w.2))
    (fun _ _ _ ↦ Prod.ext (by simp [add_mul, add_smul]; abel) (by simp [mul_add, add_smul]; abel))
    (fun c v w ↦ Prod.ext
      ((congrArg₂ (· - ·) (conj_smul_mul c _ _) (mul_smul c _ _)).trans (smul_sub c _ _).symm)
      ((congrArg₂ (· - ·) (conj_mul_smul c _ _) (mul_smul c _ _)).trans (smul_sub c _ _).symm))
    (fun _ _ _ ↦ Prod.ext (by simp [mul_add]; abel) (by simp [add_mul]; abel))
    (fun c v w ↦ Prod.ext
      ((congrArg₂ (· - ·) (conj_mul_smul c _ _) (smul_comm _ c _)).trans (smul_sub c _ _).symm)
      ((congrArg₂ (· - ·) (conj_smul_mul c _ _) (smul_comm _ c _)).trans (smul_sub c _ _).symm))

lemma act_apply (v : Vec10 R) (w : Pairs R) : act v w =
    (Octonion.conj (v.2.2 * w.2) - v.1 • w.1, Octonion.conj (w.1 * v.2.2) - v.2.1 • w.2) := rfl

/-- The nine-dimensional subspace of trace zero. -/
def v9 : R × Octonion R →ₗ[R] Vec10 R where
  toFun v := (v.1, -v.1, v.2)
  map_add' _ _ := Prod.ext rfl (Prod.ext (neg_add _ _) rfl)
  map_smul' _ _ := Prod.ext rfl (Prod.ext (mul_neg _ _).symm rfl)

lemma v9_apply (v : R × Octonion R) : v9 v = (v.1, -v.1, v.2) := rfl

lemma act_injective : Function.Injective (act (R := R)) := by
  refine (injective_iff_map_eq_zero _).2 fun v h ↦ ?_
  have h₁ := congrArg Prod.fst (LinearMap.congr_fun h (0, 1))
  have h₂ := congrArg Prod.fst (LinearMap.congr_fun h (1, 0))
  have h₃ := congrArg Prod.snd (LinearMap.congr_fun h (0, 1))
  simp only [act_apply, mul_one, mul_zero, zero_mul, map_zero, smul_zero, sub_zero, zero_sub,
    LinearMap.zero_apply, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h₁ h₂ h₃
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa using congrArg Octonion.a h₂
  · simpa using congrArg Octonion.a h₃
  · simpa using congrArg Octonion.conj h₁

/-- The unit matrix acts as `-1`. -/
lemma act_one (c : R) (w : Pairs R) : act (c, c, 0) w = -(c • w) := by
  rw [act_apply]
  exact Prod.ext (by simp) (by simp)

/-- *The Clifford relation.* -/
lemma act_act_v9 (v : R × Octonion R) (w : Pairs R) :
    act (v9 v) (act (v9 v) w) = (v.1 * v.1 + Octonion.norm v.2) • w := by
  simp only [act_apply, v9_apply]
  refine Prod.ext ?_ ?_ <;> oct_ring

/-- The quadratic equation of a matrix polar to `E`. -/
lemma act_act (v : Vec10 R) (w : Pairs R) : act v (act v w) =
    -((v.1 + v.2.1) • act v w) - (v.1 * v.2.1 - Octonion.norm v.2.2) • w := by
  simp only [act_apply]
  refine Prod.ext ?_ ?_ <;> oct_ring

/-- A vector of trace zero and a matrix polar to `E`. -/
lemma act_anticomm (u : R × Octonion R) (v : Vec10 R) (w : Pairs R) :
    act (v9 u) (act v w) + act v (act (v9 u) w) =
      -((v.1 + v.2.1) • act (v9 u) w) + (u.1 * (v.1 - v.2.1) + normB u.2 v.2.2) • w := by
  have h := act_act (v9 u + v) w
  have e : Octonion.norm (v9 u + v).2.2 =
      Octonion.norm u.2 + Octonion.norm v.2.2 + normB u.2 v.2.2 := norm_add' _ _
  rw [e, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, act_act_v9,
    act_act v] at h
  simp only [v9_apply, Prod.fst_add, Prod.snd_add] at h ⊢
  linear_combination (norm := module) h

/-- The map `u ↦ v u v` for a vector `v`, see `act_U`. -/
def U (v : R × Octonion R) (u : Vec10 R) : Vec10 R :=
  (v.1 * (u.1 - u.2.1) + normB v.2 u.2.2) • v9 v -
    (v.1 * v.1 + Octonion.norm v.2) • (u - (u.1 + u.2.1) • ((1, 1, 0) : Vec10 R))

lemma act_U (v : R × Octonion R) (u : Vec10 R) (w : Pairs R) :
    act (v9 v) (act u (act (v9 v) w)) = act (U v u) w := by
  have h := congrArg (act (v9 v)) (act_anticomm v u w)
  have e : act ((1, 1, 0) : Vec10 R) w = -w := by rw [act_one, one_smul]
  rw [map_add, act_act_v9, map_add, map_neg, map_smul, map_smul, act_act_v9] at h
  rw [U, map_sub, map_smul, map_smul, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, e]
  linear_combination (norm := module) h

/-- The adjoint of a pair. -/
def sq (w : Pairs R) : Vec10 R :=
  (-Octonion.norm w.1, -Octonion.norm w.2, Octonion.conj (w.2 * w.1))

/-- The polarization of the adjoint of a pair. -/
def sq₂ (w w' : Pairs R) : Vec10 R :=
  (-normB w.1 w'.1, -normB w.2 w'.2, Octonion.conj (w.2 * w'.1) + Octonion.conj (w'.2 * w.1))

lemma sq_add (w w' : Pairs R) : sq (w + w') = sq w + sq w' + sq₂ w w' := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [sq, sq₂, Prod.fst_add, norm_add']
    ring
  · simp only [sq, sq₂, Prod.snd_add, Prod.fst_add, norm_add']
    ring
  · simp only [sq, sq₂, Prod.snd_add, Prod.fst_add, add_mul, mul_add, map_add]
    abel

lemma sq_act_fst (v : R × Octonion R) (w : Pairs R) :
    (sq (act (v9 v) w)).1 = (U v (sq w)).1 := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three, vecHead, vecTail, sq, act_apply, v9_apply, U,
    normB, Octonion.norm_def]
  ring

lemma sq_act_snd (v : R × Octonion R) (w : Pairs R) :
    (sq (act (v9 v) w)).2.1 = (U v (sq w)).2.1 := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three, vecHead, vecTail, sq, act_apply, v9_apply, U,
    normB, Octonion.norm_def]
  ring

lemma sq_act_a (v : R × Octonion R) (w : Pairs R) :
    (sq (act (v9 v) w)).2.2.a = (U v (sq w)).2.2.a := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three, vecHead, vecTail, sq, act_apply, v9_apply, U,
    normB, Octonion.norm_def]
  ring

lemma sq_act_b (v : R × Octonion R) (w : Pairs R) :
    (sq (act (v9 v) w)).2.2.b = (U v (sq w)).2.2.b := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three, vecHead, vecTail, sq, act_apply, v9_apply, U,
    normB, Octonion.norm_def]
  ring

lemma sq_act_v0 (v : R × Octonion R) (w : Pairs R) :
    (sq (act (v9 v) w)).2.2.v 0 = (U v (sq w)).2.2.v 0 := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three, vecHead, vecTail, sq, act_apply, v9_apply, U,
    normB, Octonion.norm_def]
  ring

lemma sq_act_v1 (v : R × Octonion R) (w : Pairs R) :
    (sq (act (v9 v) w)).2.2.v 1 = (U v (sq w)).2.2.v 1 := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three, vecHead, vecTail, sq, act_apply, v9_apply, U,
    normB, Octonion.norm_def]
  ring

lemma sq_act_v2 (v : R × Octonion R) (w : Pairs R) :
    (sq (act (v9 v) w)).2.2.v 2 = (U v (sq w)).2.2.v 2 := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three, vecHead, vecTail, sq, act_apply, v9_apply, U,
    normB, Octonion.norm_def]
  ring

lemma sq_act_w0 (v : R × Octonion R) (w : Pairs R) :
    (sq (act (v9 v) w)).2.2.w 0 = (U v (sq w)).2.2.w 0 := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three, vecHead, vecTail, sq, act_apply, v9_apply, U,
    normB, Octonion.norm_def]
  ring

lemma sq_act_w1 (v : R × Octonion R) (w : Pairs R) :
    (sq (act (v9 v) w)).2.2.w 1 = (U v (sq w)).2.2.w 1 := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three, vecHead, vecTail, sq, act_apply, v9_apply, U,
    normB, Octonion.norm_def]
  ring

lemma sq_act_w2 (v : R × Octonion R) (w : Pairs R) :
    (sq (act (v9 v) w)).2.2.w 2 = (U v (sq w)).2.2.w 2 := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three, vecHead, vecTail, sq, act_apply, v9_apply, U,
    normB, Octonion.norm_def]
  ring

/-- *The adjoint of a pair moved by a vector.* -/
lemma sq_act (v : R × Octonion R) (w : Pairs R) : sq (act (v9 v) w) = U v (sq w) := by
  refine Prod.ext (sq_act_fst v w) (Prod.ext (sq_act_snd v w)
    (oct_ext (sq_act_a v w) (sq_act_b v w) (fun j ↦ ?_) fun j ↦ ?_)) <;> fin_cases j
  exacts [sq_act_v0 v w, sq_act_v1 v w, sq_act_v2 v w, sq_act_w0 v w, sq_act_w1 v w, sq_act_w2 v w]

/-- The bilinear form on the pairs. -/
def nB (w w' : Pairs R) : R := normB w.1 w'.1 + normB w.2 w'.2

lemma normB_comm (x y : Octonion R) : normB x y = normB y x := by
  simp only [normB]
  ring

lemma nB_comm (w w' : Pairs R) : nB w w' = nB w' w := by
  rw [nB, nB, normB_comm w.1, normB_comm w.2]

lemma nB_add (x y z : Pairs R) : nB (x + y) z = nB x z + nB y z := by
  simp only [nB, Prod.fst_add, Prod.snd_add, normB_add]
  ring

lemma nB_smul (c : R) (x z : Pairs R) : nB (c • x) z = c * nB x z := by
  simp only [nB, Prod.smul_fst, Prod.smul_snd, normB_smul, mul_add]

/-- The form of the octonions is perfect. -/
lemma normB_ext {x y : Octonion R} (h : ∀ z, normB x z = normB y z) : x = y := by
  refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_
  · simpa [normB] using h ⟨0, 1, 0, 0⟩
  · simpa [normB] using h ⟨1, 0, 0, 0⟩
  · simpa [normB] using h ⟨0, 0, 0, Pi.single j 1⟩
  · simpa [normB] using h ⟨0, 0, Pi.single j 1, 0⟩

lemma normB_zero (x : Octonion R) : normB x 0 = 0 := by simp [normB]

lemma nB_ext {x y : Pairs R} (h : ∀ z, nB x z = nB y z) : x = y := by
  refine Prod.ext (normB_ext fun z ↦ ?_) (normB_ext fun z ↦ ?_)
  · simpa [nB, normB_zero] using h (z, 0)
  · simpa [nB, normB_zero] using h (0, z)

/-- The matrices polar to `E` act by selfadjoint maps. -/
lemma nB_act (v : Vec10 R) (w w' : Pairs R) : nB (act v w) w' = nB w (act v w') := by
  simp only [nB, normB, act_apply]
  simp [crossProduct, dotProduct, Fin.sum_univ_three, vecHead, vecTail]
  ring

/-- The pairing of a matrix polar to `E` with a polarized adjoint. -/
lemma nB_act_sq₂ (v : Vec10 R) (w w' : Pairs R) : nB (act v w) w' =
    v.1 * (sq₂ w w').1 + v.2.1 * (sq₂ w w').2.1 + normB v.2.2 (sq₂ w w').2.2 := by
  simp only [nB, normB, act_apply, sq₂]
  simp [crossProduct, dotProduct, Fin.sum_univ_three, vecHead, vecTail]
  ring

/-- Every linear form on the octonions is given by the bilinear form. -/
lemma exists_normB (l : Octonion R →ₗ[R] R) : ∃ y, ∀ x, l x = normB x y := by
  refine ⟨⟨l ⟨0, 1, 0, 0⟩, l ⟨1, 0, 0, 0⟩, fun i ↦ -l ⟨0, 0, 0, Pi.single i 1⟩,
    fun i ↦ -l ⟨0, 0, Pi.single i 1, 0⟩⟩, fun x ↦ ?_⟩
  have h : x = x.a • ⟨1, 0, 0, 0⟩ + x.b • ⟨0, 1, 0, 0⟩ +
      (x.v 0 • ⟨0, 0, Pi.single 0 1, 0⟩ + x.v 1 • ⟨0, 0, Pi.single 1 1, 0⟩ +
        x.v 2 • ⟨0, 0, Pi.single 2 1, 0⟩) +
      (x.w 0 • ⟨0, 0, 0, Pi.single 0 1⟩ + x.w 1 • ⟨0, 0, 0, Pi.single 1 1⟩ +
        x.w 2 • ⟨0, 0, 0, Pi.single 2 1⟩) := by
    refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> (try fin_cases j) <;> simp
  conv_lhs => rw [h]
  simp only [map_add, map_smul, smul_eq_mul, normB, vec3_dotProduct]
  ring

end AtlasOfSpheres.OP2
