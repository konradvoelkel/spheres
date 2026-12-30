import AtlasOfSpheres.Theory.Motivic.SplitCayleyPlane
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# The complement of `A` in `OP²` is chain connected to the line

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Over every field `K`, every point of `U = OP² ∖ A` is joined to a point of the quadric `Z = Q₈` by
a chain of affine lines `𝔸¹ ⟶ U` (`exists_chain_inZ`). This is the connectedness in section 4 of
`proofs/motivic-op2-cells.md`, which there goes by counting dimensions of cones of lines and takes
`K` infinite and the quadrics isotropic. Here the paths are written down, and `K` is arbitrary.

A *line* is a point of `U` over the polynomial ring `K[X]` (`Step`): it lies in `U` over every
extension of `K`. The charts at `1` and `2` lie in `U` altogether, so in them one only has to move
`(y₁, y₂)` while `N y₁ + N y₂` stays constant. With `w` isotropic and dual to `y₂ ≠ 0`, the path
`((1 - s) y₁, y₂ + (1 - (1 - s)²) N y₁ • w)` does that and ends at `y₁ = 0`, which is in `Z`. What
is left of `U` is `d 1 = d 2 = 0`, where `d 0 = 1`, `N y₁ = N y₂ = 0` and `(y₁, y₂) ∉ L`; there a
straight line in the cone, with the `b` and `w` entries of `y` fixed, reaches `N y₁ ≠ 0`.

## Generality

Every field, finite fields and characteristic `2` included.

## References

None was read for this file.
-/

universe u

namespace AtlasOfSpheres.OP2

open TauCeti Polynomial Matrix

variable {K : Type*} [Field K]

/-- A line in `U` over `K` from `x` to `y`: a point of `U` over `K[X]` with these values at `0`
and `1`. -/
def Step (x y : AlbertAlgebra K) : Prop :=
  ∃ γ : AlbertAlgebra K[X], IsRankOne γ ∧ InU γ ∧ map (evalRingHom 0) γ = x ∧
    map (evalRingHom 1) γ = y

/-- Joined by a chain of lines in `U`. -/
abbrev Chain (x y : AlbertAlgebra K) : Prop := Relation.ReflTransGen Step x y

/-! ### Octonions over a polynomial ring -/

/-- The constant octonion over `K[X]`. -/
noncomputable def cst (x : Octonion K) : Octonion K[X] := Octonion.map (C : K →+* K[X]) x

lemma eval_cst (s : K) (x : Octonion K) : Octonion.map (evalRingHom s) (cst x) = x := by
  refine Octonion.ext ?_ ?_ (funext fun i => ?_) (funext fun i => ?_) <;> simp [cst]

lemma norm_cst (x : Octonion K) : Octonion.norm (cst x) = C (Octonion.norm x) := norm_map _ _

lemma map_chart {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (y₁ y₂ : Octonion S)
    (t : S) : map f (chart y₁ y₂ t) = chart (Octonion.map f y₁) (Octonion.map f y₂) (f t) := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i
  · rfl
  · change f (t * Octonion.norm y₂) = f t * Octonion.norm (Octonion.map f y₂)
    rw [map_mul, norm_map]
  · change f (t * Octonion.norm y₁) = f t * Octonion.norm (Octonion.map f y₁)
    rw [map_mul, norm_map]
  · change Octonion.map f (t • Octonion.conj (y₁ * y₂))
      = f t • Octonion.conj (Octonion.map f y₁ * Octonion.map f y₂)
    rw [Octonion.map_smul, ← conj_map, map_mul]
  · exact Octonion.map_smul f _ _
  · exact Octonion.map_smul f _ _

/-! ### Paths on the level sets `N y₁ + N y₂ = r` -/

/-- A polynomial path of pairs of octonions along which `N y₁ + N y₂` is constant. -/
def Level (p q : Octonion K × Octonion K) : Prop :=
  ∃ Y₁ Y₂ : Octonion K[X],
    Octonion.norm Y₁ + Octonion.norm Y₂ = C (Octonion.norm p.1 + Octonion.norm p.2) ∧
    (Octonion.map (evalRingHom (0 : K)) Y₁, Octonion.map (evalRingHom (0 : K)) Y₂) = p ∧
    (Octonion.map (evalRingHom (1 : K)) Y₁, Octonion.map (evalRingHom (1 : K)) Y₂) = q

lemma Level.norm_add {p q : Octonion K × Octonion K} (h : Level p q) :
    Octonion.norm q.1 + Octonion.norm q.2 = Octonion.norm p.1 + Octonion.norm p.2 := by
  obtain ⟨Y₁, Y₂, hn, -, h1⟩ := h
  have := congrArg (evalRingHom (1 : K)) hn
  rw [map_add, ← norm_map, ← norm_map] at this
  simpa only [← h1, coe_evalRingHom, eval_C] using this

lemma Level.swap {p q : Octonion K × Octonion K} (h : Level p q) :
    Level p.swap q.swap := by
  obtain ⟨Y₁, Y₂, hn, h0, h1⟩ := h
  refine ⟨Y₂, Y₁, ?_, by rw [← h0]; rfl, by rw [← h1]; rfl⟩
  rw [add_comm, hn, Prod.fst_swap, Prod.snd_swap, add_comm]

/-- The isotropic octonion with `a = 1`. -/
def eA : Octonion K := ⟨1, 0, 0, 0⟩

lemma norm_eA : Octonion.norm (eA : Octonion K) = 0 := by simp [eA, Octonion.norm_def]

lemma eA_ne_zero : (eA : Octonion K) ≠ 0 := fun h ↦ one_ne_zero (congrArg Octonion.a h)

/-- A nonzero octonion has a *dual* octonion `w`: isotropic, with `N (v + c w) = N v + c`. -/
lemma exists_dual {v : Octonion K} (hv : v ≠ 0) :
    ∃ w : Octonion K, ∀ c : K[X], Octonion.norm (cst v + c • cst w) = C (Octonion.norm v) + c := by
  have key (w : Octonion K) (hw : Octonion.norm w = 0)
      (hp : v.a * w.b + w.a * v.b - v.v ⬝ᵥ w.w - w.v ⬝ᵥ v.w = 1) :
      ∀ c : K[X], Octonion.norm (cst v + c • cst w) = C (Octonion.norm v) + c := by
    intro c
    have e1 := congrArg (C : K → K[X]) hp
    have e2 := congrArg (C : K → K[X]) hw
    simp only [Octonion.norm_def, dotProduct, Fin.sum_univ_three, map_sub, map_add, map_mul,
      map_one, map_zero] at e1 e2 ⊢
    simp only [cst, Octonion.add_a, Octonion.add_b, Octonion.add_v, Octonion.add_w,
      Octonion.smul_a, Octonion.smul_b, Octonion.smul_v, Octonion.smul_w, Octonion.map_a,
      Octonion.map_b, Octonion.map_v, Octonion.map_w, Pi.add_apply, Pi.smul_apply,
      Function.comp_apply, smul_eq_mul]
    linear_combination c * e1 + c ^ 2 * e2
  by_cases hb : v.b = 0
  swap
  · refine ⟨⟨v.b⁻¹, 0, 0, 0⟩, key _ (by simp [Octonion.norm_def]) ?_⟩
    simp [dotProduct, hb]
  by_cases ha : v.a = 0
  swap
  · refine ⟨⟨0, v.a⁻¹, 0, 0⟩, key _ (by simp [Octonion.norm_def]) ?_⟩
    simp [dotProduct, ha]
  by_cases hw : ∃ i, v.w i ≠ 0
  · obtain ⟨i, hi⟩ := hw
    refine ⟨⟨0, 0, Pi.single i (-(v.w i)⁻¹), 0⟩, key _ (by simp [Octonion.norm_def]) ?_⟩
    simp [ha, hb, single_dotProduct, hi]
  push Not at hw
  have hw' : v.w = 0 := funext hw
  obtain ⟨i, hi⟩ : ∃ i, v.v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (Octonion.ext ha hb (funext h) hw')
  refine ⟨⟨0, 0, 0, Pi.single i (-(v.v i)⁻¹)⟩, key _ (by simp [Octonion.norm_def]) ?_⟩
  simp [ha, hb, hw', dotProduct_single, hi]

/-- From `y₂ ≠ 0` one path ends at `y₁ = 0`. -/
lemma level_kill_of_ne (y₁ y₂ : Octonion K) (h : y₂ ≠ 0) :
    ∃ v, Level (y₁, y₂) (0, v) := by
  obtain ⟨w, hw⟩ := exists_dual h
  set N := Octonion.norm y₁ with hN
  set c : K[X] := (1 - (1 - X) ^ 2) * C N with hc
  refine ⟨y₂ + N • w, (1 - X : K[X]) • cst y₁, cst y₂ + c • cst w, ?_, ?_, ?_⟩
  · change Octonion.norm ((1 - X : K[X]) • cst y₁) + _ = C (N + Octonion.norm y₂)
    rw [Octonion.norm_smul, hw, norm_cst, ← hN, map_add, hc]
    ring
  · refine Prod.ext ?_ ?_
    · change Octonion.map (evalRingHom (0 : K)) ((1 - X : K[X]) • cst y₁) = y₁
      rw [Octonion.map_smul, eval_cst]
      simp
    · change Octonion.map (evalRingHom (0 : K)) (cst y₂ + c • cst w) = y₂
      rw [map_add, Octonion.map_smul, eval_cst, eval_cst]
      simp [hc]
  · refine Prod.ext ?_ ?_
    · change Octonion.map (evalRingHom (1 : K)) ((1 - X : K[X]) • cst y₁) = 0
      rw [Octonion.map_smul]
      simp
    · change Octonion.map (evalRingHom (1 : K)) (cst y₂ + c • cst w) = y₂ + N • w
      rw [map_add, Octonion.map_smul, eval_cst, eval_cst]
      simp [hc]

/-- The straight path `y₂ = s e`, for `y₂ = 0` to start with. -/
lemma level_leave_zero (y₁ : Octonion K) : Level (y₁, 0) (y₁, eA) := by
  refine ⟨cst y₁, (X : K[X]) • cst eA, ?_, ?_, ?_⟩
  · change _ = C (Octonion.norm y₁ + Octonion.norm (0 : Octonion K))
    rw [Octonion.norm_smul, norm_cst, norm_cst, norm_eA, Octonion.norm_zero, C_0, mul_zero]
    simp
  · refine Prod.ext (eval_cst _ _) ?_
    change Octonion.map (evalRingHom (0 : K)) ((X : K[X]) • cst eA) = 0
    rw [Octonion.map_smul]
    simp
  · refine Prod.ext (eval_cst _ _) ?_
    change Octonion.map (evalRingHom (1 : K)) ((X : K[X]) • cst eA) = eA
    rw [Octonion.map_smul, eval_cst]
    simp

/-- Every pair is joined in its level set to one with `y₁ = 0`, by one or two paths. -/
lemma level_kill_first (p : Octonion K × Octonion K) :
    ∃ v, Relation.ReflTransGen Level p (0, v) := by
  obtain ⟨y₁, y₂⟩ := p
  rcases eq_or_ne y₂ 0 with rfl | h
  · obtain ⟨v, hv⟩ := level_kill_of_ne y₁ eA eA_ne_zero
    exact ⟨v, .head (level_leave_zero y₁) (.single hv)⟩
  · obtain ⟨v, hv⟩ := level_kill_of_ne y₁ y₂ h
    exact ⟨v, .single hv⟩

/-- Every pair is joined in its level set to one with `y₂ = 0`. -/
lemma level_kill_second (p : Octonion K × Octonion K) :
    ∃ u, Relation.ReflTransGen Level p (u, 0) := by
  obtain ⟨v, h⟩ := level_kill_first p.swap
  refine ⟨v, ?_⟩
  exact h.lift Prod.swap (fun _ _ ↦ Level.swap)

/-! ### The charts at `1` and `2` -/

/-- A path in a level set is a chain in the charts at `1` and `2`, which lie in `U`. -/
lemma chain_of_level {p q : Octonion K × Octonion K} (h : Relation.ReflTransGen Level p q)
    (t : K) (ht : t * (1 + Octonion.norm p.1 + Octonion.norm p.2) = 1)
    (f : ∀ (S : Type _) [CommRing S], AlbertAlgebra S → AlbertAlgebra S)
    (hf : ∀ (S : Type _) [CommRing S] (A : AlbertAlgebra S), IsRankOne A → IsRankOne (f S A))
    (hu : ∀ (S : Type _) [CommRing S] (y₁ y₂ : Octonion S) (s : S), IsUnit s →
      IsRankOne (f S (chart y₁ y₂ s)) → InU (f S (chart y₁ y₂ s)))
    (hm : ∀ (S T : Type _) [CommRing S] [CommRing T] (g : S →+* T) (A : AlbertAlgebra S),
      map g (f S A) = f T (map g A)) :
    Chain (f K (chart p.1 p.2 t)) (f K (chart q.1 q.2 t)) ∧
      t * (1 + Octonion.norm q.1 + Octonion.norm q.2) = 1 := by
  induction h with
  | refl => exact ⟨.refl, ht⟩
  | @tail b c _ hs ih =>
    obtain ⟨hc, htq⟩ := ih
    have hn := hs.norm_add
    obtain ⟨Y₁, Y₂, hY, h0, h1⟩ := hs
    have htr : t * (1 + Octonion.norm c.1 + Octonion.norm c.2) = 1 := by
      rw [add_assoc, hn, ← add_assoc]; exact htq
    refine ⟨hc.tail ⟨f K[X] (chart Y₁ Y₂ (C t)), ?_, ?_, ?_, ?_⟩, htr⟩
    · refine hf _ _ (isRankOne_chart ?_)
      have := congrArg (C : K → K[X]) htq
      rw [add_assoc] at this ⊢
      rw [hY]
      simpa only [map_mul, map_add, map_one] using this
    · have hunit : IsUnit (C t : K[X]) := isUnit_C.2 (IsUnit.of_mul_eq_one _ ht)
      refine hu _ _ _ _ hunit (hf _ _ (isRankOne_chart ?_))
      have := congrArg (C : K → K[X]) htq
      rw [add_assoc] at this ⊢
      rw [hY]
      simpa only [map_mul, map_add, map_one] using this
    · rw [hm, map_chart]
      have e1 := congrArg Prod.fst h0
      have e2 := congrArg Prod.snd h0
      dsimp only at e1 e2
      rw [e1, e2]
      simp
    · rw [hm, map_chart]
      have e1 := congrArg Prod.fst h1
      have e2 := congrArg Prod.snd h1
      dsimp only at e1 e2
      rw [e1, e2]
      simp

/-- A point with `d 1 ≠ 0` is joined to `Z`. -/
lemma exists_chain_of_diag1 {x : AlbertAlgebra K} (h : IsRankOne x) (hx : x.diag 1 ≠ 0) :
    ∃ z, InZ z ∧ Chain x z := by
  have h' : IsRankOne (rot (rot x)) := h.rot.rot
  have hd : (rot (rot x)).diag 0 = x.diag 1 := rfl
  obtain ⟨e, ht⟩ := chart_surj h' (x.diag 1)⁻¹ (by rw [hd, inv_mul_cancel₀ hx])
  set t := (rot (rot x)).diag 0
  set p : Octonion K × Octonion K := ((x.diag 1)⁻¹ • (rot (rot x)).offDiag 1,
    (x.diag 1)⁻¹ • (rot (rot x)).offDiag 2)
  obtain ⟨v, hv⟩ := level_kill_first p
  have key := chain_of_level hv t ht (fun S _ A ↦ rot A) (fun S _ A hA ↦ hA.rot)
    (fun S _ y₁ y₂ s hs hr ↦ inU_of_isUnit hr (.inl (by exact hs)))
    (fun S T _ _ g A ↦ map_rot g A)
  have hx' : rot (chart p.1 p.2 t) = x := by
    rw [← e, rot_rot_rot]
  rw [hx'] at key
  refine ⟨_, ?_, key.1⟩
  refine ⟨(isRankOne_chart key.2).rot, ?_, ?_, ?_⟩
  · change t * Octonion.norm (0 : Octonion K) = 0
    simp
  · change t • Octonion.conj ((0 : Octonion K) * v) = 0
    simp
  · change t • (0 : Octonion K) = 0
    simp

/-- A point with `d 2 ≠ 0` is joined to `Z`. -/
lemma exists_chain_of_diag2 {x : AlbertAlgebra K} (h : IsRankOne x) (hx : x.diag 2 ≠ 0) :
    ∃ z, InZ z ∧ Chain x z := by
  have h' : IsRankOne (rot x) := h.rot
  have hd : (rot x).diag 0 = x.diag 2 := rfl
  obtain ⟨e, ht⟩ := chart_surj h' (x.diag 2)⁻¹ (by rw [hd, inv_mul_cancel₀ hx])
  set t := (rot x).diag 0
  set p : Octonion K × Octonion K := ((x.diag 2)⁻¹ • (rot x).offDiag 1,
    (x.diag 2)⁻¹ • (rot x).offDiag 2)
  obtain ⟨u, hu⟩ := level_kill_second p
  have key := chain_of_level hu t ht (fun S _ A ↦ rot (rot A)) (fun S _ A hA ↦ hA.rot.rot)
    (fun S _ y₁ y₂ s hs hr ↦ inU_of_isUnit hr (.inr (by exact hs)))
    (fun S T _ _ g A ↦ by rw [map_rot, map_rot])
  have hx' : rot (rot (chart p.1 p.2 t)) = x := by
    rw [← e, rot_rot_rot]
  rw [hx'] at key
  refine ⟨_, ?_, key.1⟩
  refine ⟨(isRankOne_chart key.2).rot.rot, ?_, ?_, ?_⟩
  · change t * Octonion.norm (0 : Octonion K) = 0
    simp
  · change t • (0 : Octonion K) = 0
    simp
  · change t • Octonion.conj (u * (0 : Octonion K)) = 0
    simp

/-! ### The points with `d 1 = d 2 = 0` -/

/-- A straight line of the chart at `0` on the cone `N y₁ + N y₂ = 0` whose `b` or `w` entries do
not move: it lies in `U`. -/
lemma step_cone (y₁ y₂ e f : Octonion K)
    (hn : ∀ s : K[X], Octonion.norm (cst y₁ + s • cst e) + Octonion.norm (cst y₂ + s • cst f) = 0)
    (hU : ∀ γ : AlbertAlgebra K[X], γ = chart (cst y₁ + (X : K[X]) • cst e)
      (cst y₂ + (X : K[X]) • cst f) 1 → InU γ) :
    Step (chart y₁ y₂ 1) (chart (y₁ + e) (y₂ + f) 1) := by
  refine ⟨_, isRankOne_chart ?_, hU _ rfl, ?_, ?_⟩
  · rw [one_mul, add_assoc, hn, add_zero]
  · rw [map_chart, map_add, map_add, Octonion.map_smul, Octonion.map_smul]
    simp only [eval_cst, coe_evalRingHom, eval_X, zero_smul, add_zero, eval_one]
  · rw [map_chart, map_add, map_add, Octonion.map_smul, Octonion.map_smul]
    simp only [eval_cst, coe_evalRingHom, eval_X, one_smul, eval_one]

/-- A point of the chart at `0` with `t = 1` is in `U` if `b` or `w i` of `y₁` or `y₂` is a
nonzero constant. -/
lemma inU_chart_of_isUnit {S : Type*} [CommRing S] {y₁ y₂ : Octonion S}
    (h : (IsUnit y₁.b ∨ ∃ i, IsUnit (y₁.w i)) ∨ IsUnit y₂.b ∨ ∃ i, IsUnit (y₂.w i)) :
    InU (chart y₁ y₂ 1) := by
  have mem (a : S) (ha : a ∈ aGenerators (chart y₁ y₂ 1)) (hu : IsUnit a) :
      InU (chart y₁ y₂ 1) :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ha) hu
  have e1 : (chart y₁ y₂ 1).offDiag 1 = y₁ := by rw [chart_off1, one_smul]
  have e2 : (chart y₁ y₂ 1).offDiag 2 = y₂ := by rw [chart_off2, one_smul]
  rcases h with (h | ⟨i, h⟩) | h | ⟨i, h⟩
  · exact mem _ (by simp [aGenerators, e1]) h
  · exact mem (y₁.w i) (by fin_cases i <;> simp [aGenerators, e1]) h
  · exact mem _ (by simp [aGenerators, e2]) h
  · exact mem (y₂.w i) (by fin_cases i <;> simp [aGenerators, e2]) h

/-- An octonion outside `L`, in coordinates. -/
def OutL (y : Octonion K) : Prop := y.b ≠ 0 ∨ ∃ i, y.w i ≠ 0

lemma isUnit_of_outL {y e : Octonion K} (hy : OutL y) (hb : e.b = 0) (hw : e.w = 0)
    (s : K[X]) : IsUnit (cst y + s • cst e).b ∨ ∃ i, IsUnit ((cst y + s • cst e).w i) := by
  rcases hy with h | ⟨i, h⟩
  · left
    have : (cst y + s • cst e).b = C y.b := by simp [cst, hb]
    rw [this]; exact isUnit_C.2 h.isUnit
  · refine .inr ⟨i, ?_⟩
    have : (cst y + s • cst e).w i = C (y.w i) := by simp [cst, hw]
    rw [this]; exact isUnit_C.2 h.isUnit

/-- A vector of `L` whose polar product with `y ∉ L` is not zero. -/
lemma exists_polar {y : Octonion K} (h : OutL y) :
    ∃ e : Octonion K, e.b = 0 ∧ e.w = 0 ∧
      ∃ p : K, p ≠ 0 ∧ ∀ c : K[X], Octonion.norm (cst y + c • cst e) = C (Octonion.norm y) + c * C p := by
  have key (e : Octonion K) (hb : e.b = 0) (hw : e.w = 0) (p : K)
      (hp : e.a * y.b - e.v ⬝ᵥ y.w = p) (c : K[X]) :
      Octonion.norm (cst y + c • cst e) = C (Octonion.norm y) + c * C p := by
    have e1 := congrArg (C : K → K[X]) hp
    simp only [Octonion.norm_def, dotProduct, Fin.sum_univ_three, map_sub, map_add,
      map_mul] at e1 ⊢
    simp only [cst, hb, hw, Octonion.add_a, Octonion.add_b, Octonion.add_v, Octonion.add_w,
      Octonion.smul_a, Octonion.smul_b, Octonion.smul_v, Octonion.smul_w, Octonion.map_a,
      Octonion.map_b, Octonion.map_v, Octonion.map_w, Pi.add_apply, Pi.smul_apply,
      Function.comp_apply, smul_eq_mul, Pi.zero_apply, map_zero, mul_zero, add_zero]
    linear_combination c * e1
  rcases h with h | ⟨i, h⟩
  · refine ⟨eA, rfl, rfl, y.b, h, key _ rfl rfl _ ?_⟩
    simp [eA]
  · refine ⟨⟨0, 0, Pi.single i 1, 0⟩, rfl, rfl, -(y.w i), neg_ne_zero.2 h, key _ rfl rfl _ ?_⟩
    simp [single_dotProduct]

/-- A nonzero isotropic vector outside `L` orthogonal to `v ∈ L`. -/
lemma exists_orthogonal_outL {v : Octonion K} (hb : v.b = 0) (hw : v.w = 0) :
    ∃ g : Octonion K, OutL g ∧ ∀ c : K[X], Octonion.norm (cst v + c • cst g) = 0 := by
  have key (g : Octonion K) (hg : g.a = 0 ∧ g.v = 0) (hp : v.a * g.b - v.v ⬝ᵥ g.w = 0)
      (c : K[X]) : Octonion.norm (cst v + c • cst g) = 0 := by
    have e1 := congrArg (C : K → K[X]) hp
    simp only [dotProduct, Fin.sum_univ_three, map_sub, map_add, map_mul, map_zero] at e1
    simp only [Octonion.norm_def, dotProduct, Fin.sum_univ_three, cst, hb, hw, hg.1, hg.2,
      Octonion.add_a, Octonion.add_b, Octonion.add_v, Octonion.add_w, Octonion.smul_a,
      Octonion.smul_b, Octonion.smul_v, Octonion.smul_w, Octonion.map_a, Octonion.map_b,
      Octonion.map_v, Octonion.map_w, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
      smul_eq_mul, Pi.zero_apply, map_zero, mul_zero, add_zero, zero_add]
    linear_combination c * e1
  by_cases h : v.a = 0 ∧ v.v 0 = 0
  · refine ⟨⟨0, 1, 0, 0⟩, .inl one_ne_zero, key _ ⟨rfl, rfl⟩ ?_⟩
    simp [h.1]
  · refine ⟨⟨0, v.v 0, 0, Pi.single 0 v.a⟩, ?_, key _ ⟨rfl, rfl⟩ ?_⟩
    · rcases not_and_or.1 h with h | h
      · exact .inr ⟨0, by simpa using h⟩
      · exact .inl h
    · simp [dotProduct_single, mul_comm]

/-- From a point with `N y₁ = N y₂ = 0` and both `y₁, y₂ ∉ L` one line reaches `N y₁ ≠ 0`. -/
lemma exists_step_of_outL_outL {y₁ y₂ : Octonion K} (n₁ : Octonion.norm y₁ = 0)
    (n₂ : Octonion.norm y₂ = 0) (h₁ : OutL y₁) (h₂ : OutL y₂) :
    ∃ z, Step (chart y₁ y₂ 1) z ∧ IsRankOne z ∧ z.diag 2 ≠ 0 := by
  obtain ⟨e, eb, ew, p, hp, ne⟩ := exists_polar h₁
  obtain ⟨f, fb, fw, q, hq, nf⟩ := exists_polar h₂
  have hn (s : K[X]) : Octonion.norm (cst y₁ + s • cst (q • e)) +
      Octonion.norm (cst y₂ + s • cst ((-p) • f)) = 0 := by
    have a (k : K) (x : Octonion K) : s • cst (k • x) = (s * C k) • cst x := by
      rw [cst, Octonion.map_smul, smul_smul]; rfl
    rw [a, a, ne, nf, n₁, n₂, map_neg, C_0]
    ring
  have hstep := step_cone y₁ y₂ (q • e) ((-p) • f) hn fun γ hγ ↦ by
    subst hγ
    exact inU_chart_of_isUnit (.inl (isUnit_of_outL h₁ (by simp [eb]) (by simp [ew]) _))
  refine ⟨_, hstep, isRankOne_chart ?_, ?_⟩
  all_goals
    have h1 : Octonion.norm (y₁ + q • e) = q * p := by
      have := congrArg (evalRingHom (1 : K)) (ne (C q))
      rw [← norm_map, map_add, Octonion.map_smul] at this
      simpa only [eval_cst, coe_evalRingHom, eval_add, eval_mul, eval_C, n₁, zero_add] using this
  · have h2 : Octonion.norm (y₂ + (-p) • f) = -(p * q) := by
      have := congrArg (evalRingHom (1 : K)) (nf (C (-p)))
      rw [← norm_map, map_add, Octonion.map_smul] at this
      simpa only [eval_cst, coe_evalRingHom, eval_add, eval_mul, eval_C, n₂, zero_add,
        neg_mul] using this
    rw [one_mul, h1, h2]
    ring
  · rw [chart_diag2, one_mul, h1]
    exact mul_ne_zero hq hp

/-- A point of `U` with `d 1 = d 2 = 0` is joined to a point with `d 2 ≠ 0`. -/
lemma exists_chain_diag2_ne {x : AlbertAlgebra K} (h : IsRankOne x) (hU : InU x)
    (h1 : x.diag 1 = 0) (h2 : x.diag 2 = 0) : ∃ z, Chain x z ∧ IsRankOne z ∧ z.diag 2 ≠ 0 := by
  have h0 : x.diag 0 = 1 := by
    have := h.trace
    rwa [h1, h2, add_zero, add_zero] at this
  obtain ⟨e, -⟩ := chart_surj h 1 (by rw [h0, one_mul])
  simp only [one_smul, h0] at e
  set y₁ := x.offDiag 1
  set y₂ := x.offDiag 2
  have n₁ : Octonion.norm y₁ = 0 := by
    have := h.diag 1
    change x.diag 2 * x.diag 0 = _ at this
    rw [h2, zero_mul] at this
    exact this.symm
  have n₂ : Octonion.norm y₂ = 0 := by
    have := h.diag 2
    change x.diag 0 * x.diag 1 = _ at this
    rw [h1, mul_zero] at this
    exact this.symm
  have out : OutL y₁ ∨ OutL y₂ := by
    by_contra hc
    simp only [OutL, not_or, not_exists, not_not] at hc
    have : Ideal.span (aGenerators x) = ⊥ := by
      rw [Ideal.span_eq_bot]
      rintro a ha
      simp only [aGenerators, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [h0, sub_self]
      exacts [hc.1.1, hc.1.2 0, hc.1.2 1, hc.1.2 2, hc.2.1, hc.2.2 0, hc.2.2 1, hc.2.2 2]
    rw [InU, this] at hU
    exact bot_ne_top hU
  rw [e]
  by_cases o₁ : OutL y₁
  · by_cases o₂ : OutL y₂
    · obtain ⟨z, s, r, d⟩ := exists_step_of_outL_outL n₁ n₂ o₁ o₂
      exact ⟨z, .single s, r, d⟩
    · simp only [OutL, not_or, not_exists, not_not] at o₂
      obtain ⟨g, og, ng⟩ := exists_orthogonal_outL o₂.1 (funext o₂.2)
      have hn (s : K[X]) : Octonion.norm (cst y₁ + s • cst 0) +
          Octonion.norm (cst y₂ + s • cst g) = 0 := by
        have : cst (0 : Octonion K) = 0 := map_zero _
        rw [this, smul_zero, add_zero, norm_cst, n₁, C_0, zero_add, ng]
      have s1 := step_cone y₁ y₂ 0 g hn fun γ hγ ↦ by
        subst hγ
        refine inU_chart_of_isUnit (.inl (isUnit_of_outL o₁ ?_ ?_ _)) <;> simp
      rw [add_zero] at s1
      have n₂' : Octonion.norm (y₂ + g) = 0 := by
        have := congrArg (evalRingHom (1 : K)) (ng 1)
        rw [← norm_map, map_add, one_smul, eval_cst, eval_cst] at this
        simpa using this
      have o₂' : OutL (y₂ + g) := by
        rcases og with hg | ⟨i, hg⟩
        · exact .inl (by simpa [o₂.1] using hg)
        · exact .inr ⟨i, by simpa [o₂.2 i] using hg⟩
      obtain ⟨z, s, r, d⟩ := exists_step_of_outL_outL n₁ n₂' o₁ o₂'
      exact ⟨z, .head s1 (.single s), r, d⟩
  · have o₂ : OutL y₂ := out.resolve_left o₁
    simp only [OutL, not_or, not_exists, not_not] at o₁
    obtain ⟨g, og, ng⟩ := exists_orthogonal_outL o₁.1 (funext o₁.2)
    have hn (s : K[X]) : Octonion.norm (cst y₁ + s • cst g) +
        Octonion.norm (cst y₂ + s • cst 0) = 0 := by
      have : cst (0 : Octonion K) = 0 := map_zero _
      rw [this, smul_zero, add_zero, norm_cst, n₂, C_0, add_zero, ng]
    have s1 := step_cone y₁ y₂ g 0 hn fun γ hγ ↦ by
      subst hγ
      refine inU_chart_of_isUnit (.inr (isUnit_of_outL o₂ ?_ ?_ _)) <;> simp
    rw [add_zero] at s1
    have n₁' : Octonion.norm (y₁ + g) = 0 := by
      have := congrArg (evalRingHom (1 : K)) (ng 1)
      rw [← norm_map, map_add, one_smul, eval_cst, eval_cst] at this
      simpa using this
    have o₁' : OutL (y₁ + g) := by
      rcases og with hg | ⟨i, hg⟩
      · exact .inl (by simpa [o₁.1] using hg)
      · exact .inr ⟨i, by simpa [o₁.2 i] using hg⟩
    obtain ⟨z, s, r, d⟩ := exists_step_of_outL_outL n₁' n₂ o₁' o₂
    exact ⟨z, .head s1 (.single s), r, d⟩

/-- *`U` is chain connected to the line*: over every field every point of `U = OP² ∖ A` is joined
to a point of `Z` by a chain of affine lines in `U`. -/
theorem exists_chain_inZ {x : AlbertAlgebra K} (h : IsRankOne x) (hU : InU x) :
    ∃ z, InZ z ∧ Chain x z := by
  by_cases h1 : x.diag 1 = 0
  swap
  · exact exists_chain_of_diag1 h h1
  by_cases h2 : x.diag 2 = 0
  swap
  · exact exists_chain_of_diag2 h h2
  obtain ⟨y, c, r, d⟩ := exists_chain_diag2_ne h hU h1 h2
  obtain ⟨z, hz, c'⟩ := exists_chain_of_diag2 r d
  exact ⟨z, hz, c.trans c'⟩

end AtlasOfSpheres.OP2
