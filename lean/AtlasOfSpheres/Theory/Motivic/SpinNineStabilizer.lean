import AtlasOfSpheres.Theory.Motivic.OctonionicPlaneQuotient
import AtlasOfSpheres.Theory.Motivic.SpinNineGenerate

/-!
# The stabilizer of a point of the octonionic plane, acting on pairs of octonions

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.
## Main definitions and results

* `vecGroup R`: the linear automorphisms `ψ` of the pairs of octonions over `R` that are isometries
  of the bilinear form and that normalize the nine-dimensional space of vectors `v9`, acting by
  `act`.
* `resE`: the stabilizer `stabE R` of the base point `diag (0, 1, 0)` maps to `vecGroup R`, by its
  action on the two octonion entries that are not polar to the point; the map is injective
  (`resE_injective`).

`SpinNineExtend.lean` proves that it is bijective, and `SpinNineClifford.lean` identifies
`vecGroup R` with the spin group.

## Generality

Every commutative ring, `2` invertible or not.

## References

None was read for this file.
-/

universe u

namespace AtlasOfSpheres.OP2

open TauCeti Matrix

variable {R : Type*} [CommRing R]

/-! ## The parts of an element of the Albert algebra -/

/-- The element with entry `t` at the point, part `v` polar to it and pair `w`. -/
def join (t : R) (v : Vec10 R) (w : Pairs R) : AlbertAlgebra R :=
  ⟨![v.1, t, v.2.1], ![w.1, v.2.2, w.2]⟩

/-- The part polar to the point. -/
def partV (A : AlbertAlgebra R) : Vec10 R := (A.diag 0, A.diag 2, A.offDiag 1)

/-- The pair. -/
def partW (A : AlbertAlgebra R) : Pairs R := (A.offDiag 0, A.offDiag 2)

omit [CommRing R] in
lemma join_parts (A : AlbertAlgebra R) : join (A.diag 1) (partV A) (partW A) = A := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;> rfl

lemma join_add (t t' : R) (v v' : Vec10 R) (w w' : Pairs R) :
    join t v w + join t' v' w' = join (t + t') (v + v') (w + w') := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;> rfl

lemma join_smul (c t : R) (v : Vec10 R) (w : Pairs R) :
    c • join t v w = join (c * t) (c • v) (c • w) := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;> rfl

lemma join_sub (t t' : R) (v v' : Vec10 R) (w w' : Pairs R) :
    join t v w - join t' v' w' = join (t - t') (v - v') (w - w') := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;> rfl

omit [CommRing R] in
lemma join_eq {t t' : R} {v v' : Vec10 R} {w w' : Pairs R} (h : join t v w = join t' v' w') :
    t = t' ∧ v = v' ∧ w = w' :=
  ⟨congrFun (congrArg AlbertAlgebra.diag h) 1, congrArg partV h, congrArg partW h⟩

lemma pointE_eq : pointE R = join 1 0 0 := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;> rfl

lemma one_eq : (1 : AlbertAlgebra R) = join 1 (1, 1, 0) 0 := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;> rfl

/-- The trace of a matrix polar to the point. -/
def trV (v : Vec10 R) : R := v.1 + v.2.1

/-- The determinant of a matrix polar to the point. -/
def detV (v : Vec10 R) : R := v.1 * v.2.1 - Octonion.norm v.2.2

/-- The adjoint of a matrix polar to the point. -/
def adjV (v : Vec10 R) : Vec10 R := (v.2.1, v.1, -v.2.2)

lemma adjV_eq (v : Vec10 R) : adjV v = trV v • ((1, 1, 0) : Vec10 R) - v := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change v.2.1 = (v.1 + v.2.1) * 1 - v.1
    ring
  · change v.1 = (v.1 + v.2.1) * 1 - v.2.1
    ring
  · change -v.2.2 = (v.1 + v.2.1) • 0 - v.2.2
    rw [smul_zero, zero_sub]

lemma adjV_adjV (v : Vec10 R) : adjV (adjV v) = v := Prod.ext rfl (Prod.ext rfl (neg_neg _))

lemma diagSum_join (t : R) (v : Vec10 R) (w : Pairs R) :
    diagSum (join t v w) = trV v + t := by
  change v.1 + t + v.2.1 = v.1 + v.2.1 + t
  ring

/-- *The adjoint of the Albert algebra in parts.* -/
lemma sharp_join (t : R) (v : Vec10 R) (w : Pairs R) :
    sharp (join t v w) = join (detV v) (t • adjV v + sq w) (act v w) := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i
  · exact sub_eq_add_neg _ _
  · exact congrArg (· - Octonion.norm v.2.2) (mul_comm v.2.1 v.1)
  · change v.1 * t - Octonion.norm w.2 = t * v.1 + -Octonion.norm w.2
    rw [mul_comm, sub_eq_add_neg]
  · rfl
  · change Octonion.conj (w.2 * w.1) - t • v.2.2 = t • -v.2.2 + Octonion.conj (w.2 * w.1)
    rw [smul_neg]
    abel
  · rfl

lemma detV_add (v v' : Vec10 R) : detV (v + v') = detV v + detV v' +
    (v.1 * v'.2.1 + v.2.1 * v'.1 - normB v.2.2 v'.2.2) := by
  simp only [detV, Prod.fst_add, Prod.snd_add, norm_add']
  ring

lemma adjV_add (v v' : Vec10 R) : adjV (v + v') = adjV v + adjV v' :=
  Prod.ext rfl (Prod.ext rfl (neg_add _ _))

lemma cross_join (t t' : R) (v v' : Vec10 R) (w w' : Pairs R) :
    cross (join t v w) (join t' v' w') =
      join (v.1 * v'.2.1 + v.2.1 * v'.1 - normB v.2.2 v'.2.2)
        (t • adjV v' + t' • adjV v + sq₂ w w') (act v w' + act v' w) := by
  rw [cross, join_add, sharp_join, sharp_join, sharp_join, join_sub, join_sub, detV_add, adjV_add,
    sq_add, map_add act, LinearMap.add_apply, map_add (act v), map_add (act v')]
  congr 1
  · ring
  · module
  · abel

/-! ## The group -/

variable (R) in
/-- The isometries of the pairs of octonions that normalize the vectors. -/
def vecGroup : Subgroup (Pairs R ≃ₗ[R] Pairs R) where
  carrier := {ψ | (∀ v, ∃ u, ∀ w, ψ (act (v9 v) w) = act (v9 u) (ψ w)) ∧
    (∀ v, ∃ u, ∀ w, ψ.symm (act (v9 v) w) = act (v9 u) (ψ.symm w)) ∧
    ∀ w w', nB (ψ w) (ψ w') = nB w w'}
  one_mem' := ⟨fun v ↦ ⟨v, fun _ ↦ rfl⟩, fun v ↦ ⟨v, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  mul_mem' {ψ χ} hψ hχ := by
    refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun w w' ↦ (hψ.2.2 _ _).trans (hχ.2.2 _ _)⟩
    · obtain ⟨u, hu⟩ := hχ.1 v
      obtain ⟨t, ht⟩ := hψ.1 u
      exact ⟨t, fun w ↦ (congrArg ψ (hu w)).trans (ht _)⟩
    · obtain ⟨u, hu⟩ := hψ.2.1 v
      obtain ⟨t, ht⟩ := hχ.2.1 u
      exact ⟨t, fun w ↦ (congrArg χ.symm (hu w)).trans (ht _)⟩
  inv_mem' {ψ} h := ⟨h.2.1, h.1, fun w w' ↦ by
    have := h.2.2 (ψ.symm w) (ψ.symm w')
    rw [ψ.apply_symm_apply, ψ.apply_symm_apply] at this
    exact this.symm⟩

/-! ## From the stabilizer to the group -/

lemma cross_pointE (A : AlbertAlgebra R) : cross (pointE R) A = join 0 (adjV (partV A)) 0 := by
  conv_lhs => rw [← join_parts A, pointE_eq]
  rw [cross_join]
  have h : adjV (0 : Vec10 R) = 0 := Prod.ext rfl (Prod.ext rfl neg_zero)
  congr 1
  · simp [normB]
  · rw [h, smul_zero, add_zero, one_smul]
    refine (add_eq_left.2 ?_)
    exact Prod.ext (by simp [sq₂, normB]) (Prod.ext (by simp [sq₂, normB]) (by simp [sq₂]))
  · rw [map_zero, map_zero, LinearMap.zero_apply, zero_add]

section Stab

variable {g : AlbertAlgebra R ≃ₗ[R] AlbertAlgebra R} (hg : g ∈ F4 R) (hE : g (pointE R) = pointE R)

include hg hE

lemma stab_cross (A : AlbertAlgebra R) :
    g (join 0 (adjV (partV A)) 0) = join 0 (adjV (partV (g A))) 0 := by
  rw [← cross_pointE, F4.map_cross hg, hE, cross_pointE]

lemma stab_V (v : Vec10 R) : g (join 0 v 0) = join 0 (partV (g (join 0 v 0))) 0 := by
  have h := stab_cross hg hE (join 0 (adjV v) 0)
  rw [show partV (join 0 (adjV v) 0) = adjV v from rfl, adjV_adjV] at h
  rw [h]
  rfl

lemma stab_W (w : Pairs R) : g (join 0 0 w) = join 0 0 (partW (g (join 0 0 w))) := by
  have h := stab_cross hg hE (join 0 0 w)
  have z : adjV (0 : Vec10 R) = 0 := Prod.ext rfl (Prod.ext rfl neg_zero)
  have z' : join (0 : R) 0 0 = 0 := by
    refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;> rfl
  rw [show partV (join 0 0 w) = 0 from rfl, z, z', map_zero, ← z'] at h
  have k : partV (g (join 0 0 w)) = 0 := by
    rw [← adjV_adjV (partV _), ← (join_eq h).2.1, z]
  have t := F4.diagSum_eq hg (join 0 0 w)
  rw [← join_parts (g _), diagSum_join, diagSum_join, k, add_right_inj] at t
  conv_lhs => rw [← join_parts (g _), k, t]

lemma stab_act (v : Vec10 R) (w : Pairs R) :
    partW (g (join 0 0 (act v w))) = act (partV (g (join 0 v 0))) (partW (g (join 0 0 w))) := by
  have c (v : Vec10 R) (w : Pairs R) : partW (cross (join 0 v 0) (join 0 0 w)) = act v w := by
    rw [cross_join, map_zero act, LinearMap.zero_apply, add_zero]
    rfl
  have c' (v : Vec10 R) (w : Pairs R) : cross (join 0 v 0) (join 0 0 w) = join 0 0 (act v w) := by
    rw [cross_join, map_zero act, LinearMap.zero_apply, add_zero]
    congr 1
    · simp [normB]
    · rw [zero_smul, zero_smul, zero_add, zero_add]
      exact Prod.ext (by simp [sq₂, normB]) (Prod.ext (by simp [sq₂, normB]) (by simp [sq₂]))
  rw [← c', F4.map_cross hg, stab_V hg hE, stab_W hg hE, c]
  rfl

lemma stab_trV (v : Vec10 R) : trV (partV (g (join 0 v 0))) = trV v := by
  have t := F4.diagSum_eq hg (join 0 v 0)
  rwa [stab_V hg hE, diagSum_join, diagSum_join, add_zero, add_zero] at t

lemma stab_nB (w w' : Pairs R) :
    nB (partW (g (join 0 0 w))) (partW (g (join 0 0 w'))) = nB w w' := by
  have c (w w' : Pairs R) : diagSum (cross (join 0 0 w) (join 0 0 w')) = -nB w w' := by
    rw [cross_join, diagSum_join]
    simp [trV, sq₂, nB, normB]
    ring
  have t := F4.diagSum_eq hg (cross (join 0 0 w) (join 0 0 w'))
  rw [F4.map_cross hg, stab_W hg hE, stab_W hg hE w', c, c] at t
  exact neg_injective t

end Stab

lemma eq_v9 {v : Vec10 R} (h : trV v = 0) : v9 (v.1, v.2.2) = v :=
  Prod.ext rfl (Prod.ext (neg_eq_of_add_eq_zero_right h) rfl)

/-- The action on the pairs, as a linear map. -/
def resL (g : AlbertAlgebra R ≃ₗ[R] AlbertAlgebra R) : Pairs R →ₗ[R] Pairs R where
  toFun w := partW (g (join 0 0 w))
  map_add' w w' := by
    have : join (0 : R) 0 (w + w') = join 0 0 w + join 0 0 w' := by
      rw [join_add, add_zero, add_zero]
    rw [this, map_add]
    rfl
  map_smul' c w := by
    have : join (0 : R) 0 (c • w) = c • join 0 0 w := by rw [join_smul, mul_zero, smul_zero]
    rw [this, map_smul]
    rfl

lemma resL_mul (g h : stabE R) (w : Pairs R) :
    resL (g * h).1.1 w = resL g.1.1 (resL h.1.1 w) :=
  congrArg (fun A ↦ partW (g.1.1 A)) (stab_W h.1.2 h.2 w)

lemma resL_one (w : Pairs R) : resL (1 : stabE R).1.1 w = w := rfl

/-- *The action of the stabilizer on the pairs.* -/
def resE : stabE R →* vecGroup R where
  toFun g := ⟨{ resL g.1.1 with
      invFun := resL (g⁻¹).1.1
      left_inv := fun w ↦ (resL_mul g⁻¹ g w).symm.trans (by rw [inv_mul_cancel, resL_one])
      right_inv := fun w ↦ (resL_mul g g⁻¹ w).symm.trans (by rw [mul_inv_cancel, resL_one]) },
    fun v ↦ ⟨_, fun w ↦ (stab_act g.1.2 g.2 (v9 v) w).trans (by
      rw [← eq_v9 ((stab_trV g.1.2 g.2 (v9 v)).trans (add_neg_cancel v.1))]
      rfl)⟩,
    fun v ↦ ⟨_, fun w ↦ (stab_act (g⁻¹).1.2 (g⁻¹).2 (v9 v) w).trans (by
      rw [← eq_v9 ((stab_trV (g⁻¹).1.2 (g⁻¹).2 (v9 v)).trans (add_neg_cancel v.1))]
      rfl)⟩,
    stab_nB g.1.2 g.2⟩
  map_one' := Subtype.ext (LinearEquiv.ext resL_one)
  map_mul' g h := Subtype.ext (LinearEquiv.ext (resL_mul g h))

lemma resE_apply (g : stabE R) (w : Pairs R) :
    (resE g).1 w = partW (g.1.1 (join 0 0 w)) := rfl

lemma resE_injective : Function.Injective (resE (R := R)) := by
  refine (injective_iff_map_eq_one _).2 fun g h ↦ Subtype.ext (Subtype.ext (LinearEquiv.ext
    fun A ↦ ?_))
  have hw (w) : partW (g.1.1 (join 0 0 w)) = w := LinearEquiv.congr_fun (congrArg Subtype.val h) w
  have hv (v) : partV (g.1.1 (join 0 v 0)) = v := act_injective (LinearMap.ext fun w ↦ by
    have := stab_act g.1.2 g.2 v w
    rwa [hw, hw, eq_comm] at this)
  have e : A = A.diag 1 • pointE R + join 0 (partV A) 0 + join 0 0 (partW A) := by
    conv_lhs => rw [← join_parts A]
    rw [pointE_eq, join_smul, join_add, join_add]
    simp
  change g.1.1 A = A
  conv_lhs => rw [e]
  rw [map_add, map_add, map_smul, mem_stabE.1 g.2, stab_V g.1.2 g.2, stab_W g.1.2 g.2, hv, hw, ← e]

end AtlasOfSpheres.OP2
