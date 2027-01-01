import AtlasOfSpheres.Theory.Motivic.SpinNineVectors

/-!
# The products of two vectors generate the endomorphisms of the pairs of octonions

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.
## Main results

* `eq_top_of_vectors`: *a subalgebra of the endomorphisms of the pairs of octonions that contains
  the products of two vectors (`v9`) is everything*, over every commutative ring.
* `exists_scalar`: an endomorphism that anticommutes with all vectors is a scalar `c` with
  `2 c = 0`.

The proof is a vacuum argument: a product of eight vectors is a projection to a line, and the
products of two vectors move that line to all pairs.

## Generality

Every commutative ring, `2` invertible or not.

## References

None was read for this file.
-/

universe u

namespace AtlasOfSpheres.OP2

open TauCeti Matrix

variable {R : Type*} [CommRing R]

lemma act_v9_zero (y : Octonion R) (w : Pairs R) :
    act (v9 (0, y)) w = (Octonion.conj (y * w.2), Octonion.conj (w.1 * y)) := by
  rw [act_apply, v9_apply]
  exact Prod.ext (by simp) (by simp)

lemma act_h (w : Pairs R) : act (v9 (1, 0)) w = (-w.1, w.2) := by
  rw [act_apply, v9_apply]
  exact Prod.ext (by simp) (by simp)

/-- The product of eight vectors that is minus the projection to a line. -/
lemma vacuum (w : Pairs R) :
    act (v9 (0, ⟨1, 0, 0, 0⟩)) (act (v9 (0, ⟨0, 1, 0, 0⟩))
      (act (v9 (0, ⟨0, 0, ![1, 0, 0], 0⟩)) (act (v9 (0, ⟨0, 0, 0, ![1, 0, 0]⟩))
        (act (v9 (0, ⟨0, 0, ![0, 1, 0], 0⟩)) (act (v9 (0, ⟨0, 0, 0, ![0, 1, 0]⟩))
          (act (v9 (0, ⟨0, 0, ![0, 0, 1], 0⟩)) (act (v9 (0, ⟨0, 0, 0, ![0, 0, 1]⟩)) w))))))) =
    -(nB ((⟨1, 0, 0, 0⟩, 0) : Pairs R) w • ((⟨0, 1, 0, 0⟩, 0) : Pairs R)) := by
  simp only [act_v9_zero]
  refine Prod.ext ?_ ?_ <;> refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> (try fin_cases j) <;>
    simp [crossProduct, dotProduct, Fin.sum_univ_three, vecHead, vecTail, nB, normB]

/-- A submodule of the octonions that is stable under right multiplications and contains one of the
two idempotents contains everything. -/
lemma mem_of_right {M : Submodule R (Octonion R)} (hM : ∀ z ∈ M, ∀ y, z * y ∈ M)
    (h : (⟨1, 0, 0, 0⟩ : Octonion R) ∈ M ∨ (⟨0, 1, 0, 0⟩ : Octonion R) ∈ M) (x) : x ∈ M := by
  have ha : (⟨1, 0, 0, 0⟩ : Octonion R) ∈ M → (⟨0, 1, 0, 0⟩ : Octonion R) ∈ M := fun h ↦ by
    have := hM _ (hM _ (hM _ h ⟨0, 0, ![1, 0, 0], 0⟩) ⟨0, 0, ![0, 1, 0], 0⟩) ⟨0, 0, ![0, 0, 1], 0⟩
    convert this using 1
    refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> (try fin_cases j) <;>
      simp [crossProduct, dotProduct, Fin.sum_univ_three]
  have hb : (⟨0, 1, 0, 0⟩ : Octonion R) ∈ M → (⟨1, 0, 0, 0⟩ : Octonion R) ∈ M := fun h ↦ by
    have := M.neg_mem
      (hM _ (hM _ (hM _ h ⟨0, 0, 0, ![1, 0, 0]⟩) ⟨0, 0, 0, ![0, 1, 0]⟩) ⟨0, 0, 0, ![0, 0, 1]⟩)
    convert this using 1
    refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> (try fin_cases j) <;>
      simp [crossProduct, dotProduct, Fin.sum_univ_three]
  have h1 : (1 : Octonion R) ∈ M := by
    have := M.add_mem (h.elim id hb) (h.elim ha id)
    convert this using 1
    refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> simp
  simpa using hM _ h1 x

/-- A submodule of the pairs that is stable under products of two vectors and contains one of two
elements contains everything. -/
lemma mem_of_vectors {M : Submodule R (Pairs R)}
    (hM : ∀ w ∈ M, ∀ u v, act (v9 u) (act (v9 v) w) ∈ M)
    (h : ((⟨1, 0, 0, 0⟩, 0) : Pairs R) ∈ M ∨ ((⟨0, 1, 0, 0⟩, 0) : Pairs R) ∈ M) (w) : w ∈ M := by
  let M₀ := M.comap (LinearMap.inl R (Octonion R) (Octonion R))
  have h₀ (z) : (z, 0) ∈ M := by
    refine mem_of_right (M := M₀) (fun z hz y ↦ ?_) h z
    have := hM _ hz (0, 1) (0, y)
    rw [act_v9_zero, act_v9_zero] at this
    change (z * y, 0) ∈ M
    convert this using 2 <;> simp [-Octonion.conj_mul]
  have h₂ (z) : (0, z) ∈ M := by
    have := hM _ (h₀ 1) (1, 0) (0, Octonion.conj z)
    rw [act_h, act_v9_zero] at this
    convert this using 2 <;> simp
  simpa using M.add_mem (h₀ w.1) (h₂ w.2)

/-- The endomorphisms of rank one, `w ↦ nB a w • b`. -/
def rk : Pairs R →ₗ[R] Pairs R →ₗ[R] Module.End R (Pairs R) :=
  LinearMap.mk₂ R
    (fun a b ↦
      { toFun := fun w ↦ nB a w • b
        map_add' := fun x y ↦ by
          rw [← add_smul, nB_comm, nB_comm a, nB_comm a, nB_add]
        map_smul' := fun c x ↦ by
          rw [RingHom.id_apply, smul_smul, nB_comm, nB_comm a, nB_smul] })
    (fun x y b ↦ LinearMap.ext fun w ↦ (congrArg (· • b) (nB_add x y w)).trans (add_smul _ _ _))
    (fun c x b ↦ LinearMap.ext fun w ↦ (congrArg (· • b) (nB_smul c x w)).trans (mul_smul _ _ _))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ smul_add _ _ _)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ smul_comm _ _ _)

lemma rk_apply (a b w : Pairs R) : rk a b w = nB a w • b := rfl

/-- The coordinate octonions. -/
def octE : Fin 8 → Octonion R :=
  ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, ![1, 0, 0], 0⟩, ⟨0, 0, ![0, 1, 0], 0⟩, ⟨0, 0, ![0, 0, 1], 0⟩,
    ⟨0, 0, 0, ![1, 0, 0]⟩, ⟨0, 0, 0, ![0, 1, 0]⟩, ⟨0, 0, 0, ![0, 0, 1]⟩]

/-- The dual basis of the coordinate octonions. -/
def octE' : Fin 8 → Octonion R :=
  ![⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, ![-1, 0, 0]⟩, ⟨0, 0, 0, ![0, -1, 0]⟩,
    ⟨0, 0, 0, ![0, 0, -1]⟩, ⟨0, 0, ![-1, 0, 0], 0⟩, ⟨0, 0, ![0, -1, 0], 0⟩, ⟨0, 0, ![0, 0, -1], 0⟩]

lemma sum_octE (x : Octonion R) : ∑ j, normB (octE' j) x • octE j = x := by
  simp only [Fin.sum_univ_eight]
  refine oct_ext ?_ ?_ (fun j ↦ ?_) fun j ↦ ?_ <;> (try fin_cases j) <;>
    simp [octE, octE', normB, dotProduct, Fin.sum_univ_three]

/-- Every endomorphism is a sum of endomorphisms of rank one. -/
lemma sum_rk (f : Module.End R (Pairs R)) :
    f = ∑ j, rk (octE' j, 0) (f (octE j, 0)) + ∑ j, rk (0, octE' j) (f (0, octE j)) := by
  refine LinearMap.ext fun w ↦ ?_
  have h : w = ∑ j, nB (octE' j, 0) w • ((octE j, 0) : Pairs R) +
      ∑ j, nB (0, octE' j) w • ((0, octE j) : Pairs R) := by
    have h₁ (j : Fin 8) : nB (octE' j, 0) w = normB (octE' j) w.1 := by simp [nB, normB]
    have h₂ (j : Fin 8) : nB (0, octE' j) w = normB (octE' j) w.2 := by simp [nB, normB]
    simp only [h₁, h₂]
    refine Prod.ext ?_ ?_
    · simpa [Prod.fst_sum] using (sum_octE w.1).symm
    · simpa [Prod.snd_sum] using (sum_octE w.2).symm
  conv_lhs => rw [h]
  simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply, rk_apply]

/-- The projection to the line is a product of eight vectors. -/
lemma rk_vacuum : rk ((⟨1, 0, 0, 0⟩, 0) : Pairs R) (⟨0, 1, 0, 0⟩, 0) =
    -(act (v9 (0, ⟨1, 0, 0, 0⟩)) * act (v9 (0, ⟨0, 1, 0, 0⟩)) *
      (act (v9 (0, ⟨0, 0, ![1, 0, 0], 0⟩)) * act (v9 (0, ⟨0, 0, 0, ![1, 0, 0]⟩)) *
        (act (v9 (0, ⟨0, 0, ![0, 1, 0], 0⟩)) * act (v9 (0, ⟨0, 0, 0, ![0, 1, 0]⟩)) *
          (act (v9 (0, ⟨0, 0, ![0, 0, 1], 0⟩)) * act (v9 (0, ⟨0, 0, 0, ![0, 0, 1]⟩)))))) := by
  refine LinearMap.ext fun w ↦ ?_
  simp only [LinearMap.neg_apply, mul_apply_eq_comp]
  rw [vacuum, neg_neg, rk_apply]

/-- *The products of two vectors generate all endomorphisms of the pairs.* -/
theorem eq_top_of_vectors {S : Subalgebra R (Module.End R (Pairs R))}
    (hS : ∀ u v, act (v9 u) * act (v9 v) ∈ S) : S = ⊤ := by
  let o : Pairs R := (⟨0, 1, 0, 0⟩, 0)
  let o' : Pairs R := (⟨1, 0, 0, 0⟩, 0)
  have p₀ : rk o' o ∈ S := by
    rw [rk_vacuum]
    exact S.neg_mem (S.mul_mem (hS _ _) (S.mul_mem (hS _ _) (S.mul_mem (hS _ _) (hS _ _))))
  have p₁ (b) : rk o' b ∈ S := by
    refine mem_of_vectors (M := S.toSubmodule.comap (rk o')) (fun b hb u v ↦ ?_) (.inr p₀) b
    have e : rk o' (act (v9 u) (act (v9 v) b)) = act (v9 u) * act (v9 v) * rk o' b :=
      LinearMap.ext fun w ↦ by
        change _ = act (v9 u) (act (v9 v) (nB o' w • b))
        rw [map_smul, map_smul]
        rfl
    change rk o' (act (v9 u) (act (v9 v) b)) ∈ S
    exact e ▸ S.mul_mem (hS u v) hb
  have p₂ (a b) : rk a b ∈ S := by
    refine mem_of_vectors (M := S.toSubmodule.comap (rk.flip b)) (fun a ha u v ↦ ?_)
      (.inl (p₁ b)) a
    have e : rk (act (v9 u) (act (v9 v) a)) b = rk a b * (act (v9 v) * act (v9 u)) :=
      LinearMap.ext fun w ↦ by
        change nB _ w • b = nB a (act (v9 v) (act (v9 u) w)) • b
        rw [nB_act, nB_act]
    change rk (act (v9 u) (act (v9 v) a)) b ∈ S
    exact e ▸ S.mul_mem ha (hS v u)
  refine Algebra.eq_top_iff.2 fun f ↦ ?_
  rw [sum_rk f]
  exact S.add_mem (S.sum_mem fun _ _ ↦ p₂ _ _) (S.sum_mem fun _ _ ↦ p₂ _ _)

/-- *An endomorphism that anticommutes with all vectors is a scalar `c` with `2 c = 0`.* -/
theorem exists_scalar {f : Module.End R (Pairs R)}
    (hf : ∀ u w, act (v9 u) (f w) + f (act (v9 u) w) = 0) :
    ∃ c : R, c + c = 0 ∧ ∀ w, f w = c • w := by
  -- `f` commutes with the products of two vectors, so with everything
  have h : Subalgebra.centralizer R {f} = ⊤ := eq_top_of_vectors fun u v ↦ by
    rw [Subalgebra.mem_centralizer_iff]
    intro k hk
    rw [Set.mem_singleton_iff.1 hk]
    refine LinearMap.ext fun w ↦ ?_
    change f (act (v9 u) (act (v9 v) w)) = act (v9 u) (act (v9 v) (f w))
    rw [eq_neg_of_add_eq_zero_right (hf u _), eq_neg_of_add_eq_zero_right (hf v _), map_neg,
      neg_neg]
  let o : Pairs R := (1, 0)
  let o' : Pairs R := (⟨1, 0, 0, 0⟩, 0)
  have ho : nB o' o = 1 := by simp [nB, normB, o, o']
  have hc (w) : f w = nB o' (f o) • w := by
    have k : rk o' w ∈ Subalgebra.centralizer R {f} := h ▸ Algebra.mem_top
    have := LinearMap.congr_fun ((Subalgebra.mem_centralizer_iff R).1 k f rfl) o
    change f (nB o' o • w) = nB o' (f o) • w at this
    rwa [ho, one_smul] at this
  refine ⟨nB o' (f o), ?_, hc⟩
  have := congrArg (nB o') (hf (1, 0) o)
  rw [hc, map_smul, hc (act _ _), ← add_smul, act_h] at this
  rw [nB_comm, nB_smul, nB_comm, nB_comm o' 0, ← zero_smul R (0 : Pairs R), nB_smul,
    zero_mul] at this
  have h' : nB o' ((-o.1, o.2) : Pairs R) = -1 := by simp [nB, normB, o, o']
  rw [nB_comm _ o', nB_comm _ o', h', mul_neg, mul_one, neg_eq_zero] at this
  exact this

end AtlasOfSpheres.OP2
