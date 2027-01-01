import AtlasOfSpheres.Theory.Motivic.SpinNineStabilizer
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.CliffordGroup
import TauCeti.LinearAlgebra.QuadraticForm.Split

/-!
# The spin group of rank nine, acting on pairs of octonions

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.
## Main definitions and results

* `cl`: the Clifford algebra of the split form of rank nine, acting on the pairs of octonions. The
  vectors act by `act`.
* `exists_even`, `cl_injOn_even`, `cl_injOn_odd`: *the even part of the Clifford algebra is the
  algebra of all linear endomorphisms of the pairs*, and the odd part embeds.
* `spinVecEquiv`: *TauCeti's `CliffordAlgebra.normOneSpinGroup` of the split form of rank nine is
  isomorphic to `vecGroup R`*. An element of the spin group is an even unit `x` of the Clifford
  algebra that normalizes the vectors and has `reverse x * x = 1`.

## Generality

Every commutative ring, `2` invertible or not. The form is given as a quadratic form `Q` that
agrees with TauCeti's `splitForm R 9`, so that the base change of the split form over `ℤ` is
covered without a transport.

## References

None was read for this file. The Clifford algebras and the spin group are mathlib's and TauCeti's.
-/

universe u

namespace AtlasOfSpheres.OP2

open TauCeti Matrix CliffordAlgebra

variable {R : Type*} [CommRing R]

/-- The vectors in coordinates: the split form `x₀ x₈ + x₁ x₇ + x₂ x₆ + x₃ x₅ + x₄²` is the form
`a² + n(x)`. -/
def vec : (Fin 9 → R) ≃ₗ[R] R × Octonion R where
  toFun x := (x 4, ⟨x 0, x 8, ![x 1, x 2, x 3], ![-x 7, -x 6, -x 5]⟩)
  map_add' x y := Prod.ext rfl (Octonion.ext rfl rfl (by
      funext j
      fin_cases j <;> rfl) (by
      funext j
      fin_cases j <;> exact neg_add _ _))
  map_smul' c x := Prod.ext rfl (Octonion.ext rfl rfl (by
      funext j
      fin_cases j <;> rfl) (by
      funext j
      fin_cases j <;> exact (mul_neg _ _).symm))
  invFun v := ![v.2.a, v.2.v 0, v.2.v 1, v.2.v 2, v.1, -v.2.w 2, -v.2.w 1, -v.2.w 0, v.2.b]
  left_inv x := by
    funext j
    fin_cases j <;> first | rfl | exact neg_neg _
  right_inv v := Prod.ext rfl (Octonion.ext rfl rfl (by
      funext j
      fin_cases j <;> rfl) (by
      funext j
      fin_cases j <;> exact neg_neg _))

lemma splitForm_eq (x : Fin 9 → R) : QuadraticForm.splitForm R 9 x =
    (vec x).1 * (vec x).1 + Octonion.norm (vec x).2 := by
  have h : QuadraticForm.splitForm R 9 x =
      x 0 * x 8 + x 1 * x 7 + x 2 * x 6 + x 3 * x 5 + x 4 * x 4 := by
    rw [QuadraticForm.splitForm_apply]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [Fin.rev, Fin.ext_iff]
    ring
  rw [h]
  simp only [vec, Octonion.norm_def, dotProduct, Fin.sum_univ_three, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, cons_val_zero, cons_val_one, cons_val]
  ring

variable {Q : QuadraticForm R (Fin 9 → R)} (hQ : Q = QuadraticForm.splitForm R 9)

/-- The Clifford algebra of the split form of rank nine acts on the pairs of octonions. -/
def cl : CliffordAlgebra Q →ₐ[R] Module.End R (Pairs R) :=
  CliffordAlgebra.lift Q ⟨act ∘ₗ v9 ∘ₗ vec.toLinearMap, fun m ↦ LinearMap.ext fun w ↦ by
    rw [hQ, splitForm_eq]
    exact act_act_v9 (vec m) w⟩

lemma cl_ι (m : Fin 9 → R) : cl hQ (ι Q m) = act (v9 (vec m)) := lift_ι_apply _ _ _

/-- *The even part acts by all endomorphisms.* -/
lemma exists_even (f : Module.End R (Pairs R)) : ∃ c ∈ even Q, cl hQ c = f := by
  have h : (even Q).map (cl hQ) = ⊤ := eq_top_of_vectors fun u v ↦ by
    refine ⟨ι Q (vec.symm u) * ι Q (vec.symm v), ι_mul_ι_mem_evenOdd_zero Q _ _, ?_⟩
    change cl hQ (ι Q _ * ι Q _) = _
    rw [map_mul, cl_ι, cl_ι, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have : f ∈ (even Q).map (cl hQ) := h ▸ Algebra.mem_top
  exact this

/-- The two homogeneous parts, acting on the pairs. -/
noncomputable def cl₂ :
    CliffordAlgebra Q →ₗ[R] Module.End R (Pairs R) × Module.End R (Pairs R) :=
  ((cl hQ).toLinearMap ∘ₗ GradedAlgebra.proj (evenOdd Q) 0).prod
    ((cl hQ).toLinearMap ∘ₗ GradedAlgebra.proj (evenOdd Q) 1)

lemma cl₂_even {c : CliffordAlgebra Q} (hc : c ∈ evenOdd Q 0) : cl₂ hQ c = (cl hQ c, 0) := by
  refine Prod.ext ?_ ?_
  · change cl hQ (GradedAlgebra.proj (evenOdd Q) 0 c) = _
    rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same _ hc]
  · change cl hQ (GradedAlgebra.proj (evenOdd Q) 1 c) = _
    rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne _ hc zero_ne_one, map_zero]

lemma cl₂_odd {c : CliffordAlgebra Q} (hc : c ∈ evenOdd Q 1) : cl₂ hQ c = (0, cl hQ c) := by
  refine Prod.ext ?_ ?_
  · change cl hQ (GradedAlgebra.proj (evenOdd Q) 0 c) = _
    rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne _ hc one_ne_zero, map_zero]
  · change cl hQ (GradedAlgebra.proj (evenOdd Q) 1 c) = _
    rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same _ hc]

lemma cl₂_surjective : Function.Surjective (cl₂ hQ) := by
  rintro ⟨f, g⟩
  let e : Fin 9 → R := vec.symm (1, 0)
  have he : cl hQ (ι Q e) * cl hQ (ι Q e) = 1 := by
    rw [cl_ι, LinearEquiv.apply_symm_apply]
    refine LinearMap.ext fun w ↦ (act_act_v9 _ w).trans ?_
    simp
  obtain ⟨c, hc, rfl⟩ := exists_even hQ f
  obtain ⟨d, hd, h⟩ := exists_even hQ (g * cl hQ (ι Q e))
  have hd' : d * ι Q e ∈ evenOdd Q 1 :=
    zero_add (1 : ZMod 2) ▸ SetLike.mul_mem_graded (A := evenOdd Q) hd (ι_mem_evenOdd_one Q e)
  refine ⟨c + d * ι Q e, ?_⟩
  rw [map_add, cl₂_even hQ hc, cl₂_odd hQ hd', map_mul, h, mul_assoc, he, mul_one]
  simp

/-- The Clifford algebra has the same rank as its image. -/
lemma cl₂_injective : Function.Injective (cl₂ hQ) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R (CliffordAlgebra Q)
    exact Function.injective_of_subsingleton _
  have h : Module.finrank R (Module.End R (Pairs R) × Module.End R (Pairs R)) =
      Module.finrank R (CliffordAlgebra Q) := by
    rw [finrank_eq_two_pow, Module.finrank_prod, Module.finrank_linearMap, Module.finrank_prod,
      Octonion.finrank_eq_eight, Module.finrank_fin_fun]
    norm_num
  let e := LinearEquiv.ofFinrankEq _ _ h
  have := OrzechProperty.injective_of_surjective_endomorphism (e.toLinearMap ∘ₗ cl₂ hQ)
    (e.surjective.comp (cl₂_surjective hQ))
  exact Function.Injective.of_comp this

lemma cl_injOn_even {c d : CliffordAlgebra Q} (hc : c ∈ evenOdd Q 0) (hd : d ∈ evenOdd Q 0)
    (h : cl hQ c = cl hQ d) : c = d :=
  cl₂_injective hQ (by rw [cl₂_even hQ hc, cl₂_even hQ hd, h])

lemma cl_injOn_odd {c d : CliffordAlgebra Q} (hc : c ∈ evenOdd Q 1) (hd : d ∈ evenOdd Q 1)
    (h : cl hQ c = cl hQ d) : c = d :=
  cl₂_injective hQ (by rw [cl₂_odd hQ hc, cl₂_odd hQ hd, h])

/-- *The reversion of the Clifford algebra is the adjoint for the bilinear form.* -/
lemma nB_cl (c : CliffordAlgebra Q) (w w' : Pairs R) :
    nB (cl hQ c w) w' = nB w (cl hQ (reverse c) w') := by
  induction c using CliffordAlgebra.induction generalizing w w' with
  | algebraMap r =>
    rw [reverse.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, nB_smul, nB_comm w (r • w'), nB_smul, nB_comm w]
  | ι m => rw [reverse_ι, cl_ι, nB_act]
  | mul a b ha hb =>
    rw [reverse.map_mul, map_mul, map_mul]
    exact (ha _ _).trans (hb _ _)
  | add a b ha hb =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, nB_add, ha, hb,
      nB_comm w, nB_comm w, nB_comm w, nB_add]

/-! ## The spin group -/

/-- A unit of the Clifford algebra, acting on the pairs. -/
def unitAct : (CliffordAlgebra Q)ˣ →* (Pairs R ≃ₗ[R] Pairs R) where
  toFun x := { cl hQ x with
    invFun := cl hQ (x⁻¹ : (CliffordAlgebra Q)ˣ)
    left_inv := fun w ↦ by
      change (cl hQ _ * cl hQ _) w = w
      rw [← map_mul, x.inv_mul, map_one]
      rfl
    right_inv := fun w ↦ by
      change (cl hQ _ * cl hQ _) w = w
      rw [← map_mul, x.mul_inv, map_one]
      rfl }
  map_one' := LinearEquiv.ext fun w ↦ LinearMap.congr_fun (map_one (cl hQ)) w
  map_mul' x y := LinearEquiv.ext fun w ↦ LinearMap.congr_fun (map_mul (cl hQ) _ _) w

lemma unitAct_apply (x : (CliffordAlgebra Q)ˣ) (w : Pairs R) : unitAct hQ x w = cl hQ x w := rfl

lemma unitAct_vec {x : (CliffordAlgebra Q)ˣ}
    (h : ∀ m, (x : CliffordAlgebra Q) * ι Q m * ↑x⁻¹ ∈ LinearMap.range (ι Q)) (v) :
    ∃ u, ∀ w, unitAct hQ x (act (v9 v) w) = act (v9 u) (unitAct hQ x w) := by
  obtain ⟨m, hm⟩ := h (vec.symm v)
  refine ⟨vec m, fun w ↦ ?_⟩
  have e : ι Q m * (x : CliffordAlgebra Q) = x * ι Q (vec.symm v) := by
    rw [hm, mul_assoc, x.inv_mul, mul_one]
  have := LinearMap.congr_fun (congrArg (cl hQ) e) w
  rw [map_mul, map_mul, cl_ι, cl_ι, LinearEquiv.apply_symm_apply] at this
  exact this.symm

lemma unitAct_mem {x : (CliffordAlgebra Q)ˣ} (hx : x ∈ normOneSpinGroup Q) :
    unitAct hQ x ∈ vecGroup R := by
  obtain ⟨h, hr⟩ := mem_normOneSpinGroup_iff.1 hx
  obtain ⟨-, h₁, h₂⟩ := mem_specialCliffordGroup_iff_conj.1 h
  refine ⟨unitAct_vec hQ h₁, fun v ↦ ?_, fun w w' ↦ ?_⟩
  · have := unitAct_vec hQ (x := x⁻¹) (by simpa only [inv_inv] using h₂) v
    rwa [map_inv] at this
  · rw [unitAct_apply, unitAct_apply, nB_cl]
    change nB w ((cl hQ _ * cl hQ _) w') = _
    rw [← map_mul, hr, map_one]
    rfl

/-- *The spin group acting on the pairs.* -/
noncomputable def spinVec : normOneSpinGroup Q →* vecGroup R :=
  ((unitAct hQ).comp (normOneSpinGroup Q).subtype).codRestrict _ fun x ↦ unitAct_mem hQ x.2

lemma spinVec_apply (x : normOneSpinGroup Q) (w : Pairs R) :
    (spinVec hQ x).1 w = cl hQ (x.1 : CliffordAlgebra Q) w := rfl

lemma even_of_mem {x : (CliffordAlgebra Q)ˣ} (hx : x ∈ normOneSpinGroup Q) :
    (x : CliffordAlgebra Q) ∈ evenOdd Q 0 :=
  (mem_specialCliffordGroup_iff_conj.1 (mem_normOneSpinGroup_iff.1 hx).1).1

lemma spinVec_injective : Function.Injective (spinVec hQ) := fun x y h ↦
  Subtype.ext (Units.ext (cl_injOn_even hQ (even_of_mem x.2) (even_of_mem y.2)
    (LinearMap.ext fun w ↦ LinearEquiv.congr_fun (congrArg Subtype.val h) w)))

lemma spinVec_surjective : Function.Surjective (spinVec hQ) := by
  rintro ⟨ψ, hψ⟩
  obtain ⟨c, hc, h⟩ := exists_even hQ ψ.toLinearMap
  obtain ⟨d, hd, k⟩ := exists_even hQ ψ.symm.toLinearMap
  have hm {a b : CliffordAlgebra Q} (ha : a ∈ evenOdd Q 0) (hb : b ∈ evenOdd Q 0) :
      a * b ∈ evenOdd Q 0 :=
    zero_add (0 : ZMod 2) ▸ SetLike.mul_mem_graded (A := evenOdd Q) ha hb
  have h1 : (1 : CliffordAlgebra Q) ∈ evenOdd Q 0 := SetLike.one_mem_graded _
  let x : (CliffordAlgebra Q)ˣ := ⟨c, d,
    cl_injOn_even hQ (hm hc hd) h1 (by
      rw [map_mul, h, k, map_one]
      exact LinearMap.ext ψ.apply_symm_apply),
    cl_injOn_even hQ (hm hd hc) h1 (by
      rw [map_mul, h, k, map_one]
      exact LinearMap.ext ψ.symm_apply_apply)⟩
  have ho {a b : CliffordAlgebra Q} (ha : a ∈ evenOdd Q 0) (hb : b ∈ evenOdd Q 0) (m) :
      a * ι Q m * b ∈ evenOdd Q 1 := by
    have := SetLike.mul_mem_graded (A := evenOdd Q)
      (SetLike.mul_mem_graded (A := evenOdd Q) ha (ι_mem_evenOdd_one Q m)) hb
    rwa [zero_add, add_zero] at this
  have hk : cl hQ (x⁻¹ : (CliffordAlgebra Q)ˣ) = ψ.symm.toLinearMap := k
  have hx : x ∈ normOneSpinGroup Q := by
    refine mem_normOneSpinGroup_iff.2 ⟨mem_specialCliffordGroup_iff_conj.2 ⟨hc, fun m ↦ ?_,
      fun m ↦ ?_⟩, ?_⟩
    · obtain ⟨u, hu⟩ := hψ.1 (vec m)
      refine ⟨vec.symm u, cl_injOn_odd hQ (ι_mem_evenOdd_one Q _) (ho hc hd m) ?_⟩
      rw [map_mul, map_mul, cl_ι, cl_ι, LinearEquiv.apply_symm_apply, h, hk]
      refine LinearMap.ext fun w ↦ ?_
      change _ = ψ (act (v9 (vec m)) (ψ.symm w))
      rw [hu, ψ.apply_symm_apply]
    · obtain ⟨u, hu⟩ := hψ.2.1 (vec m)
      refine ⟨vec.symm u, cl_injOn_odd hQ (ι_mem_evenOdd_one Q _) (ho hd hc m) ?_⟩
      rw [map_mul, map_mul, cl_ι, cl_ι, LinearEquiv.apply_symm_apply, h, hk]
      refine LinearMap.ext fun w ↦ ?_
      change _ = ψ.symm (act (v9 (vec m)) (ψ w))
      rw [hu, ψ.symm_apply_apply]
    · refine cl_injOn_even hQ (hm ((reverse_mem_evenOdd_iff Q).2 hc) hc) h1 (LinearMap.ext
        fun w' ↦ nB_ext fun w ↦ ?_)
      rw [nB_comm, nB_comm _ w, map_mul, map_one]
      change nB w (cl hQ (reverse c) (cl hQ c w')) = nB w w'
      rw [← nB_cl, h]
      exact hψ.2.2 w w'
  exact ⟨⟨x, hx⟩, Subtype.ext (LinearEquiv.ext fun w ↦ LinearMap.congr_fun h w)⟩

/-- *The spin group of the split form of rank nine is the group of the isometries of the pairs of
octonions that normalize the vectors*, over every commutative ring. -/
noncomputable def spinVecEquiv : normOneSpinGroup Q ≃* vecGroup R :=
  MulEquiv.ofBijective (spinVec hQ) ⟨spinVec_injective hQ, spinVec_surjective hQ⟩

lemma spinVecEquiv_apply (x : normOneSpinGroup Q) (w : Pairs R) :
    (spinVecEquiv hQ x).1 w = cl hQ (x.1 : CliffordAlgebra Q) w := rfl

end AtlasOfSpheres.OP2
