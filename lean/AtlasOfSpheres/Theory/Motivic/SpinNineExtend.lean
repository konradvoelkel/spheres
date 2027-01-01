import AtlasOfSpheres.Theory.Motivic.SpinNineStabilizer

/-!
# The stabilizer of a point of the octonionic plane is the group of isometries of the vectors

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.
## Main results

* `exists_conj`: an automorphism in `vecGroup R` normalizes the ten-dimensional space of the
  matrices polar to the point, not only the nine-dimensional one of trace zero.
* `sq_conj`: it preserves the adjoint of a pair, not only its polarization.
* `resE_bijective`, `stabEquiv`: *the stabilizer of the base point is isomorphic to `vecGroup R`.*

## Generality

Every commutative ring. Where `2` is invertible the first two are immediate, because the vectors and
the unit span all ten dimensions and a quadratic map is determined by its polarization; here they
are proved without dividing by `2`.

## References

None was read for this file.
-/

universe u

namespace AtlasOfSpheres.OP2

open TauCeti Matrix

variable {R : Type*} [CommRing R]

/-- A linear map into the image of an injective one lifts. -/
lemma exists_lift {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M]
    [Module R N] [Module R P] {f : M →ₗ[R] P} (hf : Function.Injective f) (g : N →ₗ[R] P)
    (h : ∀ n, ∃ m, f m = g n) : ∃ k : N →ₗ[R] M, ∀ n, f (k n) = g n :=
  ⟨(LinearEquiv.ofInjective f hf).symm.toLinearMap ∘ₗ g.codRestrict (LinearMap.range f) h, fun n ↦
    congrArg Subtype.val ((LinearEquiv.ofInjective f hf).apply_symm_apply
      (g.codRestrict (LinearMap.range f) h n))⟩

lemma v9_injective : Function.Injective (v9 (R := R)) := fun _ _ h ↦
  Prod.ext (congrArg (fun x : Vec10 R ↦ x.1) h) (congrArg (fun x : Vec10 R ↦ x.2.2) h)

section Conj

variable {ψ : Pairs R ≃ₗ[R] Pairs R} (hψ : ψ ∈ vecGroup R)

include hψ

/-- The inverse action on the vectors, as a linear map. -/
lemma exists_inv : ∃ k : R × Octonion R →ₗ[R] R × Octonion R,
    ∀ u w, ψ (act (v9 (k u)) w) = act (v9 u) (ψ w) := by
  obtain ⟨k, hk⟩ := exists_lift (f := act ∘ₗ v9) (act_injective.comp v9_injective)
    (ψ.symm.conj.toLinearMap ∘ₗ act ∘ₗ v9) (fun u ↦ by
      obtain ⟨v, hv⟩ := hψ.2.1 u
      refine ⟨v, LinearMap.ext fun w ↦ ?_⟩
      have := hv (ψ w)
      rw [ψ.symm_apply_apply] at this
      exact this.symm)
  refine ⟨k, fun u w ↦ ?_⟩
  have : act (v9 (k u)) w = ψ.symm (act (v9 u) (ψ w)) := LinearMap.congr_fun (hk u) w
  rw [this, ψ.apply_symm_apply]

/-- The image of the idempotent `(1, 0, 0)`. -/
lemma exists_conj_e : ∃ u, ∀ w, ψ (act (1, 0, 0) w) = act u (ψ w) := by
  obtain ⟨k, hk⟩ := exists_inv hψ
  obtain ⟨y, hy⟩ := exists_normB (LinearMap.fst R R (Octonion R) ∘ₗ k ∘ₗ LinearMap.inr R R _)
  let r : R := (ψ.symm (act (1, 0, 0) (ψ (1, 0)))).1.a
  have hr : (k (1, 0)).1 = -1 - 2 * r := by
    have h₁ : act (v9 (k (1, 0))) ((1, 0) : Pairs R) =
        (2 : R) • ψ.symm (act (1, 0, 0) (ψ (1, 0))) + (1, 0) := by
      have e : act (v9 (1, 0)) (ψ (1, 0)) = (2 : R) • act (1, 0, 0) (ψ (1, 0)) + ψ (1, 0) := by
        rw [act_h, act_apply]
        refine Prod.ext ?_ ?_
        · simp only [zero_mul, map_zero, one_smul, zero_sub, Prod.fst_add, Prod.smul_fst]
          module
        · simp
      rw [← ψ.symm_apply_apply (act (v9 (k (1, 0))) (1, 0)), hk, e, map_add, map_smul,
        ψ.symm_apply_apply]
    have h₂ := congrArg (fun w : Pairs R ↦ w.1.a) h₁
    have h₃ : (act (v9 (k (1, 0))) ((1, 0) : Pairs R)).1.a = -(k (1, 0)).1 := by
      rw [act_apply, v9_apply]
      simp
    have h₄ : ((2 : R) • ψ.symm (act (1, 0, 0) (ψ (1, 0))) + (1, 0)).1.a = 2 * r + 1 := by
      simp [r]
    change (act (v9 (k (1, 0))) ((1, 0) : Pairs R)).1.a = _ at h₂
    rw [h₃, h₄] at h₂
    linear_combination -h₂
  have hu (u : R × Octonion R) : (k u).1 = u.1 * (-1 - 2 * r) + normB u.2 y := by
    have e : u = u.1 • ((1, 0) : R × Octonion R) + (0, u.2) := Prod.ext (by simp) (by simp)
    conv_lhs => rw [e, map_add, map_smul]
    change u.1 * (k (1, 0)).1 + (k (0, u.2)).1 = _
    rw [hr]
    exact congrArg _ (hy u.2)
  let c₀ : Vec10 R := (-r, 1 + r, y)
  have a₁ (u) (w) : act (v9 u) (ψ (act (1, 0, 0) (ψ.symm w))) +
      ψ (act (1, 0, 0) (ψ.symm (act (v9 u) w))) = -act (v9 u) w + (k u).1 • w := by
    have h₁ : ψ.symm (act (v9 u) w) = act (v9 (k u)) (ψ.symm w) := by
      rw [ψ.symm_apply_eq, hk, ψ.apply_symm_apply]
    rw [h₁, ← hk, ← map_add, act_anticomm, map_add, map_neg, map_smul, map_smul, hk,
      ψ.apply_symm_apply, normB_zero, add_zero, sub_zero, mul_one, add_zero, one_smul]
  have a₂ (u) (w) : act (v9 u) (act c₀ w) + act c₀ (act (v9 u) w) =
      -act (v9 u) w + (k u).1 • w := by
    rw [act_anticomm, hu, show c₀.1 + c₀.2.1 = 1 by simp [c₀],
      show c₀.1 - c₀.2.1 = -1 - 2 * r by simp only [c₀]; ring, one_smul]
  obtain ⟨c, hc, h⟩ := exists_scalar (f := ψ.conj (act (1, 0, 0)) - act c₀) fun u w ↦ by
    change act (v9 u) (ψ (act (1, 0, 0) (ψ.symm w)) - act c₀ w) +
      (ψ (act (1, 0, 0) (ψ.symm (act (v9 u) w))) - act c₀ (act (v9 u) w)) = 0
    rw [map_sub, sub_add_sub_comm, a₁, a₂, sub_self]
  refine ⟨c₀ - (c, c, 0), fun w ↦ ?_⟩
  have h' : ψ (act (1, 0, 0) (ψ.symm (ψ w))) - act c₀ (ψ w) = c • ψ w := h (ψ w)
  rw [ψ.symm_apply_apply] at h'
  rw [map_sub, LinearMap.sub_apply, act_one, sub_neg_eq_add, ← h', add_sub_cancel]

/-- *The ten-dimensional space is normalized too.* -/
lemma exists_conj (v : Vec10 R) : ∃ u, ∀ w, ψ (act v w) = act u (ψ w) := by
  obtain ⟨u₀, h₀⟩ := exists_conj_e hψ
  obtain ⟨u₁, h₁⟩ := hψ.1 (-v.2.1, v.2.2)
  refine ⟨v9 u₁ + trV v • u₀, fun w ↦ ?_⟩
  have e : v = v9 (-v.2.1, v.2.2) + trV v • ((1, 0, 0) : Vec10 R) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change v.1 = -v.2.1 + (v.1 + v.2.1) * 1
      ring
    · change v.2.1 = - -v.2.1 + (v.1 + v.2.1) * 0
      ring
    · change v.2.2 = v.2.2 + trV v • 0
      rw [smul_zero, add_zero]
  conv_lhs => rw [e]
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, h₁, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, map_smul, h₀]

/-- The action on the matrices polar to the point, as a linear map. -/
lemma exists_phi : ∃ φ : Vec10 R →ₗ[R] Vec10 R, ∀ v w, ψ (act v w) = act (φ v) (ψ w) := by
  obtain ⟨φ, h⟩ := exists_lift act_injective (ψ.conj.toLinearMap ∘ₗ act) fun v ↦ by
    obtain ⟨u, hu⟩ := exists_conj hψ v
    refine ⟨u, LinearMap.ext fun w ↦ ?_⟩
    have := hu (ψ.symm w)
    rw [ψ.apply_symm_apply] at this
    exact this.symm
  refine ⟨φ, fun v w ↦ ?_⟩
  rw [h]
  change _ = ψ (act v (ψ.symm (ψ w)))
  rw [ψ.symm_apply_apply]

end Conj

/-! ## What is preserved -/

lemma U_sub (v : R × Octonion R) (s t : Vec10 R) : U v (s - t) = U v s - U v t := by
  have h : normB v.2 (s.2.2 - t.2.2) = normB v.2 s.2.2 - normB v.2 t.2.2 := by
    have := normB_add (s.2.2 - t.2.2) t.2.2 v.2
    rw [sub_add_cancel] at this
    rw [normB_comm v.2, normB_comm v.2, normB_comm v.2, this]
    ring
  simp only [U, Prod.fst_sub, Prod.snd_sub, h]
  module

/-- *A matrix polar to the point that is annihilated by the polarization of `U` vanishes.* -/
lemma eq_zero_of_U {δ : Vec10 R} (h : ∀ u t : R × Octonion R, U (u + t) δ = U u δ + U t δ) :
    δ = 0 := by
  have h₁ := h (0, ⟨1, 0, 0, 0⟩) (0, ⟨0, 1, 0, 0⟩)
  have h₂ := h (0, ⟨0, 0, ![1, 0, 0], 0⟩) (0, ⟨0, 0, 0, ![1, 0, 0]⟩)
  have e₀ := congrArg (fun x : Vec10 R ↦ x.1) h₁
  have e₁ := congrArg (fun x : Vec10 R ↦ x.2.1) h₁
  have e₂ (j) := congrArg (fun x : Vec10 R ↦ x.2.2.v j) h₁
  have e₃ (j) := congrArg (fun x : Vec10 R ↦ x.2.2.w j) h₁
  have e₄ := congrArg (fun x : Vec10 R ↦ x.2.2.a) h₂
  have e₅ := congrArg (fun x : Vec10 R ↦ x.2.2.b) h₂
  simp [U, v9_apply, normB, Octonion.norm_def] at e₀ e₁ e₂ e₃ e₄ e₅
  exact Prod.ext e₁ (Prod.ext e₀ (oct_ext e₄ e₅ e₂ e₃))

/-- The invariant pairing of the matrices polar to the point. -/
def pairV (v s : Vec10 R) : R := v.1 * s.1 + v.2.1 * s.2.1 + normB v.2.2 s.2.2

lemma pairV_ext {s t : Vec10 R} (h : ∀ v, pairV v s = pairV v t) : s = t := by
  refine Prod.ext ?_ (Prod.ext ?_ (normB_ext fun z ↦ ?_))
  · simpa [pairV, normB] using h (1, 0, 0)
  · simpa [pairV, normB] using h (0, 1, 0)
  · simpa [pairV, normB_comm z] using h (0, 0, z)

lemma pairV_eq (v s : Vec10 R) :
    pairV v s = trV v * trV s - (detV (v + s) - detV v - detV s) := by
  rw [detV_add, pairV, trV, trV]
  ring

section Phi

variable {ψ : Pairs R ≃ₗ[R] Pairs R} (hψ : ψ ∈ vecGroup R) {φ : Vec10 R →ₗ[R] Vec10 R}
  (hφ : ∀ v w, ψ (act v w) = act (φ v) (ψ w))

include hφ

lemma phi_one : φ (1, 1, 0) = (1, 1, 0) := act_injective (LinearMap.ext fun w ↦ by
  have := hφ (1, 1, 0) (ψ.symm w)
  rw [act_one, one_smul, map_neg, ψ.apply_symm_apply] at this
  rw [← this, act_one, one_smul])

lemma phi_U (v v' : R × Octonion R) (h : φ (v9 v) = v9 v') (u : Vec10 R) :
    φ (U v u) = U v' (φ u) := act_injective (LinearMap.ext fun w ↦ by
  rw [← ψ.apply_symm_apply w, ← hφ, ← act_U, ← act_U, hφ, hφ, hφ, h])

include hψ

lemma phi_inv (u : R × Octonion R) : ∃ v, φ (v9 v) = v9 u := by
  obtain ⟨k, hk⟩ := exists_inv hψ
  refine ⟨k u, act_injective (LinearMap.ext fun w ↦ ?_)⟩
  rw [← ψ.apply_symm_apply w, ← hφ, hk]

lemma phi_trV (v : Vec10 R) : trV (φ v) = trV v := by
  obtain ⟨u, hu⟩ := phi_inv hψ hφ (0, 1)
  have h₁ := congrArg ψ (act_anticomm u v (ψ.symm (0, 1)))
  rw [map_add, hφ, hφ, hφ, hφ, map_add, map_neg, map_smul, map_smul, hφ, hu, act_anticomm,
    ψ.apply_symm_apply] at h₁
  have h₂ := congrArg (fun w : Pairs R ↦ w.1.a) h₁
  have h₃ : -trV (φ v) = -trV v := by simpa [act_v9_zero, trV, add_comm] using h₂
  exact neg_injective h₃

lemma phi_detV (v : Vec10 R) : detV (φ v) = detV v := by
  have h₁ := congrArg ψ (act_act v (ψ.symm (1, 0)))
  have t := phi_trV hψ hφ v
  rw [hφ, hφ, map_sub, map_neg, map_smul, map_smul, hφ, act_act, ψ.apply_symm_apply] at h₁
  change -(trV (φ v) • _) - detV (φ v) • _ = -(trV v • _) - detV v • _ at h₁
  rw [t, sub_right_inj] at h₁
  simpa using congrArg (fun w : Pairs R ↦ w.1.a) h₁

lemma phi_adjV (v : Vec10 R) : φ (adjV v) = adjV (φ v) := by
  rw [adjV_eq, adjV_eq, map_sub, map_smul, phi_one hφ, phi_trV hψ hφ]

lemma phi_pairV (v s : Vec10 R) : pairV (φ v) (φ s) = pairV v s := by
  rw [pairV_eq, pairV_eq, ← map_add, phi_trV hψ hφ, phi_trV hψ hφ, phi_detV hψ hφ, phi_detV hψ hφ,
    phi_detV hψ hφ]

lemma phi_v9 (u : R × Octonion R) : ∃ v, φ (v9 u) = v9 v :=
  ⟨_, (eq_v9 ((phi_trV hψ hφ (v9 u)).trans (add_neg_cancel u.1))).symm⟩

lemma phi_surjective : Function.Surjective φ := fun v ↦ by
  have hi := (vecGroup R).inv_mem hψ
  obtain ⟨u, hu⟩ := exists_conj hi v
  refine ⟨u, act_injective (LinearMap.ext fun w ↦ ?_)⟩
  have h : ψ.symm (act v w) = act u (ψ.symm w) := hu w
  rw [← ψ.apply_symm_apply w, ← hφ, ← h, ψ.apply_symm_apply, ψ.apply_symm_apply]

lemma phi_sq₂ (w w' : Pairs R) : φ (sq₂ w w') = sq₂ (ψ w) (ψ w') := by
  refine pairV_ext fun v' ↦ ?_
  obtain ⟨v, rfl⟩ := phi_surjective hψ hφ v'
  rw [phi_pairV hψ hφ]
  refine (nB_act_sq₂ v w w').symm.trans (Eq.trans ?_ (nB_act_sq₂ (φ v) (ψ w) (ψ w')))
  rw [← hφ, hψ.2.2]

/-- *The adjoint of a pair is preserved*, not only its polarization. -/
lemma sq_conj (w : Pairs R) : sq (ψ w) = φ (sq w) := by
  let D (w : Pairs R) : Vec10 R := sq (ψ w) - φ (sq w)
  have D_add (w w') : D (w + w') = D w + D w' := by
    change sq (ψ (w + w')) - φ (sq (w + w')) = sq (ψ w) - φ (sq w) + (sq (ψ w') - φ (sq w'))
    rw [map_add, sq_add, sq_add, map_add, map_add, phi_sq₂ hψ hφ]
    abel
  have D_act (v v' : R × Octonion R) (h : φ (v9 v) = v9 v') (w) :
      D (act (v9 v) w) = U v' (D w) := by
    change sq (ψ (act (v9 v) w)) - φ (sq (act (v9 v) w)) = U v' (sq (ψ w) - φ (sq w))
    rw [hφ, h, sq_act, sq_act, phi_U hφ v v' h, U_sub]
  refine sub_eq_zero.1 (eq_zero_of_U (δ := D w) fun u' t' ↦ ?_)
  obtain ⟨u, hu⟩ := phi_inv hψ hφ u'
  obtain ⟨t, ht⟩ := phi_inv hψ hφ t'
  rw [← D_act _ _ (by rw [map_add, map_add, hu, ht, map_add] : φ (v9 (u + t)) = v9 (u' + t')),
    map_add, map_add, LinearMap.add_apply, D_add, D_act _ _ hu, D_act _ _ ht]

end Phi

/-! ## The isomorphism -/

/-- The linear map of the Albert algebra with given parts. -/
def glue (φ : Vec10 R →ₗ[R] Vec10 R) (ψ : Pairs R →ₗ[R] Pairs R) :
    AlbertAlgebra R →ₗ[R] AlbertAlgebra R where
  toFun A := join (A.diag 1) (φ (partV A)) (ψ (partW A))
  map_add' A B := by
    rw [join_add, ← map_add, ← map_add]
    rfl
  map_smul' c A := by
    rw [RingHom.id_apply, join_smul, ← map_smul, ← map_smul]
    rfl

lemma glue_join (φ : Vec10 R →ₗ[R] Vec10 R) (ψ : Pairs R →ₗ[R] Pairs R) (t v w) :
    glue φ ψ (join t v w) = join t (φ v) (ψ w) := rfl

lemma resE_surjective : Function.Surjective (resE (R := R)) := by
  rintro ⟨ψ, hψ⟩
  obtain ⟨φ, hφ⟩ := exists_phi hψ
  have hi := (vecGroup R).inv_mem hψ
  obtain ⟨χ, hχ⟩ := exists_phi hi
  have i₁ (v) : φ (χ v) = v := act_injective (LinearMap.ext fun w ↦ by
    have h : ψ.symm (act v w) = act (χ v) (ψ.symm w) := hχ v w
    rw [← ψ.apply_symm_apply w, ← hφ, ← h, ψ.apply_symm_apply, ψ.apply_symm_apply])
  have i₂ (v) : χ (φ v) = v := act_injective (LinearMap.ext fun w ↦ by
    have h : ψ.symm (act (φ v) (ψ w)) = act (χ (φ v)) (ψ.symm (ψ w)) := hχ _ _
    rw [ψ.symm_apply_apply, ← hφ, ψ.symm_apply_apply] at h
    exact h.symm)
  let g : F4 R := F4.mk' (glue φ ψ.toLinearMap) (glue χ ψ.symm.toLinearMap)
    (fun A ↦ by
      rw [← join_parts A, glue_join, glue_join, i₁]
      exact congrArg _ (ψ.apply_symm_apply _))
    (fun A ↦ by
      rw [← join_parts A, glue_join, glue_join, i₂]
      exact congrArg _ (ψ.symm_apply_apply _))
    (by rw [one_eq, glue_join, phi_one hφ, map_zero])
    (fun A ↦ by
      rw [← join_parts A, sharp_join, glue_join, glue_join, sharp_join, map_add, map_smul,
        phi_adjV hψ hφ, phi_detV hψ hφ, ← sq_conj hψ hφ]
      exact congrArg _ (hφ _ _))
  have hE : g ∈ stabE R := by
    change glue φ ψ.toLinearMap (pointE R) = pointE R
    rw [pointE_eq, glue_join, map_zero, map_zero]
  exact ⟨⟨g, hE⟩, Subtype.ext (LinearEquiv.ext fun _ ↦ rfl)⟩

lemma resE_bijective : Function.Bijective (resE (R := R)) := ⟨resE_injective, resE_surjective⟩

variable (R) in
/-- *The stabilizer of the base point of the plane is the group of the isometries of the pairs that
normalize the vectors.* -/
noncomputable def stabEquiv : stabE R ≃* vecGroup R := MulEquiv.ofBijective resE resE_bijective

lemma stabEquiv_apply (g : stabE R) (w : Pairs R) :
    (stabEquiv R g).1 w = partW (g.1.1 (join 0 0 w)) := rfl

end AtlasOfSpheres.OP2
