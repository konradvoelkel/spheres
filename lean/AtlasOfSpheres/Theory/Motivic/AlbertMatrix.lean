import AtlasOfSpheres.Theory.Motivic.AlbertTransitive
import AtlasOfSpheres.Theory.Motivic.SparseMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The automorphisms of the split Albert algebra as matrices

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

## Main definitions and results

* `crd`: the 27 coordinates, numbered by `Fin 27`.
* `Φ : F4 A →* GL (Fin 27) A`: the matrix of an automorphism. It is injective (`Φ_injective`) and
  natural in the ring (`Φ_map`).
* `mem_range_Φ_iff`: an invertible matrix is the matrix of an automorphism exactly if it preserves
  the unit and the adjoint.
* `mem_range_of_map`: this is detected by injective ring homomorphisms.
* `gBlock`: an automorphism from three linear maps of the octonions that satisfy the principle of
  triality.

## Generality

Every commutative ring.

## References

None was read for this file.
-/

universe u

namespace AtlasOfSpheres.OP2.RootGroup

open TauCeti Matrix AtlasOfSpheres.Sparse

noncomputable section

section Coordinates

variable {A : Type*} [CommRing A] {B : Type*} [CommRing B]

/-- The numbering of the coordinates. -/
def idx : Fin 3 ⊕ Fin 3 × Fin 8 ≃ Fin 27 :=
  ((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv

variable (A) in
/-- The 27 coordinates. -/
def crd : AlbertAlgebra A ≃ₗ[A] (Fin 27 → A) :=
  (crdEquiv A).trans (LinearEquiv.funCongrLeft A A idx.symm)

lemma crd_apply (x : AlbertAlgebra A) (k : Fin 27) : crd A x k = crdEquiv A x (idx.symm k) := rfl

lemma crd_map (f : A →+* B) (x : AlbertAlgebra A) : crd B (OP2.map f x) = f ∘ crd A x :=
  funext fun k ↦ crdEquiv_map f x (idx.symm k)

/-- The matrix of a linear map. -/
def mat (g : AlbertAlgebra A →ₗ[A] AlbertAlgebra A) : Matrix (Fin 27) (Fin 27) A :=
  LinearMap.toMatrix' ((crd A).toLinearMap ∘ₗ g ∘ₗ (crd A).symm.toLinearMap)

lemma mat_mulVec (g : AlbertAlgebra A →ₗ[A] AlbertAlgebra A) (x : AlbertAlgebra A) :
    mat g *ᵥ crd A x = crd A (g x) := by
  rw [mat, ← mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
  exact congrArg (fun y ↦ crd A (g y)) ((crd A).symm_apply_apply x)

lemma matrix_ext {M N : Matrix (Fin 27) (Fin 27) A}
    (h : ∀ x : AlbertAlgebra A, M *ᵥ crd A x = N *ᵥ crd A x) : M = N := by
  refine mulVecLin_injective (LinearMap.ext fun v ↦ ?_)
  have := h ((crd A).symm v)
  rwa [LinearEquiv.apply_symm_apply] at this

lemma mat_mul (g h : AlbertAlgebra A →ₗ[A] AlbertAlgebra A) : mat g * mat h = mat (g ∘ₗ h) :=
  matrix_ext fun x ↦ by
    rw [← mulVec_mulVec, mat_mulVec, mat_mulVec, mat_mulVec]
    rfl

lemma mat_id : mat (LinearMap.id : AlbertAlgebra A →ₗ[A] AlbertAlgebra A) = 1 :=
  matrix_ext fun x ↦ by rw [mat_mulVec, one_mulVec]; rfl

/-- The matrix of an automorphism. -/
def Φ : F4 A →* GL (Fin 27) A where
  toFun g := ⟨mat g.1.toLinearMap, mat g⁻¹.1.toLinearMap,
    by rw [mat_mul, ← mat_id]; exact congrArg mat (LinearMap.ext g.1.apply_symm_apply),
    by rw [mat_mul, ← mat_id]; exact congrArg mat (LinearMap.ext g.1.symm_apply_apply)⟩
  map_one' := Units.ext mat_id
  map_mul' g h := Units.ext (mat_mul g.1.toLinearMap h.1.toLinearMap).symm

lemma Φ_mulVec (g : F4 A) (x : AlbertAlgebra A) : (Φ g).1 *ᵥ crd A x = crd A (g.1 x) :=
  mat_mulVec _ x

lemma Φ_eq {g : F4 A} {M : GL (Fin 27) A} (h : ∀ x, M.1 *ᵥ crd A x = crd A (g.1 x)) : Φ g = M :=
  Units.ext (matrix_ext fun x ↦ (Φ_mulVec g x).trans (h x).symm)

lemma Φ_injective : Function.Injective (Φ (A := A)) := by
  intro g h e
  refine Subtype.ext (LinearEquiv.ext fun x ↦ (crd A).injective ?_)
  rw [← Φ_mulVec, e, Φ_mulVec]

lemma map_mulVec_comp (f : A →+* B) (M : Matrix (Fin 27) (Fin 27) A) (v : Fin 27 → A) :
    M.map f *ᵥ (f ∘ v) = f ∘ (M *ᵥ v) :=
  funext fun i ↦ (RingHom.map_mulVec f M v i).symm

/-- The matrix is natural in the ring. -/
lemma Φ_map (f : A →+* B) (g : F4 A) : Φ (F4.map f g) = GeneralLinearGroup.map f (Φ g) := by
  refine Units.ext (mulVecLin_injective (LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring ?_))
  let x := (crd A).symm (Pi.single j 1)
  have e : (Pi.single j 1 : Fin 27 → B) = crd B (OP2.map f x) := by
    rw [crd_map, LinearEquiv.apply_symm_apply]
    funext k
    rw [Function.comp_apply, Pi.single_apply, Pi.single_apply]
    split_ifs
    · exact (map_one f).symm
    · exact (map_zero f).symm
  change (Φ (F4.map f g)).1 *ᵥ Pi.single j 1 = ((Φ g).1.map f) *ᵥ Pi.single j 1
  rw [e, Φ_mulVec, F4.map_apply, crd_map, crd_map, map_mulVec_comp, Φ_mulVec]

/-- The linear map of a matrix. -/
def act (M : Matrix (Fin 27) (Fin 27) A) : AlbertAlgebra A →ₗ[A] AlbertAlgebra A :=
  (crd A).symm.toLinearMap ∘ₗ M.mulVecLin ∘ₗ (crd A).toLinearMap

lemma crd_act (M : Matrix (Fin 27) (Fin 27) A) (x) : crd A (act M x) = M *ᵥ crd A x :=
  (crd A).apply_symm_apply _

lemma act_act (M N : Matrix (Fin 27) (Fin 27) A) (x) : act M (act N x) = act (M * N) x :=
  (crd A).injective (by rw [crd_act, crd_act, crd_act, mulVec_mulVec])

lemma act_one (x : AlbertAlgebra A) : act 1 x = x :=
  (crd A).injective (by rw [crd_act, one_mulVec])

lemma mem_range_Φ_iff {M : GL (Fin 27) A} : M ∈ (Φ (A := A)).range ↔
    act M.1 1 = 1 ∧ ∀ x, act M.1 (sharp x) = sharp (act M.1 x) := by
  constructor
  · rintro ⟨g, rfl⟩
    have h (x) : act (Φ g).1 x = g.1 x := (crd A).injective (by rw [crd_act, Φ_mulVec])
    exact ⟨(h 1).trans g.2.1, fun x ↦ by rw [h, h, g.2.2]⟩
  · rintro ⟨h1, hs⟩
    refine ⟨F4.mk' (act M.1) (act M⁻¹.1) (fun x ↦ ?_) (fun x ↦ ?_) h1 hs, Φ_eq fun x ↦ ?_⟩
    · rw [act_act, ← Units.val_mul, mul_inv_cancel]
      exact act_one x
    · rw [act_act, ← Units.val_mul, inv_mul_cancel]
      exact act_one x
    · exact (crd_act M.1 x).symm

lemma act_map (f : A →+* B) (M : Matrix (Fin 27) (Fin 27) A) (x) :
    act (M.map f) (OP2.map f x) = OP2.map f (act M x) :=
  (crd B).injective (by rw [crd_act, crd_map, crd_map, crd_act, map_mulVec_comp])

/-- To be an automorphism is detected by injective ring homomorphisms. -/
lemma mem_range_of_map {f : A →+* B} (hf : Function.Injective f) {M : GL (Fin 27) A}
    (h : GeneralLinearGroup.map f M ∈ (Φ (A := B)).range) : M ∈ (Φ (A := A)).range := by
  have hi : Function.Injective (OP2.map (R := A) f) := fun x y e ↦ (crd A).injective (funext fun k ↦
    hf (by
      have := congrFun (congrArg (crd B) e) k
      rwa [crd_map, crd_map] at this))
  obtain ⟨h1, hs⟩ := mem_range_Φ_iff.1 h
  refine mem_range_Φ_iff.2 ⟨hi ?_, fun x ↦ hi ?_⟩
  · rw [← act_map, map_one']
    exact h1
  · rw [← act_map, map_sharp, map_sharp, ← act_map]
    exact hs _

/-- The value of a list of entries on a vector. -/
def app (l : SL 27) (v : Fin 27 → A) (k : Fin 27) : A :=
  ((l.filter fun e ↦ e.1 = k).map fun e ↦ (e.2.2 : A) * v e.2.1).sum

lemma toMat_mulVec (l : SL 27) (v : Fin 27 → A) (k : Fin 27) :
    ((toMat l).map (Int.cast : ℤ → A) *ᵥ v) k = app l v k := by
  induction l with
  | nil =>
    rw [toMat_nil, Matrix.map_zero _ Int.cast_zero, zero_mulVec]
    rfl
  | cons e l ih =>
    have h : (toMat (e :: l)).map (Int.cast : ℤ → A) =
        single e.1 e.2.1 (e.2.2 : A) + (toMat l).map (Int.cast : ℤ → A) := by
      rw [toMat_cons]
      ext a b
      simp only [map_apply, Matrix.add_apply, single_apply, Int.cast_add, Int.cast_ite,
        Int.cast_zero]
    rw [h, add_mulVec, Pi.add_apply, ih, single_mulVec, app, app, List.filter_cons]
    by_cases k' : e.1 = k
    · subst k'
      simp
    · simp [k', Function.update_of_ne (Ne.symm k')]

end Coordinates

/-! ## Automorphisms by triality -/

section Block

variable {R : Type*} [CommRing R]

/-- Three linear maps of the octonions, applied to the three entries. -/
def block (t : Fin 3 → Octonion R →ₗ[R] Octonion R) : AlbertAlgebra R →ₗ[R] AlbertAlgebra R where
  toFun x := ⟨x.diag, fun i ↦ t i (x.offDiag i)⟩
  map_add' _ _ := AlbertAlgebra.ext rfl (funext fun i ↦ map_add (t i) _ _)
  map_smul' _ _ := AlbertAlgebra.ext rfl (funext fun i ↦ map_smul (t i) _ _)

/-- Three linear maps that preserve the norm and satisfy the principle of triality give an
automorphism. -/
def gBlock (t t' : Fin 3 → Octonion R →ₗ[R] Octonion R) (h : ∀ i x, t i (t' i x) = x)
    (h' : ∀ i x, t' i (t i x) = x) (hn : ∀ i x, Octonion.norm (t i x) = Octonion.norm x)
    (hm : ∀ i x y, Octonion.conj (t (i + 1) x * t (i + 2) y) = t i (Octonion.conj (x * y))) :
    F4 R :=
  F4.mk' (block t) (block t') (fun _ ↦ AlbertAlgebra.ext rfl (funext fun i ↦ h i _))
    (fun _ ↦ AlbertAlgebra.ext rfl (funext fun i ↦ h' i _))
    (AlbertAlgebra.ext rfl (funext fun i ↦ map_zero (t i)))
    (fun _ ↦ AlbertAlgebra.ext (funext fun i ↦ congrArg (_ - ·) (hn i _).symm)
      (funext fun i ↦ (map_sub (t i) _ _).trans
        (congrArg₂ (· - ·) (hm i _ _).symm (map_smul (t i) _ _))))

end Block

end

end AtlasOfSpheres.OP2.RootGroup
