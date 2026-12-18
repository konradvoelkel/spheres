import AtlasOfSpheres.Theory.Groups.ClassicalGroups
import AtlasOfSpheres.TauCeti
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph

/-!
# The evaluation maps from the classical groups to the spheres

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data.

A matrix `A` of `SO(n)`, `SU(n)` or `Sp(n)` sends the first basis vector `e₀` to its first column
`A e₀`, a unit vector of `Kⁿ` for `K = ℝ, ℂ, ℍ`. In real coordinates this is a map to the unit
sphere `S^{kn-1}`, with `k = 1, 2, 4` the real dimension of `K` (in the Lean statements `d` is the
dimension `kn - 1` of the sphere), whose fibre over `e₀` is the group for `n - 1`, embedded by
`B ↦ diag(1, B)` (SPEC §13.34, the maps `eval_so`, `eval_su`, `eval_sp`). The coordinates are
ordered so that the coordinate `1` of the first entry comes last: the identity matrix goes to the
base point of the sphere.

## Main definitions

* `realCoords c h`, `sphereCoords c h`: `Kⁿ ≃ ℝ^{nk}` and the homeomorphism of the unit spheres,
  from an isometry `c : K ≃ ℝᵏ`.
* `unitaryEvalMap c hn h`, `specialUnitaryEvalMap c hn h`: the first column `U(n) → S^{nk-1}` and
  `SU(n) → S^{nk-1}` over `K`.
* `evalSOMap`, `evalSUMap`, `evalSpMap` and `evalSO`, `evalSU`, `evalSp`: these for `ℝ`, `ℂ`, `ℍ`,
  and the homomorphisms they induce on homotopy groups.

## Main results

* `unitaryEvalMap_one`, `specialUnitaryEvalMap_one`: the identity matrix goes to the base point.
* `bijective_unitaryEvalMap_one`, `bijective_specialUnitaryEvalMap_two`: `U(1) → S^{k-1}` and
  `SU(2) → S^{2k-1}` are bijective.

## Generality

The maps are defined once over a real normed division algebra `K` with an involution whose norm
form is the norm (`StarNormSqClass K`), for the unitary group, and for the special unitary group if
`K` is commutative; see `ClassicalGroups.lean`. They are
`TauCeti.unitaryFirstColumn` and `TauCeti.specialUnitaryFirstColumn` followed by the real
coordinates, for a matrix size `n ≥ 1` that need not be written as a successor.

## References

* M. Mimura, H. Toda, *Topology of Lie groups, I and II*, AMS 1991, Ch. IV, (6.11) and (6.12)
  (p. 216): the bundles `G(n) → G(n + 1) → S^{k(n+1)-1}` for `k = 1, 2, 4`.
  Read for the atlas (`docs/VERIFICATION.md`), not again for this file.
-/

namespace AtlasOfSpheres

open scoped Quaternion
open Metric

/-! ## Real coordinates -/

section Coordinates

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] {n k d : ℕ}

/-- `Kⁿ ≃ ℝ^{nk}` from an isometry `K ≃ ℝᵏ`: the coordinates of one entry after those of another,
the first entry of `Kⁿ` last. -/
noncomputable def realCoords (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) (h : n * k = d + 1) :
    PiLp 2 (fun _ : Fin n ↦ K) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  (LinearIsometryEquiv.piLpCongrRight 2 fun _ ↦ c).trans <|
    (LinearIsometryEquiv.piLpCurry ℝ 2 fun (_ : Fin n) (_ : Fin k) ↦ ℝ).symm.trans <|
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        ((Equiv.sigmaEquivProd _ _).trans ((Equiv.prodCongr Fin.revPerm (Equiv.refl _)).trans
          (finProdFinEquiv.trans (finCongr h))))

/-- The coordinate `j` of the entry `i` of `x` is the coordinate `(n - 1 - i, j)` of
`realCoords c h x`. -/
lemma realCoords_apply (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) (h : n * k = d + 1)
    (x : PiLp 2 fun _ : Fin n ↦ K) (i : Fin n) (j : Fin k) :
    realCoords c h x (finCongr h (finProdFinEquiv (Fin.rev i, j))) = c (x i) j := by
  simp [realCoords, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    Sigma.uncurry]

/-- The first basis vector of `Kⁿ`, with the entry `e`, goes to the last basis vector of `ℝ^{nk}`,
if `e` goes to the last basis vector of `ℝᵏ`. -/
lemma realCoords_single {k' : ℕ} (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k' + 1))) {e : K}
    (hc : c e = EuclideanSpace.single (Fin.last k') 1) (hn : 0 < n) (h : n * (k' + 1) = d + 1) :
    realCoords c h (WithLp.toLp 2 (Pi.single ⟨0, hn⟩ e)) =
      EuclideanSpace.single (Fin.last d) 1 := by
  ext m
  obtain ⟨⟨i, j⟩, rfl⟩ := ((Equiv.prodCongr Fin.revPerm (Equiv.refl _)).trans
    (finProdFinEquiv.trans (finCongr h))).surjective m
  have hl : Fin.last d = finCongr h (finProdFinEquiv (Fin.rev ⟨0, hn⟩, Fin.last k')) := by
    ext
    have : (k' + 1) * n = (k' + 1) * (n - 1) + (k' + 1) := by
      rw [← Nat.mul_succ]; congr 1; omega
    simp only [Fin.val_last, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val, Fin.val_rev,
      Nat.zero_add]
    rw [Nat.mul_comm] at h
    omega
  change realCoords c h _ (finCongr h (finProdFinEquiv (Fin.rev i, j))) = _
  rw [realCoords_apply, hl]
  simp only [PiLp.single_apply]
  by_cases hi : i = ⟨0, hn⟩
  · subst hi
    simp [hc, PiLp.single_apply]
  · simp [hi]

/-- The unit sphere of `Kⁿ` is the sphere `S^d`, `d + 1 = n k`, in the real coordinates. -/
noncomputable def sphereCoords (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) (h : n * k = d + 1) :
    sphere (0 : PiLp 2 fun _ : Fin n ↦ K) 1 ≃ₜ Sphere d :=
  (realCoords c h).toHomeomorph.subtype fun x ↦ by simp

/-- On the sphere the homeomorphism is `realCoords c h`. -/
@[simp]
lemma coe_sphereCoords_apply (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) (h : n * k = d + 1)
    (x : sphere (0 : PiLp 2 fun _ : Fin n ↦ K) 1) :
    (sphereCoords c h x : EuclideanSpace ℝ (Fin (d + 1))) = realCoords c h x :=
  rfl

end Coordinates

/-- `ℝ ≃ ℝ¹`. -/
noncomputable def coordsReal : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

/-- `ℂ ≃ ℝ²`, the imaginary part first. -/
noncomputable def coordsComplex : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Complex.orthonormalBasisOneI.reindex (Equiv.swap 0 1)).repr

/-- `ℍ ≃ ℝ⁴`, the real part last. -/
noncomputable def coordsQuaternion : ℍ[ℝ] ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  Quaternion.linearIsometryEquivTuple.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 3))

/-- `1` is the last, and only, coordinate of `ℝ`. -/
lemma coordsReal_one : coordsReal 1 = EuclideanSpace.single (Fin.last 0) 1 := by
  ext i; fin_cases i
  have h : (1 : ℝ) = OrthonormalBasis.singleton (Fin 1) ℝ 0 := by simp
  change ((OrthonormalBasis.singleton (Fin 1) ℝ).repr 1).ofLp 0 = _
  conv_lhs => rw [h, OrthonormalBasis.repr_self]
  simp

/-- `1` is the last coordinate of `ℂ`. -/
lemma coordsComplex_one : coordsComplex 1 = EuclideanSpace.single (Fin.last 1) 1 := by
  ext i
  fin_cases i <;> simp [coordsComplex, Complex.orthonormalBasisOneI, Equiv.swap_apply_def]

/-- `1` is the last coordinate of `ℍ`. -/
lemma coordsQuaternion_one : coordsQuaternion 1 = EuclideanSpace.single (Fin.last 3) 1 := by
  ext i
  fin_cases i <;>
    simp [coordsQuaternion, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      Equiv.swap_apply_def]

/-! ## The first column over `K` -/

section Unitary

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [NormedAlgebra ℝ K] [StarNormSqClass K]
  {n k d : ℕ}

/-- **The evaluation map `U(n) → S^{nk-1}` over `K`**, `A ↦ A e₀`: the first column of a unitary
matrix of size `n ≥ 1`, in the real coordinates. -/
noncomputable def unitaryEvalMap (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) (hn : 0 < n)
    (h : n * k = d + 1) : C(unitary (Matrix (Fin n) (Fin n) K), Sphere d) where
  toFun A := sphereCoords c h
    (TauCeti.unitarySphereHomeomorph A ⟨WithLp.toLp 2 (Pi.single ⟨0, hn⟩ 1), by simp⟩)
  continuous_toFun := (sphereCoords c h).continuous.comp
    (TauCeti.continuous_unitarySphereHomeomorph_apply _)

/-- For a matrix of size `n + 1`, the evaluation map is `TauCeti.unitaryFirstColumn` in the real
coordinates. -/
lemma unitaryEvalMap_succ_apply (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
    (h : (n + 1) * k = d + 1) (A : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) K)) :
    unitaryEvalMap c (Nat.succ_pos n) h A = sphereCoords c h (TauCeti.unitaryFirstColumn K n A) :=
  rfl

/-- The identity matrix goes to the base point, if `1` is the last coordinate of `K`. -/
lemma unitaryEvalMap_one {k' : ℕ} (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k' + 1)))
    (hc : c 1 = EuclideanSpace.single (Fin.last k') 1) (hn : 0 < n) (h : n * (k' + 1) = d + 1) :
    unitaryEvalMap c hn h 1 = Sphere.pt d := by
  apply Subtype.ext
  change realCoords c h (WithLp.toLp 2 ((1 : Matrix (Fin n) (Fin n) K).mulVec _)) = _
  rw [Matrix.one_mulVec, realCoords_single c hc hn h]
  exact (TauCeti.coe_sphereNorthPole d).symm

/-- **`U(1) → S^{k-1}` is bijective**: a unitary matrix of size `1` is a scalar of norm `1`. -/
theorem bijective_unitaryEvalMap_one (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
    (h : 1 * k = d + 1) : Function.Bijective (unitaryEvalMap (n := 1) c one_pos h) :=
  (sphereCoords c h).bijective.comp (TauCeti.bijective_unitaryFirstColumn_zero K)

end Unitary

section SpecialUnitary

variable {K : Type*} [NormedField K] [StarRing K] [NormedAlgebra ℝ K] [StarNormSqClass K]
  {n k d : ℕ}

/-- **The evaluation map `SU(n) → S^{nk-1}` over a commutative `K`**, `A ↦ A e₀`. -/
noncomputable def specialUnitaryEvalMap (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) (hn : 0 < n)
    (h : n * k = d + 1) : C(Matrix.specialUnitaryGroup (Fin n) K, Sphere d) :=
  (unitaryEvalMap c hn h).comp ⟨Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup,
    TauCeti.continuous_inclusion_specialUnitaryGroup⟩

/-- The identity matrix goes to the base point, if `1` is the last coordinate of `K`. -/
lemma specialUnitaryEvalMap_one {k' : ℕ} (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k' + 1)))
    (hc : c 1 = EuclideanSpace.single (Fin.last k') 1) (hn : 0 < n) (h : n * (k' + 1) = d + 1) :
    specialUnitaryEvalMap c hn h 1 = Sphere.pt d :=
  unitaryEvalMap_one c hc hn h

/-- **`SU(2) → S^{2k-1}` is bijective**: `SO(2) ≅ S¹` over `ℝ`, `SU(2) ≅ S³` over `ℂ`. -/
theorem bijective_specialUnitaryEvalMap_two (c : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
    (h : 2 * k = d + 1) : Function.Bijective (specialUnitaryEvalMap (n := 2) c two_pos h) :=
  (sphereCoords c h).bijective.comp (TauCeti.bijective_specialUnitaryFirstColumn_one K)

end SpecialUnitary

/-! ## The three maps -/

variable {n d : ℕ}

/-- `SO(n) → S^{n-1}`, `A ↦ A e₀` for the first basis vector `e₀`. -/
noncomputable def evalSOMap (hn : 0 < n) (h : n * 1 = d + 1) : C(SO n, Sphere d) :=
  specialUnitaryEvalMap coordsReal hn h

/-- `SU(n) → S^{2n-1}`, `A ↦ A e₀` for the first basis vector `e₀`. -/
noncomputable def evalSUMap (hn : 0 < n) (h : n * 2 = d + 1) : C(SU n, Sphere d) :=
  specialUnitaryEvalMap coordsComplex hn h

/-- `Sp(n) → S^{4n-1}`, `A ↦ A e₀` for the first basis vector `e₀`. -/
noncomputable def evalSpMap (hn : 0 < n) (h : n * 4 = d + 1) : C(CompactSp n, Sphere d) :=
  unitaryEvalMap coordsQuaternion hn h

/-- The identity matrix of `SO(n)` goes to the base point. -/
lemma evalSOMap_one (hn : 0 < n) (h : n * 1 = d + 1) : evalSOMap hn h 1 = Sphere.pt d :=
  specialUnitaryEvalMap_one _ coordsReal_one hn h

/-- The identity matrix of `SU(n)` goes to the base point. -/
lemma evalSUMap_one (hn : 0 < n) (h : n * 2 = d + 1) : evalSUMap hn h 1 = Sphere.pt d :=
  specialUnitaryEvalMap_one _ coordsComplex_one hn h

/-- The identity matrix of `Sp(n)` goes to the base point. -/
lemma evalSpMap_one (hn : 0 < n) (h : n * 4 = d + 1) : evalSpMap hn h 1 = Sphere.pt d :=
  unitaryEvalMap_one _ coordsQuaternion_one hn h

/-- `πᵢ(SO(n)) → πᵢ(S^{n-1})`, the map of the atlas map `eval_so`. -/
noncomputable def evalSO (n d i : ℕ) [NeZero i] (hn : 0 < n) (h : n = d + 1) :
    Additive (SOPi n i) →+ Additive (SpherePi d i) :=
  (HomotopyGroup.mapHom (N := Fin i) (evalSOMap hn (by omega)) (evalSOMap_one _ _)).toAdditive

/-- `πᵢ(SU(n)) → πᵢ(S^{2n-1})`, the map of the atlas map `eval_su`. -/
noncomputable def evalSU (n d i : ℕ) [NeZero i] (hn : 0 < n) (h : 2 * n = d + 1) :
    Additive (SUPi n i) →+ Additive (SpherePi d i) :=
  (HomotopyGroup.mapHom (N := Fin i) (evalSUMap hn (by omega)) (evalSUMap_one _ _)).toAdditive

/-- `πᵢ(Sp(n)) → πᵢ(S^{4n-1})`, the map of the atlas map `eval_sp`. -/
noncomputable def evalSp (n d i : ℕ) [NeZero i] (hn : 0 < n) (h : 4 * n = d + 1) :
    Additive (CompactSpPi n i) →+ Additive (SpherePi d i) :=
  (HomotopyGroup.mapHom (N := Fin i) (evalSpMap hn (by omega)) (evalSpMap_one _ _)).toAdditive

end AtlasOfSpheres
