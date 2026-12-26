/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForTauCeti.Topology.Algebra.Matrix.SpecialUnitaryGroup.FirstColumn
public import AtlasOfSpheres.ForTauCeti.Topology.Algebra.Matrix.UnitaryGroup.CharacteristicMap
public import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# The map `x ↦ r_x r_w` and the boundary map of `SU(n) → SU(n + 1) → S(Kⁿ⁺¹)`, `K = ℝ, ℂ`

Over a commutative $`K` (the real or the complex numbers) a reflection $`r_v = 1 - 2 v v^*` in a
unit vector has determinant $`-1`, so the map $`T_w(x) = r_x r_w` of
`AtlasOfSpheres.ForTauCeti.Topology.Algebra.Matrix.UnitaryGroup.CharacteristicMap` takes values in
the special unitary group, and so does the lift $`\Phi(z) = r_{\nu(z)} r_{(0, w)}` over the disc.
The boundary map of the fibre sequence $`SU(n) \to SU(n+1) \to S(K^{n+1})`
(`TauCeti.isFiberSequence_specialUnitaryFirstColumn`) is therefore computed by the same lift: for
$`K = \mathbb{R}` this is the *characteristic map* $`S^{n-1} \to SO(n)` of the bundle
$`SO(n+1) \to S^n`.

The statements have content over $`\mathbb{R}` only. Over $`\mathbb{C}` they are true and say
$`1 = 1`: the cone loop and $`T_w` are null-homotopic there (the file for the unitary groups,
"Generality"), and $`T_w` is not the characteristic map of $`SU(n+1) \to S^{2n+1}`, which is a map
$`S^{2n} \to SU(n)` and is not in this file.

## Main definitions

* `TauCeti.specialUnitaryCharacteristicMap`: the map $`T_w : S(K^\iota) \to SU(\iota)`,
  $`x \mapsto r_x r_w`; the characteristic map for $`K = \mathbb{R}`.
* `TauCeti.specialConeLift`, `TauCeti.specialConeGenLoop`: the lift of the cone on a generalized
  loop $`c` of $`S(K^n)`, and its first column, a generalized loop of $`S(K^{n+1})`.

## Main results

* `TauCeti.det_unitaryReflectionMatrix`: a reflection in a unit vector has determinant $`-1`.
* `TauCeti.boundaryOf_refl_specialConeGenLoop`:
  $`\partial\,[\operatorname{cone}(c)] = (T_w)_*[c]` in $`\pi_N(SU(n))`.
* `TauCeti.coe_specialUnitaryFirstColumn_characteristicMap`: for $`w` orthogonal to $`e_0` the
  first column of $`T_w(x)` is $`r_x e_0 = e_0 - 2\,\bar{x}_0\, x`.

## Generality

Proved for every $`n \ge 1`, every finite index type of the cube, $`K = \mathbb{R}` and
$`K = \mathbb{C}` at once; with content for $`K = \mathbb{R}` only, as said above. The boundary map
is `TauCeti.IsFiberSequence.boundaryOf (Equiv.refl (Option N))`, as in the file for the unitary
groups; what is said there about the generator holds here as well.

## References

* N. Steenrod, _The Topology of Fibre Bundles_, Princeton University Press, 1951: named for the
  characteristic map; not read for this file.
-/

@[expose] public section

noncomputable section

open Matrix Metric Set Topology unitInterval
open scoped Topology Topology.Homotopy

namespace TauCeti

universe u

variable {K : Type u} [NormedField K] [StarRing K] [NormedAlgebra ℝ K] [StarNormSqClass K]

attribute [local instance] StarNormSqClass.toStarModule StarNormSqClass.toNormedStarGroup

section Reflection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [StarNormSqClass K] in
/-- *A reflection in a unit vector has determinant $`-1`*: $`\det(1 - 2 v v^*) = 1 - 2 v^* v`
(TauCeti, `TauCeti.det_one_sub_vecMulVec`). -/
theorem det_unitaryReflectionMatrix {v : ι → K} (hv : star v ⬝ᵥ v = 1) :
    (unitaryReflectionMatrix v).det = -1 := by
  rw [unitaryReflectionMatrix, ← smul_vecMulVec, det_one_sub_vecMulVec, dotProduct_smul, hv,
    Algebra.smul_def, mul_one, map_ofNat]
  norm_num

omit [StarNormSqClass K] in
/-- The reflection $`r_v` sends $`x` to $`x - 2 (v^* x)\, v` (TauCeti,
`Matrix.one_sub_smul_vecMulVec_mulVec`, with the scalar moved to the left). -/
lemma unitaryReflectionMatrix_mulVec (v x : ι → K) :
    unitaryReflectionMatrix v *ᵥ x = x - ((2 : ℝ) • (star v ⬝ᵥ x)) • v := by
  rw [unitaryReflectionMatrix, Matrix.one_sub_smul_vecMulVec_mulVec, smul_assoc]
  congr 2
  funext i
  simp [mul_comm]

/-- *The characteristic map* $`T_w : S(K^\iota) \to SU(\iota)`, $`x \mapsto r_x r_w`, with values
in the special unitary group: the two reflections have determinant $`-1`. -/
def specialUnitaryCharacteristicMap (w : sphere (0 : PiLp 2 fun _ : ι ↦ K) 1) :
    C(sphere (0 : PiLp 2 fun _ : ι ↦ K) 1, specialUnitaryGroup ι K) where
  toFun x := ⟨(unitaryCharacteristicMap w x).val, mem_specialUnitaryGroup_iff.2
    ⟨(unitaryCharacteristicMap w x).property, by
      rw [coe_unitaryCharacteristicMap_apply, det_mul,
        det_unitaryReflectionMatrix (star_dotProduct_ofLp_sphere x),
        det_unitaryReflectionMatrix (star_dotProduct_ofLp_sphere w)]
      norm_num⟩⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_subtypeVal.comp (unitaryCharacteristicMap w).continuous) _

/-- The matrix of the characteristic map: $`T_w(x) = r_x r_w`. -/
lemma coe_specialUnitaryCharacteristicMap_apply (w x : sphere (0 : PiLp 2 fun _ : ι ↦ K) 1) :
    (specialUnitaryCharacteristicMap w x : Matrix ι ι K) =
      unitaryReflectionMatrix x.val.ofLp * unitaryReflectionMatrix w.val.ofLp :=
  rfl

/-- The characteristic map sends $`w` to the unit matrix. -/
@[simp]
lemma specialUnitaryCharacteristicMap_self (w : sphere (0 : PiLp 2 fun _ : ι ↦ K) 1) :
    specialUnitaryCharacteristicMap w w = 1 :=
  Subtype.ext (unitaryReflectionMatrix_mul_self (star_dotProduct_ofLp_sphere w))

end Reflection

section Cone

variable {n : ℕ} {N : Type*} (w : sphere (0 : PiLp 2 fun _ : Fin n ↦ K) 1)
  (c : Ω^ N (sphere (0 : PiLp 2 fun _ : Fin n ↦ K) 1) w)

/-- The lift over a point of the unit disc has determinant $`1`. -/
lemma det_discLiftMatrix {z : PiLp 2 fun _ : Fin n ↦ K} (hz : ‖z‖ ≤ 1) :
    (discLiftMatrix w z).det = 1 := by
  have hw := mem_sphere_zero_iff_norm.1 w.property
  rw [discLiftMatrix, det_mul, det_unitaryReflectionMatrix (star_dotProduct_discNormal hz),
    det_unitaryReflectionMatrix (by
      rw [← discNormal_of_norm_eq_one hw]
      exact star_dotProduct_discNormal hw.le)]
  norm_num

/-- *The lift of the cone*, in the special unitary group: the cube
$`(s, t) \mapsto r_{\nu(z)} r_{(0, w)}` with $`z = (1 - s) w + s\,c(t)`. -/
def specialConeLift : C(I × I^N, specialUnitaryGroup (Fin (n + 1)) K) :=
  ⟨fun y ↦ ⟨(coneLift w c y).val, mem_specialUnitaryGroup_iff.2
      ⟨(coneLift w c y).property, det_discLiftMatrix w (norm_conePoint_le w c y)⟩⟩,
    Continuous.subtype_mk (continuous_subtypeVal.comp (coneLift w c).continuous) _⟩

/-- Where the cone is on the unit sphere, its lift is the characteristic map, in the block. -/
lemma specialConeLift_of_conePoint_eq {y : I × I^N}
    {x : sphere (0 : PiLp 2 fun _ : Fin n ↦ K) 1} (h : conePoint w c y = x) :
    specialConeLift w c y =
      Matrix.specialUnitaryOneBlockSucc K n (specialUnitaryCharacteristicMap w x) :=
  Subtype.ext ((congrArg Subtype.val (coneLift_of_conePoint_eq w c h)).trans
    (Matrix.coe_unitaryOneBlockSucc _))

variable (hn : n ≠ 0)

/-- *The cone loop*, as a generalized loop of the base of the fibre sequence
$`SU(n) \to SU(n+1) \to S(K^{n+1})`: the first column $`(s, t) \mapsto r_{\nu(z)} e_0` of the lift
of the cone, $`z = (1 - s) w + s\,c(t)`. -/
def specialConeGenLoop :
    Ω^ (Option N) (sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1)
      (specialUnitaryFirstColumn K n 1) :=
  (isFiberSequence_specialUnitaryFirstColumn K hn).projGenLoop (f := 1) (specialConeLift w c)
    (fun t ↦ by
      rw [specialConeLift_of_conePoint_eq w c (conePoint_zero w c t),
        specialUnitaryCharacteristicMap_self]
      rfl)
    (fun s t ht ↦ by
      rw [specialConeLift_of_conePoint_eq w c (conePoint_of_mem_boundary w c s ht),
        specialUnitaryCharacteristicMap_self]
      rfl)
    (GenLoop.map (specialUnitaryCharacteristicMap w) (specialUnitaryCharacteristicMap_self w) c)
    (fun t ↦ by
      rw [GenLoop.map_apply, specialConeLift_of_conePoint_eq w c (conePoint_one w c t)]
      rfl)

variable [Finite N]

/-- *The boundary of the cone loop is the class of the characteristic map.* In the fibre
sequence $`SU(n) \to SU(n+1) \to S(K^{n+1})`, $`n \ge 1`, for every generalized loop $`c` of
$`S(K^n)` at $`w`, in every degree:
$$`\partial\,[\operatorname{cone}(c)] = (T_w)_*[c] \in \pi_N(SU(n), 1).`
For $`K = \mathbb{R}` this is the boundary map $`\pi_{N+1}(S^n) \to \pi_N(SO(n))` of the bundle
$`SO(n+1) \to S^n` on the cone of a loop of $`S^{n-1}`. The boundary map is
`boundaryOf (Equiv.refl (Option N))`: the coordinate that is lifted is the cone parameter.

Proof: the lift of the cone is a boundary lift of the cone loop and ends in the block of
$`T_w \circ c` (`specialConeLift_of_conePoint_eq`); the boundary of a class with a boundary lift is
the class of the end (`IsFiberSequence.boundaryOf_refl_projGenLoop`). -/
theorem boundaryOf_refl_specialConeGenLoop :
    (isFiberSequence_specialUnitaryFirstColumn K hn).boundaryOf (Equiv.refl (Option N)) 1
        (⟦specialConeGenLoop w c hn⟧ : HomotopyGroup (Option N) _ _) =
      HomotopyGroup.map (specialUnitaryCharacteristicMap w)
        (specialUnitaryCharacteristicMap_self w) ⟦c⟧ :=
  ((isFiberSequence_specialUnitaryFirstColumn K hn).boundaryOf_refl_projGenLoop _ _ _ _ _).trans
    (HomotopyGroup.map_mk _ _ _).symm

/-- *The classes of the characteristic map die in $`SU(n+1)`*: the composite
$`S(K^n) \xrightarrow{T_w} SU(n) \to SU(n+1)` is trivial on homotopy groups, since the classes
$`(T_w)_*[c]` are boundaries (`boundaryOf_refl_specialConeGenLoop`) and the boundary map followed
by the inclusion of the fibre is trivial. -/
theorem map_specialUnitaryOneBlockSucc_map_characteristicMap (hn : n ≠ 0)
    (a : HomotopyGroup N (sphere (0 : PiLp 2 fun _ : Fin n ↦ K) 1) w) :
    HomotopyGroup.map (⟨Matrix.specialUnitaryOneBlockSucc K n,
        Matrix.continuous_specialUnitaryOneBlockSucc⟩ :
        C(specialUnitaryGroup (Fin n) K, specialUnitaryGroup (Fin (n + 1)) K))
      (map_one (Matrix.specialUnitaryOneBlockSucc K n))
      (HomotopyGroup.map (specialUnitaryCharacteristicMap w)
        (specialUnitaryCharacteristicMap_self w) a) = ⟦GenLoop.const⟧ := by
  induction a using Quotient.inductionOn with | h c => ?_
  exact ((isFiberSequence_specialUnitaryFirstColumn K hn).mem_range_boundaryOf_iff
    (c := Equiv.refl (Option N)) (map_one (Matrix.specialUnitaryOneBlockSucc K n))).1
    ⟨_, boundaryOf_refl_specialConeGenLoop w c hn⟩

end Cone

section FirstColumn

variable {n : ℕ}

/-- *The first column of the characteristic map.* If $`w` is orthogonal to $`e_0`, the first
column of $`T_w(x) = r_x r_w` is $`r_x e_0 = e_0 - 2\,\bar{x}_0\,x`: the reflection $`r_w` fixes
$`e_0`. -/
theorem coe_specialUnitaryFirstColumn_characteristicMap
    {w : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1} (hw : w.val.ofLp 0 = 0)
    (x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ K) 1) :
    (specialUnitaryFirstColumn K n (specialUnitaryCharacteristicMap w x) :
        PiLp 2 fun _ : Fin (n + 1) ↦ K) =
      WithLp.toLp 2 (Pi.single 0 1 - ((2 : ℝ) • star (x.val.ofLp 0)) • x.val.ofLp) := by
  rw [coe_specialUnitaryFirstColumn, coe_specialUnitaryCharacteristicMap_apply,
    ← Matrix.mulVec_mulVec, unitaryReflectionMatrix_mulVec w.val.ofLp,
    unitaryReflectionMatrix_mulVec]
  simp [hw]

end FirstColumn

end TauCeti
