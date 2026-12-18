/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForTauCeti.AlgebraicTopology.Sphere.ReflectionMap
public import AtlasOfSpheres.ForTauCeti.Topology.Algebra.Matrix.SpecialUnitaryGroup.CharacteristicMap

/-!
# The characteristic map `Sᵐ⁻¹ → SO(m) → Sᵐ⁻¹` has degree `1 + (-1)ᵐ` up to sign

Over the real numbers the characteristic map $T_w : S^{m-1} \to SO(m)$, $x \mapsto r_x r_w$
(`TauCeti.specialUnitaryCharacteristicMap`), followed by the first column
$SO(m) \to S^{m-1}$, is the map $x \mapsto r_x(e_0)$ when $w$ is orthogonal to $e_0$. Its degree
is $1 + (-1)^m$ up to the choice of generators
(`AtlasOfSpheres.ForTauCeti.AlgebraicTopology.Sphere.ReflectionMap`).

Together with `TauCeti.boundaryOf_refl_specialConeGenLoop` this describes the composite
$$\pi_m(S^m) \xrightarrow{\ \partial\ } \pi_{m-1}(SO(m)) \to \pi_{m-1}(S^{m-1})$$
of the bundles $SO(m+1) \to S^m$ and $SO(m) \to S^{m-1}$ on the cone loops: for even $m$ its
image contains every square, for odd $m$ it is trivial on the cone loops.

## Main results

* `TauCeti.specialUnitaryFirstColumn_characteristicMap_eq_sphereReflectionMap`: the first column
  of $T_w(x)$ is $r_x(e_0)$, for $w$ orthogonal to $e_0$.
* `TauCeti.exists_generators_map_firstColumn_map_characteristicMap`: generators $a$ of
  $\pi_{m-1}(S^{m-1}, w)$ and $b$ of $\pi_{m-1}(S^{m-1}, e_0)$ with
  $p_* (T_w)_* a = b^{1 + (-1)^m}$.
* `TauCeti.exists_map_firstColumn_map_characteristicMap_eq_mul_self`: for even $m$ every square
  of $\pi_{m-1}(S^{m-1}, e_0)$ is $p_* (T_w)_* z$ for some $z$.
* `TauCeti.map_firstColumn_map_characteristicMap_eq_one`: for odd $m$ the composite is trivial.

## Generality

Every $m \ge 3$, written $m = N + 3$. The sign that compares the two generators is not proved
(see the file on the map $x \mapsto r_x(u)$). The complex case, $S^{2m-1} \to SU(m) \to S^{2m-1}$,
is not here: there the first column of $r_x r_w$ is $e_0 - 2 \bar{x}_0 x$
(`TauCeti.coe_specialUnitaryFirstColumn_characteristicMap`), and no degree is proved for it (it
is $0$, since $x \mapsto r_x r_w$ is null-homotopic over $\mathbb{C}$; not in Lean).

## References

* N. Steenrod, *The Topology of Fibre Bundles*, Princeton University Press, 1951: named for the
  characteristic map; not read for this file.
-/

@[expose] public section

noncomputable section

open Matrix Metric Module Set
open scoped RealInnerProductSpace Topology.Homotopy

namespace TauCeti

variable {n : ℕ}

/-- The first column of the unit matrix is $e_0$, as a vector. -/
lemma coe_specialUnitaryFirstColumn_one :
    (specialUnitaryFirstColumn ℝ n 1 : PiLp 2 fun _ : Fin (n + 1) ↦ ℝ) =
      WithLp.toLp 2 (Pi.single 0 1) :=
  congrArg Subtype.val specialUnitaryFirstColumn_one

/-- The first column of the unit matrix is a unit vector. -/
lemma norm_coe_specialUnitaryFirstColumn_one :
    ‖(specialUnitaryFirstColumn ℝ n 1 : PiLp 2 fun _ : Fin (n + 1) ↦ ℝ)‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (specialUnitaryFirstColumn ℝ n 1).property

/-- The inner product with the first column of the unit matrix is the first coordinate. -/
lemma inner_coe_specialUnitaryFirstColumn_one (x : PiLp 2 fun _ : Fin (n + 1) ↦ ℝ) :
    ⟪x, (specialUnitaryFirstColumn ℝ n 1 : PiLp 2 fun _ : Fin (n + 1) ↦ ℝ)⟫ = x.ofLp 0 := by
  rw [coe_specialUnitaryFirstColumn_one]
  simp [PiLp.inner_apply]

/-- **The first column of the characteristic map is $x \mapsto r_x(e_0)$**, over the real numbers
and for $w$ orthogonal to $e_0$. -/
theorem specialUnitaryFirstColumn_characteristicMap_eq_sphereReflectionMap
    {w : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℝ) 1} (hw : w.val.ofLp 0 = 0)
    (x : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℝ) 1) :
    specialUnitaryFirstColumn ℝ n (specialUnitaryCharacteristicMap w x) =
      sphereReflectionMap (norm_coe_specialUnitaryFirstColumn_one (n := n)) x := by
  refine Subtype.ext ?_
  rw [coe_specialUnitaryFirstColumn_characteristicMap hw, coe_sphereReflectionMap_apply,
    inner_coe_specialUnitaryFirstColumn_one, coe_specialUnitaryFirstColumn_one]
  ext i
  simp [Pi.single_apply]

variable {N : ℕ} {w : sphere (0 : PiLp 2 fun _ : Fin (N + 2 + 1) ↦ ℝ) 1}

/-- **The degree of $S^{m-1} \xrightarrow{T_w} SO(m) \to S^{m-1}$ is $1 + (-1)^m$, up to the
choice of generators**, $m = N + 3$ and $w$ orthogonal to $e_0$: there are generators $a$ of
$\pi_{m-1}(S^{m-1}, w)$ and $b$ of $\pi_{m-1}(S^{m-1}, e_0)$ with
$p_* (T_w)_* a = b^{1 + (-1)^m}$, where $p$ is the first column.

Proof: the composite is $x \mapsto r_x(e_0)$
(`specialUnitaryFirstColumn_characteristicMap_eq_sphereReflectionMap`), whose degree is
`exists_generators_map_sphereReflectionMap`. -/
theorem exists_generators_map_firstColumn_map_characteristicMap (hw : w.val.ofLp 0 = 0) :
    ∃ (a : HomotopyGroup (Fin (N + 2)) (sphere (0 : PiLp 2 fun _ : Fin (N + 2 + 1) ↦ ℝ) 1) w)
      (b : HomotopyGroup (Fin (N + 2)) (sphere (0 : PiLp 2 fun _ : Fin (N + 2 + 1) ↦ ℝ) 1)
        (specialUnitaryFirstColumn ℝ (N + 2) 1)),
      (∀ z, ∃ m : ℤ, z = a ^ m) ∧ (∀ y, ∃ m : ℤ, y = b ^ m) ∧
        HomotopyGroup.map ⟨specialUnitaryFirstColumn ℝ (N + 2),
            continuous_specialUnitaryFirstColumn ℝ (N + 2)⟩ rfl
          (HomotopyGroup.map (specialUnitaryCharacteristicMap w)
            (specialUnitaryCharacteristicMap_self w) a) = b ^ (1 + (-1) ^ (N + 3) : ℤ) := by
  have hu := norm_coe_specialUnitaryFirstColumn_one (n := N + 2)
  have hw' : ⟪(w : PiLp 2 fun _ : Fin (N + 2 + 1) ↦ ℝ),
      (specialUnitaryFirstColumn ℝ (N + 2) 1 : PiLp 2 fun _ : Fin (N + 2 + 1) ↦ ℝ)⟫ = 0 :=
    (inner_coe_specialUnitaryFirstColumn_one _).trans hw
  obtain ⟨a, b, ha, hb, hab⟩ := exists_generators_map_sphereReflectionMap (n := N)
    (by rw [finrank_euclideanSpace_fin]) hu ⟨w, mem_sphereEquator.2 hw'⟩
    (sphereReflectionMap_of_inner_eq_zero hu hw')
  refine ⟨a, b, ha, hb, ?_⟩
  rw [HomotopyGroup.map_comp_apply, ← hab]
  exact HomotopyGroup.map_congr (ContinuousMap.ext fun x ↦
    specialUnitaryFirstColumn_characteristicMap_eq_sphereReflectionMap hw x) _ _ _

/-- **For even $m$ every square of $\pi_{m-1}(S^{m-1}, e_0)$ comes from the characteristic map**:
$y^2 = p_* (T_w)_* z$ for some $z \in \pi_{m-1}(S^{m-1}, w)$, $m = N + 3$ even. -/
theorem exists_map_firstColumn_map_characteristicMap_eq_mul_self (hN : Odd N)
    (hw : w.val.ofLp 0 = 0)
    (y : HomotopyGroup (Fin (N + 2)) (sphere (0 : PiLp 2 fun _ : Fin (N + 2 + 1) ↦ ℝ) 1)
      (specialUnitaryFirstColumn ℝ (N + 2) 1)) :
    ∃ z, HomotopyGroup.map ⟨specialUnitaryFirstColumn ℝ (N + 2),
          continuous_specialUnitaryFirstColumn ℝ (N + 2)⟩ rfl
        (HomotopyGroup.map (specialUnitaryCharacteristicMap w)
          (specialUnitaryCharacteristicMap_self w) z) = y * y := by
  obtain ⟨a, b, -, hb, hab⟩ := exists_generators_map_firstColumn_map_characteristicMap hw
  obtain ⟨m, rfl⟩ := hb y
  refine ⟨a ^ m, ?_⟩
  have h := map_zpow ((HomotopyGroup.mapHom (N := Fin (N + 2))
    ⟨specialUnitaryFirstColumn ℝ (N + 2), continuous_specialUnitaryFirstColumn ℝ (N + 2)⟩ rfl).comp
    (HomotopyGroup.mapHom (N := Fin (N + 2)) (specialUnitaryCharacteristicMap w)
      (specialUnitaryCharacteristicMap_self w))) a m
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, HomotopyGroup.mapHom_apply,
    HomotopyGroup.mapHom_apply, HomotopyGroup.mapHom_apply, HomotopyGroup.mapHom_apply] at h
  rw [h, hab, (Odd.add_odd hN (by decide)).neg_one_pow, ← _root_.zpow_mul, ← _root_.zpow_add]
  congr 1
  ring

/-- **For odd $m$ the composite $S^{m-1} \xrightarrow{T_w} SO(m) \to S^{m-1}$ is trivial on
$\pi_{m-1}$**, $m = N + 3$ odd. -/
theorem map_firstColumn_map_characteristicMap_eq_one (hN : Even N) (hw : w.val.ofLp 0 = 0)
    (z : HomotopyGroup (Fin (N + 2)) (sphere (0 : PiLp 2 fun _ : Fin (N + 2 + 1) ↦ ℝ) 1) w) :
    HomotopyGroup.map ⟨specialUnitaryFirstColumn ℝ (N + 2),
        continuous_specialUnitaryFirstColumn ℝ (N + 2)⟩ rfl
      (HomotopyGroup.map (specialUnitaryCharacteristicMap w)
        (specialUnitaryCharacteristicMap_self w) z) = 1 := by
  obtain ⟨a, b, ha, -, hab⟩ := exists_generators_map_firstColumn_map_characteristicMap hw
  obtain ⟨m, rfl⟩ := ha z
  have h := map_zpow ((HomotopyGroup.mapHom (N := Fin (N + 2))
    ⟨specialUnitaryFirstColumn ℝ (N + 2), continuous_specialUnitaryFirstColumn ℝ (N + 2)⟩ rfl).comp
    (HomotopyGroup.mapHom (N := Fin (N + 2)) (specialUnitaryCharacteristicMap w)
      (specialUnitaryCharacteristicMap_self w))) a m
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, HomotopyGroup.mapHom_apply,
    HomotopyGroup.mapHom_apply, HomotopyGroup.mapHom_apply, HomotopyGroup.mapHom_apply] at h
  rw [h, hab, (Even.add_odd hN (by decide)).neg_one_pow]
  simp

end TauCeti
