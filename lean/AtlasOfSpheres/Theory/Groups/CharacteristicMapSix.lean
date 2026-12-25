/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
import AtlasOfSpheres.Theory.Groups.RealificationSix
import AtlasOfSpheres.ForTauCeti.Topology.Algebra.Matrix.SpecialOrthogonalGroup.CharacteristicMap

/-!
# `π₅(SO(n)) = 0` for `n ≥ 7`: the characteristic map `S⁵ → SO(6)`

The group $`\pi_5(SO(6)) \cong \mathbb{Z}` (`AtlasOfSpheres.RealSix.nonempty_soPi_six_five`) dies
in $`SO(7)`. The reason is the characteristic map $`T : S^5 \to SO(6)`, $`x \mapsto r_x r_w`, of the
bundle $`SO(7) \to S^6`:

* its classes are boundaries of the fibre sequence $`SO(6) \to SO(7) \to S^6`, so they die in
  $`SO(7)` (`TauCeti.map_specialUnitaryOneBlockSucc_map_characteristicMap`);
* it is onto $`\pi_5(SO(6))`. The first column $`p : SO(6) \to S^5` is injective on $`\pi_5`
  (`AtlasOfSpheres.RealSix.map_soBlock_five`), its image consists of squares (the boundary map to
  $`\pi_4(SO(5)) \cong \mathbb{Z}/2` is onto since $`\pi_4(SO(6)) = 0`), and every square is
  $`p_* T_* z`, because $`p \circ T` has degree $`\pm 2`
  (`TauCeti.exists_map_firstColumn_map_characteristicMap_eq_mul_self`).

Since $`\pi_5(SO(6)) \to \pi_5(SO(7))` is onto, $`\pi_5(SO(7)) = 0`, and by stability
$`\pi_5(SO(n)) = 0` for $`n \ge 7`.

## Main results

* `AtlasOfSpheres.surjective_map_characteristicMap_six`: $`T_* : \pi_5(S^5) \to \pi_5(SO(6))` is
  onto.
* `AtlasOfSpheres.subsingleton_soPi_seven_five`: $`\pi_5(SO(7)) = 0`.
* `AtlasOfSpheres.soPi_degree_five`: $`\pi_5(SO(n)) = 0` for $`n \ge 7`.

## Generality

One case, $`n = 6` and degree $`5`: the file uses $`\pi_5(SO(6)) \cong \mathbb{Z}`,
$`\pi_4(SO(6)) = 0` and $`\pi_4(SO(5)) \cong \mathbb{Z}/2`, which are special to these groups. The
general statements it rests on are in the files prepared for TauCeti: the boundary of the cone
loop is the class of the characteristic map, for every $`n`
(`TauCeti.boundaryOf_refl_specialConeGenLoop`), and the degree of its first column, for every
$`n \ge 3` (`TauCeti.exists_generators_map_firstColumn_map_characteristicMap`). The boundary map
used in `exists_mul_self_eq_map_firstColumn_six` is that of the coordinate $`0` of the cube
(`finSuccEquiv 4`); only its kernel and its image enter, and they do not depend on that choice.

## References

* M. Mimura, _The homotopy groups of Lie groups of low rank_, J. Math. Kyoto Univ. 6 (1967): the
  values $`\pi_5(SO(7)) = \pi_5(SO(9)) = 0` are entries of the atlas (`mimura_1967_so`), checked
  there (`docs/VERIFICATION.md`); not read again for this file.
* The proof is the classical one through the characteristic map (N. Steenrod, _The Topology of
  Fibre Bundles_, Princeton University Press, 1951: not read).
-/

noncomputable section

open Matrix TauCeti Metric Set
open scoped Topology.Homotopy

namespace AtlasOfSpheres

/-- The point $`e_1` of $`S^5 \subset \mathbb{R}^6`: the base point of the characteristic map, a
unit vector orthogonal to $`e_0`. -/
def sphereSixBase : sphere (0 : PiLp 2 fun _ : Fin (3 + 2 + 1) ↦ ℝ) 1 :=
  ⟨WithLp.toLp 2 (Pi.single 1 1), by simp⟩

/-- The point $`e_1` is orthogonal to $`e_0`. -/
lemma sphereSixBase_zero : sphereSixBase.val.ofLp 0 = 0 := by
  simp [sphereSixBase]

/-- The first column $`SO(6) \to S^5`, $`A \mapsto A e_0`, as a continuous map. -/
abbrev firstColumnSix : C(SO 6, sphere (0 : PiLp 2 fun _ : Fin (5 + 1) ↦ ℝ) 1) :=
  ⟨specialUnitaryFirstColumn ℝ 5, continuous_specialUnitaryFirstColumn ℝ 5⟩

/-- *The first column $`SO(6) \to S^5` is injective on $`\pi_5`*: its kernel is the image of
$`\pi_5(SO(5))`, which is zero (`RealSix.map_soBlock_five`). -/
theorem injective_map_firstColumn_six :
    Function.Injective (HomotopyGroup.map (N := Fin 5) (x := 1) firstColumnSix rfl) := by
  have S := isFiberSequence_specialUnitaryFirstColumn ℝ (n := 5) (by norm_num)
  have h := (injective_iff_map_eq_one (HomotopyGroup.mapHom (N := Fin 5) (x := 1)
    firstColumnSix rfl)).2 fun d hd ↦ by
    rw [HomotopyGroup.mapHom_apply, ← HomotopyGroup.mk_const_eq_one] at hd
    obtain ⟨c, rfl⟩ := (S.mem_range_map_incl_iff (N := Fin 5) (f := 1) (soBlock_one 5)).2 hd
    exact RealSix.map_soBlock_five c
  rwa [HomotopyGroup.coe_mapHom] at h

/-- *Every class of $`\pi_5(S^5)` in the image of $`\pi_5(SO(6))` is a square.*

Proof: the image of the first column is the kernel of the boundary map
$`\partial : \pi_5(S^5) \to \pi_4(SO(5))` of $`SO(5) \to SO(6) \to S^5`
(`IsFiberSequence.mem_range_map_proj_iff`). That map is a homomorphism
(`IsFiberSequence.boundaryOfHom`) and it is onto, since $`\pi_4(SO(6)) = 0`
(`IsFiberSequence.surjective_boundaryOf`, `RealSix.subsingleton_soPi_six_four`). The group
$`\pi_4(SO(5)) \cong \pi_4(S^3) \cong \mathbb{Z}/2` is not trivial (`soPi_five_low`,
`FirstStem.spherePi_three_four`), so $`\partial` does not kill a generator $`b` of $`\pi_5(S^5)`
(`exists_generators_map_firstColumn_map_characteristicMap` provides one). Every element of
$`\pi_4(SO(5))` has order two (`RealSix.mul_self_soPi_five_four`), so a power $`b^m` in the kernel
has even $`m = 2j`, and it is the square of $`b^j`. -/
theorem exists_mul_self_eq_map_firstColumn_six (d : SOPi 6 5) :
    ∃ y, HomotopyGroup.map (N := Fin 5) (x := 1) firstColumnSix rfl d = y * y := by
  have S := isFiberSequence_specialUnitaryFirstColumn ℝ (n := 5) (by norm_num)
  obtain ⟨-, b, -, hb, -⟩ :=
    exists_generators_map_firstColumn_map_characteristicMap (N := 3) sphereSixBase_zero
  -- The boundary map `π₅(S⁵) → π₄(SO(5))`, a homomorphism onto a group with two elements.
  let bd := S.boundaryOfHom (finSuccEquiv 4) (1 : SO 5)
  have hbd : Function.Surjective bd := by
    rw [S.coe_boundaryOfHom]
    exact S.surjective_boundaryOf (finSuccEquiv 4) (soBlock_one 5)
      RealSix.subsingleton_soPi_six_four
  have hb1 : bd b ≠ 1 := fun hb1 ↦ by
    obtain ⟨e⟩ := soPi_five_low (i := 4) (by omega) (by omega)
    obtain ⟨e'⟩ := FirstStem.spherePi_three_four
    obtain ⟨x, hx⟩ := hbd (Additive.toMul ((e.trans e').symm 1))
    obtain ⟨m, rfl⟩ := hb x
    rw [map_zpow, hb1, _root_.one_zpow] at hx
    have h1 : (e.trans e') (Additive.ofMul (1 : SOPi 5 4)) = 1 := by
      rw [hx, ofMul_toMul, AddEquiv.apply_symm_apply]
    rw [ofMul_one, map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨m, hm⟩ := hb (HomotopyGroup.map (N := Fin 5) (x := 1)
    firstColumnSix rfl d)
  have hker : bd b ^ m = 1 := by
    rw [← map_zpow, ← hm, S.boundaryOfHom_apply, ← HomotopyGroup.mk_const_eq_one]
    exact (S.mem_range_map_proj_iff (soBlock_one 5)).1 ⟨d, rfl⟩
  rcases Int.even_or_odd' m with ⟨j, rfl | rfl⟩
  · exact ⟨b ^ j, by rw [hm, two_mul, _root_.zpow_add]⟩
  · rw [_root_.zpow_add, _root_.zpow_one, _root_.zpow_mul, _root_.zpow_ofNat, pow_two,
      RealSix.mul_self_soPi_five_four, _root_.one_zpow, one_mul] at hker
    exact absurd hker hb1

/-- *The characteristic map $`S^5 \to SO(6)` is onto $`\pi_5(SO(6))`.*

Proof: for a class $`d`, its first column is a square $`y^2`
(`exists_mul_self_eq_map_firstColumn_six`); every square is the first column of $`T_* z` for some
$`z`, because the first column of $`T` has degree $`\pm 2`
(`exists_map_firstColumn_map_characteristicMap_eq_mul_self`); and the first column is injective
on $`\pi_5(SO(6))` (`injective_map_firstColumn_six`), so $`d = T_* z`. -/
theorem surjective_map_characteristicMap_six :
    Function.Surjective (HomotopyGroup.map (N := Fin 5)
      (specialUnitaryCharacteristicMap sphereSixBase)
      (specialUnitaryCharacteristicMap_self sphereSixBase)) := fun d ↦ by
  obtain ⟨y, hy⟩ := exists_mul_self_eq_map_firstColumn_six d
  obtain ⟨z, hz⟩ := exists_map_firstColumn_map_characteristicMap_eq_mul_self (N := 3)
    (by decide) sphereSixBase_zero y
  exact ⟨z, injective_map_firstColumn_six (hz.trans hy.symm)⟩

/-- *$`\pi_5(SO(7)) = 0`.*

Proof: every class comes from $`\pi_5(SO(6))`, since $`SO(6) \to SO(7)` is $`5`-connected
(`isNConnected_soBlock`); every class of $`\pi_5(SO(6))` is $`T_* z` for the characteristic map $`T`
(`surjective_map_characteristicMap_six`); and the classes of the characteristic map are
boundaries of $`SO(6) \to SO(7) \to S^6`, so they die in $`SO(7)`
(`map_specialUnitaryOneBlockSucc_map_characteristicMap`). -/
theorem subsingleton_soPi_seven_five : Subsingleton (SOPi 7 5) := by
  suffices h : ∀ a : SOPi 7 5, a = 1 from ⟨fun a b ↦ (h a).trans (h b).symm⟩
  intro a
  have key : ∀ y (h : soBlock 6 1 = y),
      Function.Surjective (HomotopyGroup.mapHom (N := Fin 5) (soBlock 6) h) := by
    intro y h
    subst h
    exact (isNConnected_soBlock 6 5 (by norm_num)).surjective 5 le_rfl 1
  obtain ⟨d, rfl⟩ := key 1 (soBlock_one 6) a
  obtain ⟨z, rfl⟩ := surjective_map_characteristicMap_six d
  rw [HomotopyGroup.mapHom_apply, HomotopyGroup.one_def]
  exact map_specialUnitaryOneBlockSucc_map_characteristicMap sphereSixBase (by norm_num) z

/-- *$`\pi_5(SO(n)) = 0` for $`n \ge 7`.*

Proof: $`\pi_5(SO(7)) = 0` (`subsingleton_soPi_seven_five`), and for $`n \ge 7` the map from
$`\pi_5(SO(n))` to the stable group $`\pi_5(SO)` is bijective (`stabSO_bijective`, the stable
range $`5 \le n - 2`), so $`\pi_5(SO(n)) \cong \pi_5(SO) \cong \pi_5(SO(7))`. -/
theorem soPi_degree_five {n : ℕ} (hn : 7 ≤ n) : Nonempty (Additive (SOPi n 5) ≃+ Unit) := by
  have h7 : Subsingleton (Additive (SOPi 7 5)) := subsingleton_soPi_seven_five
  have e7 := AddEquiv.ofBijective _ (stabSO_bijective 7 5 (by norm_num))
  have en := AddEquiv.ofBijective _ (stabSO_bijective n 5 (by omega))
  have : Subsingleton (Additive (SOPi n 5)) := (en.trans e7.symm).toEquiv.subsingleton
  exact ⟨addEquivUnitOfSubsingleton _⟩

end AtlasOfSpheres
