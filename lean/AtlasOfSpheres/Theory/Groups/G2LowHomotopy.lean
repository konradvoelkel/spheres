import AtlasOfSpheres.Theory.Groups.G2Stabilizer
import AtlasOfSpheres.Theory.Groups.ClassicalGroupsValues
import AtlasOfSpheres.Theory.Groups.BottMap
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# The homotopy groups of `G₂` in degrees one to four

The fibre sequence `SU(3) → G₂ → S⁶` (`isFiberSequence_SU3_G2_imOctonionSphere`) has a
`5`-connected base, so the inclusion `SU(3) → G₂` is `5`-connected: it is an isomorphism on `πᵢ`
for `1 ≤ i ≤ 4`. With the groups of `SU(3)` this gives `π₁(G₂) = π₂(G₂) = 0`, `π₃(G₂) ≅ ℤ` and
`π₄(G₂) = 0`, and their completions at a prime.

## Main results

* `isNConnected_SU3_toG2`: the inclusion `SU(3) → G₂` is `5`-connected.
* `nonempty_g2Pi_addEquiv_suPi`: `πᵢ(G₂) ≅ πᵢ(SU(3))` for `1 ≤ i ≤ 4`.
* `g2Pi_one`, `g2Pi_two`, `g2Pi_three`, `g2Pi_four`: the values.
* `nonempty_tensor_padic_of_int`, `nonempty_tensor_padic_of_unit`: completing `ℤ` and `0` at `p`,
  from `nonempty_tensor_of_int` and `nonempty_tensor_of_unit` for any ring.

## Generality

The connectivity is that of any fibre sequence over a sphere (`IsFiberSequence.isNConnected_incl`);
only the dimension `6` of the base is used. `π₅(G₂) = 0` is not reached this way: the inclusion
is only surjective on `π₅`, and `π₅(SU(3)) ≅ ℤ` is killed by the boundary of `π₆(S⁶)`, whose
surjectivity would need the boundary map computed.

## References

* M. Mimura, *The homotopy groups of Lie groups of low rank*, J. Math. Kyoto Univ. 6 (1967),
  131–176: the values for `G₂` in its table (not read for this file; the atlas cites it).
-/

open TauCeti Metric

namespace AtlasOfSpheres

/-- The inclusion `SU(3) → G₂` of the stabilizer of a point of `S⁶`. -/
noncomputable abbrev SU3.toG2Map : C(SU 3, G2) :=
  ⟨fun U : SU 3 ↦ SU3.toG2 U, continuous_subtypeVal.comp SU3.continuousMulEquivG2Stab.continuous⟩

/-- `S⁶` has real dimension `6`: the imaginary octonions have dimension `7`. -/
lemma finrank_imaginary_octonion : Module.finrank ℝ (CayleyDickson.imaginary ℝ) = 6 + 1 :=
  CayleyDickson.finrank_imaginary ℝ

/-- **The inclusion `SU(3) → G₂` is `5`-connected.**

Proof: it is the fibre inclusion of `SU(3) → G₂ → S⁶`, and `πₖ(S⁶) = 0` for `k < 6`. -/
theorem isNConnected_SU3_toG2 : SU3.toG2Map.IsNConnected 5 :=
  isFiberSequence_SU3_G2_imOctonionSphere.isNConnected_incl fun _ hk ↦
    subsingleton_homotopyGroup_sphere_of_lt finrank_imaginary_octonion
      (by rw [Nat.card_fin]; omega) _

/-- `SU3.toG2Map` sends `1` to `1`. -/
lemma SU3.toG2Map_one : SU3.toG2Map 1 = 1 :=
  congrArg Subtype.val (map_one SU3.toG2Stab)

/-- **`πᵢ(G₂) ≅ πᵢ(SU(3))` for `1 ≤ i ≤ 4`**, by the inclusion of the stabilizer. -/
theorem nonempty_g2Pi_addEquiv_suPi {i : ℕ} [NeZero i] (hi : i ≤ 4) :
    Nonempty (Additive (G2Pi i) ≃+ Additive (SUPi 3 i)) :=
  ⟨(homotopyGroupEquivOfIsNConnected isNConnected_SU3_toG2 SU3.toG2Map_one i
    (by omega)).toAdditive.symm⟩

/-- `πᵢ(SU(3)) = 0` for `i = 1, 2`.

Proof: `πᵢ(SU(3)) ≅ πᵢ(SU(2)) ≅ πᵢ(S³)` (`nonempty_suPi_succ`, `bijective_evalSU_two`), and
`πᵢ(S³) = 0` for `i < 3`. -/
theorem subsingleton_suPi_three_of_le_two {i : ℕ} [NeZero i] (hi : i ≤ 2) :
    Subsingleton (Additive (SUPi 3 i)) := by
  obtain ⟨e⟩ := nonempty_suPi_succ (n := 2) (i := i) (by omega)
  have : Subsingleton (Additive (SpherePi 3 i)) :=
    subsingleton_homotopyGroup_sphere_of_lt (by rw [finrank_euclideanSpace_fin])
      (by rw [Nat.card_fin]; omega) _
  have : Subsingleton (Additive (SUPi 2 i)) :=
    (AddEquiv.ofBijective _ (bijective_evalSU_two i)).toEquiv.subsingleton
  exact e.symm.toEquiv.subsingleton

/-- A group that is a subsingleton is `0`. -/
lemma g2Pi_unit_of_subsingleton {i : ℕ} [NeZero i] (hi : i ≤ 4)
    (h : Subsingleton (Additive (SUPi 3 i))) : Nonempty (Additive (G2Pi i) ≃+ Unit) := by
  obtain ⟨e⟩ := nonempty_g2Pi_addEquiv_suPi hi
  have : Subsingleton (Additive (G2Pi i)) := e.toEquiv.subsingleton
  exact ⟨addEquivUnitOfSubsingleton _⟩

/-- `π₁(G₂) = 0`. -/
theorem g2Pi_one : Nonempty (Additive (G2Pi 1) ≃+ Unit) :=
  g2Pi_unit_of_subsingleton (by norm_num) (subsingleton_suPi_three_of_le_two (by norm_num))

/-- `π₂(G₂) = 0`. -/
theorem g2Pi_two : Nonempty (Additive (G2Pi 2) ≃+ Unit) :=
  g2Pi_unit_of_subsingleton (by norm_num) (subsingleton_suPi_three_of_le_two le_rfl)

/-- `π₃(G₂) ≅ ℤ`, from `π₃(SU(3)) ≅ ℤ`. -/
theorem g2Pi_three : Nonempty (Additive (G2Pi 3) ≃+ ℤ) := by
  obtain ⟨e⟩ := nonempty_g2Pi_addEquiv_suPi (i := 3) (by norm_num)
  obtain ⟨e'⟩ := suPi_three (n := 3) (by norm_num)
  exact ⟨e.trans e'⟩

/-- `π₄(G₂) = 0`, from `π₄(SU(3)) = 0`. -/
theorem g2Pi_four : Nonempty (Additive (G2Pi 4) ≃+ Unit) := by
  obtain ⟨e⟩ := nonempty_g2Pi_addEquiv_suPi (i := 4) le_rfl
  obtain ⟨e'⟩ := suPi_four (n := 3) le_rfl
  exact ⟨e.trans e'⟩

/-- Tensoring a group isomorphic to `ℤ` with a ring `R` gives `R`. -/
theorem nonempty_tensor_of_int {G : Type*} [AddCommGroup G] (R : Type*) [CommRing R]
    (h : Nonempty (G ≃+ ℤ)) : Nonempty (TensorProduct ℤ G R ≃+ R) := by
  obtain ⟨e⟩ := h
  exact ⟨(TensorProduct.congr e.toIntLinearEquiv (LinearEquiv.refl ℤ R) ≪≫ₗ
    TensorProduct.lid ℤ R).toAddEquiv⟩

/-- Tensoring the group `0` with a ring gives `0`. -/
theorem nonempty_tensor_of_unit {G : Type*} [AddCommGroup G] (R : Type*) [CommRing R]
    (h : Nonempty (G ≃+ Unit)) : Nonempty (TensorProduct ℤ G R ≃+ Unit) := by
  obtain ⟨e⟩ := h
  have : Subsingleton G := e.toEquiv.subsingleton
  have h0 (x : TensorProduct ℤ G R) : x = 0 := by
    induction x using TensorProduct.inductionOn with
    | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  have : Subsingleton (TensorProduct ℤ G R) := ⟨fun x y ↦ (h0 x).trans (h0 y).symm⟩
  exact ⟨addEquivUnitOfSubsingleton _⟩

/-- Completing at `p` a group isomorphic to `ℤ` gives `ℤ_[p]`. -/
theorem nonempty_tensor_padic_of_int {G : Type*} [AddCommGroup G] (p : ℕ) [Fact p.Prime]
    (h : Nonempty (G ≃+ ℤ)) : Nonempty (TensorProduct ℤ G ℤ_[p] ≃+ ℤ_[p]) :=
  nonempty_tensor_of_int ℤ_[p] h

/-- Completing at `p` the group `0` gives `0`. -/
theorem nonempty_tensor_padic_of_unit {G : Type*} [AddCommGroup G] (p : ℕ) [Fact p.Prime]
    (h : Nonempty (G ≃+ Unit)) : Nonempty (TensorProduct ℤ G ℤ_[p] ≃+ Unit) :=
  nonempty_tensor_of_unit ℤ_[p] h

end AtlasOfSpheres
