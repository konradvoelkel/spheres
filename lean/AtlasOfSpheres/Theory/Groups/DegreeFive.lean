import AtlasOfSpheres.Theory.Groups.ClassicalGroupsValues
import AtlasOfSpheres.Theory.Groups.SpinCover
import AtlasOfSpheres.Theory.Classical.SecondStem

/-!
# `π₅` of `SO(3)`, `SO(4)`, `SO(5)` and `Sp(2)` from `π₅(S³) ≠ 0`

The four cells of the groups' atlases in degree `5` need one fact about spheres,
`π₅(S³) ≠ 0`, the second stem's piece, proved in
`CoverProducts.not_subsingleton_spherePi_three_five`. Given it,
`π₅(S³) ≅ ℤ/2` (`SecondStem.nonempty_spherePi_three_five_addEquiv_zmod_two_iff`), and:

* `π₅(SO(3)) ≅ π₅(S³)`, by the double cover `S³ → SO(3)` (`soPi_three`);
* `π₅(SO(4)) ≅ π₅(S³)²`, by `SO(4) ≅ S³ × SO(3)` (`soPi_four`);
* `π₅(Sp(2)) ≅ π₅(S³)`, since `Sp(1) → Sp(2)` is `6`-connected (`spPi_low`);
* `π₅(SO(5)) ≅ π₅(Sp(2))`, by the double cover `Sp(2) → SO(5)` (`spinCoverSp_bijective`).

Each statement takes `π₅(S³) ≠ 0` as its hypothesis, so the file does not depend on its proof; the
atlas cells apply them to it (`SecondStemValue.lean`), one line each.

## Main results

* `soPi_three_five_of`, `soPi_four_five_of`, `soPi_five_five_of`, `spPi_two_five_of`.

## Generality

Degree `5` only, as the cells are stated. The reductions to `S³` hold in every degree `i ≥ 2`
(`soPi_three`, `soPi_four`, `spinCoverSp_bijective`) and, for `Sp(n)`, in degrees `i ≤ 5`
(`spPi_low`); the degree enters only through the value of `π₅(S³)`.

## References

* M. Kervaire, *Some nonstable homotopy groups of Lie groups*, Illinois J. Math. 4 (1960), and
  M. Mimura, H. Toda, *Homotopy groups of SU(3), SU(4) and Sp(2)*, J. Math. Kyoto Univ. 3 (1964):
  the values, cited by the atlas (not read for this file).
-/

namespace AtlasOfSpheres

/-- `π₅(S³) ≅ ℤ/2` from `π₅(S³) ≠ 0`. -/
lemma spherePi_three_five_of (h : ¬ Subsingleton (SpherePi 3 5)) :
    Nonempty (Additive (SpherePi 3 5) ≃+ ZMod 2) :=
  SecondStem.nonempty_spherePi_three_five_addEquiv_zmod_two_iff.2 h

/-- **`π₅(SO(3)) ≅ ℤ/2`, given `π₅(S³) ≠ 0`.** -/
theorem soPi_three_five_of (h : ¬ Subsingleton (SpherePi 3 5)) :
    Nonempty (Additive (SOPi 3 5) ≃+ ZMod 2) := by
  obtain ⟨e⟩ := soPi_three (i := 5) (by norm_num)
  obtain ⟨f⟩ := spherePi_three_five_of h
  exact ⟨e.trans f⟩

/-- **`π₅(SO(4)) ≅ ℤ/2 × ℤ/2`, given `π₅(S³) ≠ 0`.** -/
theorem soPi_four_five_of (h : ¬ Subsingleton (SpherePi 3 5)) :
    Nonempty (Additive (SOPi 4 5) ≃+ ZMod 2 × ZMod 2) := by
  obtain ⟨e⟩ := soPi_four (i := 5) (by norm_num)
  obtain ⟨f⟩ := spherePi_three_five_of h
  exact ⟨e.trans (AddEquiv.prodCongr f f)⟩

/-- **`π₅(Sp(2)) ≅ ℤ/2`, given `π₅(S³) ≠ 0`.** -/
theorem spPi_two_five_of (h : ¬ Subsingleton (SpherePi 3 5)) :
    Nonempty (Additive (CompactSpPi 2 5) ≃+ ZMod 2) := by
  obtain ⟨e⟩ := spPi_low (n := 2) (i := 5) (by norm_num) le_rfl
  obtain ⟨f⟩ := spherePi_three_five_of h
  exact ⟨e.trans f⟩

/-- **`π₅(SO(5)) ≅ ℤ/2`, given `π₅(S³) ≠ 0`**, through the double cover `Sp(2) → SO(5)`. -/
theorem soPi_five_five_of (h : ¬ Subsingleton (SpherePi 3 5)) :
    Nonempty (Additive (SOPi 5 5) ≃+ ZMod 2) := by
  obtain ⟨e⟩ := spPi_two_five_of h
  let c := AddEquiv.ofBijective _ (spinCoverSp_bijective 2 5 5 (Or.inr ⟨rfl, rfl⟩) (by norm_num))
  exact ⟨c.symm.trans e⟩

end AtlasOfSpheres
