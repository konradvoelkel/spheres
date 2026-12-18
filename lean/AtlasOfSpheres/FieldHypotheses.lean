import AtlasOfSpheres.Core
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialGroup

/-!
# Hypotheses on the base field

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For which fields the hypotheses on the base field that the atlas's statements use hold. The
definitions are in `Core.lean`; the arguments here are elementary and not taken from a source.

* `ContainsQuadClosedSubfield.of_ringHom`: the property passes to field extensions.
* `containsQuadClosedSubfield_of_isAlgClosed`, `Complex.containsQuadClosedSubfield`: it holds for
  an algebraically closed field, and so for `ℂ`.
* `ContainsQuadClosedSubfield.isSquare_neg_one`: it makes `-1` a square, so it fails for `ℝ` and
  for `ℚ` (`not_containsQuadClosedSubfield_real`, `not_containsQuadClosedSubfield_rat`).
* `cohomologicalDimension_absoluteGaloisGroup_of_isSepClosed`: `cd k = 0` for a separably closed
  field, whose absolute Galois group is trivial.
* `finiteCdLevelFour_of_isSepClosed`, `Complex.finiteCdLevelFour`: `FiniteCdLevelFour` holds for a
  separably closed field, and so for `ℂ`; it fails for `ℝ` and `ℚ`, where `-1` is not a sum of
  squares (`not_finiteCdLevelFour_real`, `not_finiteCdLevelFour_rat`).
* `isLowDimensional_of_isSepClosed`, `Complex.isLowDimensional`: `IsLowDimensional` (`cd k ≤ 2`)
  holds for a separably closed field, and so for `ℂ`; `IsLowDimensional.cohomologicalDimensionAt_le`
  and `IsLowDimensional.cohomologicalDimension_ne_top`: it bounds the `p`-cohomological dimension
  at every prime, and the dimension is finite.

## Generality

The statements about the cohomological dimension use nothing of a field but its absolute Galois
group; they are stated for fields because the atlas's hypotheses are. The only fields for which
the two hypotheses on `cd k` are proved here are the separably closed ones (`cd k = 0`). The next
instances would be the finite fields (`cd k = 1`) and the `p`-adic fields (`cd k = 2`), which need
the cohomology of `\hat{ℤ}` and local class field theory.
-/

universe u v

namespace AtlasOfSpheres

/-- A field extension of a field with a quadratically closed subfield has one. -/
theorem ContainsQuadClosedSubfield.of_ringHom {k : Type u} {L : Type v} [Field k] [Field L]
    (f : k →+* L) (h : ContainsQuadClosedSubfield k) : ContainsQuadClosedSubfield L := by
  obtain ⟨K, hK⟩ := h
  refine ⟨K.map f, fun ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := Subfield.mem_map.mp hx
  obtain ⟨b, hb⟩ := hK ⟨a, ha⟩
  have hb' : a = (b : k) * b := congrArg Subtype.val hb
  exact ⟨⟨f b, Subfield.mem_map.mpr ⟨b, b.2, rfl⟩⟩, Subtype.ext (by simp [hb'])⟩

/-- An algebraically closed field contains a quadratically closed subfield: itself. -/
theorem containsQuadClosedSubfield_of_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k] :
    ContainsQuadClosedSubfield k := by
  refine ⟨⊤, fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ := IsAlgClosed.isSquare (x : k)
  exact ⟨⟨y, Subfield.mem_top y⟩, Subtype.ext hy⟩

/-- `ℂ` contains a quadratically closed subfield. -/
theorem _root_.Complex.containsQuadClosedSubfield : ContainsQuadClosedSubfield ℂ :=
  containsQuadClosedSubfield_of_isAlgClosed ℂ

/-- With a quadratically closed subfield, `-1` is a square. -/
theorem ContainsQuadClosedSubfield.isSquare_neg_one {k : Type u} [Field k]
    (h : ContainsQuadClosedSubfield k) : IsSquare (-1 : k) := by
  obtain ⟨K, hK⟩ := h
  simpa using (hK (-1)).map K.subtype

/-- `ℝ` contains no quadratically closed subfield: `-1` is not a square. -/
theorem not_containsQuadClosedSubfield_real : ¬ ContainsQuadClosedSubfield ℝ := fun h ↦
  absurd h.isSquare_neg_one.nonneg (by norm_num)

/-- `ℚ` contains no quadratically closed subfield: `-1` is not a square. -/
theorem not_containsQuadClosedSubfield_rat : ¬ ContainsQuadClosedSubfield ℚ := fun h ↦
  absurd h.isSquare_neg_one.nonneg (by norm_num)

/-! ### Cohomological dimension and level -/

/-- The absolute Galois group of a separably closed field has cohomological dimension `0`: it is
trivial. -/
theorem cohomologicalDimension_absoluteGaloisGroup_of_isSepClosed (k : Type u) [Field k]
    [IsSepClosed k] :
    TauCeti.cohomologicalDimension.{v} (Field.absoluteGaloisGroup k) = 0 := by
  have : Subsingleton (Field.absoluteGaloisGroup k) :=
    (TauCeti.absoluteGaloisGroupRestrictEquiv k).toEquiv.subsingleton
  refine nonpos_iff_eq_zero.mp ((TauCeti.cohomologicalDimension_le_iff _ 0).mpr ?_)
  intro q _ M _ _ _ _ _ _ i hi
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  infer_instance

/-- In a separably closed field `-1` is a square. -/
theorem isSquare_neg_one_of_isSepClosed (k : Type u) [Field k] [IsSepClosed k] :
    IsSquare (-1 : k) := by
  by_cases h : (2 : k) = 0
  · have h1 : (-1 : k) = 1 := neg_eq_of_add_eq_zero_left (by rw [one_add_one_eq_two, h])
    rw [h1]
    exact IsSquare.one
  · have : NeZero (2 : k) := ⟨h⟩
    exact IsSepClosed.isSquare (-1 : k)

/-- A separably closed field satisfies `FiniteCdLevelFour`. -/
theorem finiteCdLevelFour_of_isSepClosed (k : Type u) [Field k] [IsSepClosed k] :
    FiniteCdLevelFour k := by
  obtain ⟨a, ha⟩ := isSquare_neg_one_of_isSepClosed k
  refine ⟨⟨a, 0, 0, 0, by rw [ha]; ring⟩, ?_⟩
  rw [cohomologicalDimension_absoluteGaloisGroup_of_isSepClosed]
  exact ENat.zero_ne_top

/-- `ℂ` satisfies `FiniteCdLevelFour`. -/
theorem _root_.Complex.finiteCdLevelFour : FiniteCdLevelFour ℂ :=
  finiteCdLevelFour_of_isSepClosed ℂ

/-- A separably closed field is low-dimensional: `cd k = 0 ≤ 2`. -/
theorem isLowDimensional_of_isSepClosed (k : Type u) [Field k] [IsSepClosed k] :
    IsLowDimensional k := by
  rw [IsLowDimensional, cohomologicalDimension_absoluteGaloisGroup_of_isSepClosed]
  exact zero_le

/-- `ℂ` is low-dimensional. -/
theorem _root_.Complex.isLowDimensional : IsLowDimensional ℂ :=
  isLowDimensional_of_isSepClosed ℂ

/-- Over a low-dimensional field the `p`-cohomological dimension is at most `2` for every prime
`p`: `cd_p k ≤ cd k`. -/
theorem IsLowDimensional.cohomologicalDimensionAt_le {k : Type u} [Field k]
    (h : IsLowDimensional k) {p : ℕ} (hp : p.Prime) :
    TauCeti.cohomologicalDimensionAt.{0} p (Field.absoluteGaloisGroup k) ≤ 2 :=
  (TauCeti.cohomologicalDimensionAt_le_cohomologicalDimension p _ hp).trans h

/-- A low-dimensional field has finite cohomological dimension. -/
theorem IsLowDimensional.cohomologicalDimension_ne_top {k : Type u} [Field k]
    (h : IsLowDimensional k) :
    TauCeti.cohomologicalDimension.{0} (Field.absoluteGaloisGroup k) ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) h

/-- `ℝ` does not satisfy `FiniteCdLevelFour`: `-1` is not a sum of squares. -/
theorem not_finiteCdLevelFour_real : ¬ FiniteCdLevelFour ℝ := by
  rintro ⟨⟨a, b, c, d, h⟩, -⟩
  linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]

/-- `ℚ` does not satisfy `FiniteCdLevelFour`: `-1` is not a sum of squares. -/
theorem not_finiteCdLevelFour_rat : ¬ FiniteCdLevelFour ℚ := by
  rintro ⟨⟨a, b, c, d, h⟩, -⟩
  linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]

end AtlasOfSpheres
