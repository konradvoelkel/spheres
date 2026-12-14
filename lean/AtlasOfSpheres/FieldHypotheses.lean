import AtlasOfSpheres.Core
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Hypotheses on the base field

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib only,
no `sorry`, no axioms beyond the standard three.

For which fields the hypotheses on the base field that the atlas's statements use hold. The
definitions are in `Core.lean`; the arguments here are elementary and not taken from a source.

* `ContainsQuadClosedSubfield.of_ringHom`: the property passes to field extensions.
* `containsQuadClosedSubfield_of_isAlgClosed`, `Complex.containsQuadClosedSubfield`: it holds for
  an algebraically closed field, and so for `ℂ`.
* `ContainsQuadClosedSubfield.isSquare_neg_one`: it makes `-1` a square, so it fails for `ℝ` and
  for `ℚ` (`not_containsQuadClosedSubfield_real`, `not_containsQuadClosedSubfield_rat`).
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

end AtlasOfSpheres
