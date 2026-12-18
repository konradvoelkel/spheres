import AtlasOfSpheres.Theory.MilnorWitt.MilnorUnramified

/-!
# `KM`: unramified Milnor K-theory, on the smooth schemes with flat morphisms

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The atlas's sheaf `𝐊^M_n` (Konrad, 2026-12-11): `KM k n` is Morel's unramified sheaf of Milnor
K-theory on the smooth `k`-schemes with the flat morphisms, his Proposition 1.8
(*`𝔸¹`-algebraic topology over a field*, §1.1), for `n ≥ 0`, and the zero sheaf for `n < 0`. For
`n ≥ 0` it is the sheaf of `UnramifiedSheaf.lean` for the theory `milnorTheory n` of
`MilnorUnramified.lean` (`KM_natCast`): its sections over `X` are the families of classes of `K^M_n`
at the generic points of `X` with residue zero at the points of codimension one
(`mem_sections_milnorTheory_iff`), restricted along the maps of residue fields. Its sections over
`Spec k` are TauCeti's Milnor K-group `K^M_n(k)` (`KM.sectionsEquiv`), and these are what the
atlas's values over a field denote.

The sheaf on the smooth schemes with all morphisms (Morel's Theorem 1.11) is `KMSm k n` of
`SmKTheory.lean`, for a perfect field `k`. The atlas's statements about sheaves on all morphisms use
it. On the flat morphisms it is `KM k n` (`restrictFlatKMSmIso`).
-/

universe u

open CategoryTheory AlgebraicGeometry TauCeti


noncomputable section

namespace AtlasOfSpheres

variable (k : Type u) [Field k]

/-- **Unramified Milnor K-theory** `𝐊^M_n` of a field `k`, for every integer `n`: Morel's
unramified sheaf on the smooth `k`-schemes with the flat morphisms (his Proposition 1.8, the sheaf
of `milnorTheory n`) for `n ≥ 0`, and zero for `n < 0`. A real definition. -/
def KM : ℤ → FlatAbSheaf k
  | Int.ofNat n => (milnorTheory n).sheaf k
  | Int.negSucc _ => FlatAbSheaf.zero k

theorem KM_natCast (n : ℕ) : KM k (n : ℤ) = (milnorTheory n).sheaf k :=
  rfl

/-- In negative degrees `KM` is zero. -/
theorem KM_of_neg {n : ℤ} (h : n < 0) : KM k n = FlatAbSheaf.zero k := by
  obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero h
  rfl

/-- **The sections of `KM` over `Spec k` are the Milnor K-group** `K^M_n(k)` of TauCeti: a point
has no point of codimension one, so every class of the field `k` is unramified. -/
def KM.sectionsEquiv (n : ℕ) : (KM k (n : ℤ)).sections ≃+ MilnorK.degree k n :=
  show ((milnorTheory n).sheaf k).sections ≃+ (milnorTheory n).obj k from
    (milnorTheory n).sectionsEquiv k

/-- In negative degrees the sections are trivial. -/
instance (m : ℕ) : Unique (KM k (Int.negSucc m)).sections :=
  inferInstanceAs (Unique (FlatAbSheaf.zero k).sections)

end AtlasOfSpheres

end
