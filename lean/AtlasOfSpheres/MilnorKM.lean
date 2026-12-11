import AtlasOfSpheres.MilnorSheaf
import Mathlib.Algebra.Category.Grp.Zero

/-!
# `KM`: unramified Milnor K-theory, on the smooth schemes with flat morphisms

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The atlas's sheaf `𝐊^M_n` (Konrad, 2026-12-11): `KM k n` is Morel's unramified sheaf of Milnor
K-theory on the smooth `k`-schemes with the flat morphisms, his Proposition 1.8
(*`𝔸¹`-algebraic topology over a field*, §1.1; `unramifiedMilnorSheaf` of `MilnorSheaf.lean`), for
`n ≥ 0`, and the zero sheaf for `n < 0`. Its sections over `Spec k` are TauCeti's Milnor K-group
`K^M_n(k)` (`KM.sectionsEquiv`), and these are what the atlas's values over a field denote.

This is not yet the sheaf on the smooth schemes with all morphisms (Morel's Theorem 1.11): the
restriction along closed immersions needs his axiom (A4), which is not proved (see
`MilnorSpecialization.lean`). The atlas's statements about sheaves on all morphisms use the
placeholder `KMSm` of `Core.lean` for that extension. No link between `KMSm` and `KM` is stated.

* `FlatAbSheaf k`: the Nisnevich sheaves of abelian groups on the smooth `k`-schemes with flat
  morphisms; `FlatAbSheaf.sections`, the sections over `Spec k`; `FlatAbSheaf.zero`.
* `KM k n`, `KM_natCast`, `KM_of_neg`.
* `KM.sectionsEquiv k n : (KM k n).sections ≃+ MilnorK.degree k n`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

/-! ### Sheaves on the smooth schemes with flat morphisms -/

/-- Nisnevich sheaves of abelian groups on the smooth `k`-schemes with the flat morphisms. -/
abbrev FlatAbSheaf (k : Type u) [Field k] : Type (u + 1) :=
  Sheaf (smFlatNisnevichTopology (Spec (CommRingCat.of k))) AddCommGrpCat.{u}

/-- The base scheme as a smooth scheme over itself. -/
def smFlatBase (S : Scheme.{u}) : SmFlat S :=
  MorphismProperty.Over.mk @Flat (𝟙 S) (inferInstanceAs (Smooth (𝟙 S)))

namespace FlatAbSheaf

variable {k : Type u} [Field k]

/-- The sections over `Spec k`. -/
def sections (F : FlatAbSheaf k) : Type u := F.obj.obj (op (smFlatBase _))

/-- The group structure on the sections over `Spec k`. -/
instance sectionsGroup (F : FlatAbSheaf k) : AddCommGroup F.sections :=
  inferInstanceAs (AddCommGroup (F.obj.obj (op (smFlatBase _))))

variable (k) in
/-- The zero sheaf. -/
def zero : FlatAbSheaf k :=
  ⟨(Functor.const _).obj (AddCommGrpCat.of PUnit.{u + 1}),
    Presheaf.isSheaf_of_isTerminal _ (AddCommGrpCat.isZero_of_subsingleton _).isTerminal⟩

instance : Unique (zero k).sections := inferInstanceAs (Unique PUnit.{u + 1})

end FlatAbSheaf

/-! ### `KM` -/

variable (k : Type u) [Field k]

/-- **Unramified Milnor K-theory** `𝐊^M_n` of a field `k`, for every integer `n`: Morel's
unramified sheaf on the smooth `k`-schemes with the flat morphisms (his Proposition 1.8,
`unramifiedMilnorSheaf`) for `n ≥ 0`, and zero for `n < 0`. A real definition. -/
def KM : ℤ → FlatAbSheaf k
  | Int.ofNat n => unramifiedMilnorSheaf k n
  | Int.negSucc _ => FlatAbSheaf.zero k

theorem KM_natCast (n : ℕ) : KM k (n : ℤ) = unramifiedMilnorSheaf k n :=
  rfl

theorem KM_negSucc (m : ℕ) : KM k (Int.negSucc m) = FlatAbSheaf.zero k :=
  rfl

/-- In negative degrees `KM` is zero. -/
theorem KM_of_neg {n : ℤ} (h : n < 0) : KM k n = FlatAbSheaf.zero k := by
  obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero h
  rfl

instance : Subsingleton (Spec (CommRingCat.of k)) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum k))

/-- The function field of `Spec k` is `k`. -/
def functionFieldSpecEquiv : k ≃+* (Spec (CommRingCat.of k)).functionField :=
  (IsLocalization.atUnits (CommRingCat.of k) (nonZeroDivisors (CommRingCat.of k))
    (S := (Spec (CommRingCat.of k)).functionField) fun _ hx ↦
      (isUnit_iff_ne_zero (G₀ := k)).2 (nonZeroDivisors.ne_zero hx)).toRingEquiv

/-- **The sections of `KM` over `Spec k` are the Milnor K-group** `K^M_n(k)` of TauCeti: a point
has no point of codimension one, so every class of the function field `k` is unramified. -/
def KM.sectionsEquiv (n : ℕ) : (KM k (n : ℤ)).sections ≃+ MilnorK.degree k n :=
  ((unramifiedMilnorSectionsEquiv (Spec (CommRingCat.of k)) n).trans
    ((AddEquiv.addSubgroupCongr (unramifiedMilnorK_eq_top (Spec (CommRingCat.of k)) n)).trans
      AddSubgroup.topEquiv)).trans
    (AddEquiv.ofBijective
      (MilnorK.degreeMap (functionFieldSpecEquiv k).symm.toRingHom n).toAddMonoidHom
      (degreeMap_bijective _ (functionFieldSpecEquiv k).symm.bijective n))

/-- In negative degrees the sections are trivial. -/
instance (m : ℕ) : Unique (KM k (Int.negSucc m)).sections :=
  inferInstanceAs (Unique (FlatAbSheaf.zero k).sections)

end AtlasOfSpheres

end
