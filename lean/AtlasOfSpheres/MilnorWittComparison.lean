import AtlasOfSpheres.MilnorWittToMilnor
import AtlasOfSpheres.MilnorWittSheaf

/-!
# The map of unramified sheaves from Milnor–Witt to Milnor K-theory

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`kmwToKM k n : KMW k n ⟶ KM k n`, for every integer `n`: the map of sheaves on the smooth
`k`-schemes with the flat morphisms that is, at every generic point, the map
`K^{MW}_n → K^M_n` of the residue field with `[a] ↦ {a}` and `η ↦ 0` (Morel, *`𝔸¹`-algebraic
topology over a field*, Remark 2.2; `MilnorWittToMilnor.lean`). It exists because that map carries
Morel's residue to the residue of Milnor K-theory, so unramified classes go to unramified classes
(`milnorWittSectionsToMilnor`), and because it is natural in the field
(`milnorWittSectionsToMilnor_sectionsMap`). For `n < 0` it is zero, as `KM k n` is.

Over `Spec k`: under `KMW.sectionsEquiv` and `KM.sectionsEquiv` it is the map
`K^{MW}_n(k) → K^M_n(k)` (`KM.sectionsEquiv_kmwToKM`), so it is surjective there with kernel
`η K^{MW}_{n+1}(k)` (`sectionsHom_kmwToKM_surjective`, `sectionsHom_kmwToKM_eq_zero_iff`).

Not here: that the map of sheaves is an epimorphism with kernel `η 𝐊^{MW}_{n+1}`, that is, the
exact sequence `𝐊^{MW}_{n+1} → 𝐊^{MW}_n → 𝐊^M_n → 0` of sheaves. On the sections over a smooth
scheme it asks for unramified lifts of unramified classes, which the statements about fields do
not give; multiplication by `η` as a map of sheaves is not defined here either.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti IsLocalRing
open TauCeti.AlgebraicGeometry.Scheme

open scoped WithZero


noncomputable section

namespace AtlasOfSpheres

/-! ### On the unramified sections -/

/-- **The map from the unramified sections of Milnor–Witt K-theory to those of Milnor
K-theory** over a scheme: at every generic point the map `K^{MW}_n → K^M_n` of the residue
field. -/
def milnorWittSectionsToMilnor (X : Scheme.{u}) (n : ℕ) :
    (milnorWittTheory (n : ℤ)).sections X →+ unramifiedMilnorSections X n where
  toFun α := ⟨fun η ↦ MilnorWittK.degreeToMilnor (X.residueField η) n (α.1 η),
    fun η y hy h hne ↦ degreeToMilnor_mem_milnorUnramified _ (α.2 η y hy h hne)⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)

@[simp]
theorem coe_milnorWittSectionsToMilnor (X : Scheme.{u}) (n : ℕ)
    (α : (milnorWittTheory (n : ℤ)).sections X) (η : MinimalPoint X) :
    (milnorWittSectionsToMilnor X n α :
        ∀ η : MinimalPoint X, MilnorK.degree (X.residueField η) n) η =
      MilnorWittK.degreeToMilnor (X.residueField η) n (α.1 η) :=
  rfl

/-- The maps on sections commute with the restrictions. -/
theorem milnorWittSectionsToMilnor_sectionsMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : KeepsCodimLEOnePoints f) (n : ℕ) (α : (milnorWittTheory (n : ℤ)).sections Y) :
    milnorWittSectionsToMilnor X n ((milnorWittTheory (n : ℤ)).sectionsMap f hf α) =
      unramifiedMilnorSectionsMap f hf n (milnorWittSectionsToMilnor Y n α) :=
  Subtype.ext (funext fun η ↦ MilnorWittK.degreeToMilnor_degreeMap (f.residueFieldMap η).hom n _)

variable (k : Type u) [Field k]

/-- The map of presheaves on the smooth schemes over `k` with the flat morphisms. -/
def milnorWittPresheafToMilnor (n : ℕ) :
    (milnorWittTheory (n : ℤ)).presheaf k ⟶ unramifiedMilnorPresheaf k n where
  app X := AddCommGrpCat.ofHom (milnorWittSectionsToMilnor X.unop.left n)
  naturality _ _ f := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun α ↦
    milnorWittSectionsToMilnor_sectionsMap f.unop.left (SmFlat.keepsCodimLEOnePoints k f.unop) n α)

/-! ### The map of sheaves -/

/-- **The map `𝐊^{MW}_n → 𝐊^M_n` of unramified sheaves**, for every integer `n`: on the generic
points the map `K^{MW}_n → K^M_n` that sends `[a]` to `{a}` and `η` to zero (Morel, Remark 2.2);
zero for `n < 0`, where `𝐊^M_n` is zero. -/
def kmwToKM : (n : ℤ) → (KMW k n ⟶ KM k n)
  | Int.ofNat n => ObjectProperty.homMk (milnorWittPresheafToMilnor k n)
  | Int.negSucc _ => 0

theorem kmwToKM_natCast (n : ℕ) :
    kmwToKM k (n : ℤ) = ObjectProperty.homMk (milnorWittPresheafToMilnor k n) :=
  rfl

/-- A morphism of sheaves on the sections over `Spec k`. -/
def FlatAbSheaf.sectionsHom {F G : FlatAbSheaf k} (φ : F ⟶ G) : F.sections →+ G.sections :=
  (φ.hom.app (op (smFlatBase _))).hom

set_option backward.isDefEq.respectTransparency.types false in
/-- **Over `Spec k` the map of sheaves is the map `K^{MW}_n(k) → K^M_n(k)`.** -/
theorem KM.sectionsEquiv_kmwToKM (n : ℕ) (α : (KMW k (n : ℤ)).sections) :
    KM.sectionsEquiv k n (FlatAbSheaf.sectionsHom k (kmwToKM k (n : ℤ)) α) =
      MilnorWittK.degreeToMilnor k n (KMW.sectionsEquiv k (n : ℤ) α) := by
  let α' : (milnorWittTheory (n : ℤ)).sections (Spec (CommRingCat.of k)) := α
  change MilnorK.degreeMap (functionFieldSpecEquiv k).symm.toRingHom n
      (MilnorK.degreeMap (functionFieldEquivResidueField _).symm.toRingHom n
        (MilnorWittK.degreeToMilnor _ n (α'.1 default))) =
    MilnorWittK.degreeToMilnor k n
      (MilnorWittK.degreeMap (UnramifiedTheory.residueFieldSpecEquiv k).symm.toRingHom (n : ℤ)
        (α'.1 default))
  rw [← MilnorWittK.degreeToMilnor_degreeMap, ← MilnorWittK.degreeToMilnor_degreeMap]
  refine congrArg _ (Subtype.ext ?_)
  change MilnorWittK.map _ (MilnorWittK.map _ _) = MilnorWittK.map _ _
  rw [MilnorWittK.map_map]
  rfl

/-- **Over `Spec k` the map of sheaves is surjective.** -/
theorem sectionsHom_kmwToKM_surjective (n : ℕ) :
    Function.Surjective (FlatAbSheaf.sectionsHom k (kmwToKM k (n : ℤ))) := by
  intro β
  obtain ⟨x, hx⟩ := MilnorWittK.degreeToMilnor_surjective n (KM.sectionsEquiv k n β)
  refine ⟨(KMW.sectionsEquiv k (n : ℤ)).symm x, (KM.sectionsEquiv k n).injective ?_⟩
  rw [KM.sectionsEquiv_kmwToKM, AddEquiv.apply_symm_apply, hx]

/-- **Over `Spec k` the kernel of the map of sheaves is `η K^{MW}_{n+1}(k)`.** -/
theorem sectionsHom_kmwToKM_eq_zero_iff (n : ℕ) (α : (KMW k (n : ℤ)).sections) :
    FlatAbSheaf.sectionsHom k (kmwToKM k (n : ℤ)) α = 0 ↔
      ∃ y ∈ MilnorWittK.degree k ((n : ℤ) + 1),
        (KMW.sectionsEquiv k (n : ℤ) α : MilnorWittK k) = MilnorWittK.eta k * y := by
  rw [← MilnorWittK.degreeToMilnor_eq_zero_iff, ← KM.sectionsEquiv_kmwToKM,
    AddEquiv.map_eq_zero_iff]

/-- In negative degrees the map of sheaves is zero, as `𝐊^M_n` is. -/
theorem kmwToKM_negSucc (m : ℕ) : kmwToKM k (Int.negSucc m) = 0 :=
  rfl

end AtlasOfSpheres

end
