import AtlasOfSpheres.Theory.MilnorWitt.MilnorKM
import AtlasOfSpheres.Theory.MilnorWitt.MilnorWittToMilnor
import AtlasOfSpheres.Theory.MilnorWitt.MilnorWittSheaf

/-!
# The map of unramified sheaves from Milnor–Witt to Milnor K-theory

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`kmwToKM k n : KMW k n ⟶ KM k n`, for every integer `n`: the map of sheaves on the smooth
`k`-schemes with the flat morphisms that is, at every generic point, the map
`K^{MW}_n → K^M_n` of the residue field with `[a] ↦ {a}` and `η ↦ 0` (Morel, *`𝔸¹`-algebraic
topology over a field*, Remark 2.2; `MilnorWittToMilnor.lean`). It exists because that map carries
Morel's residue to the residue of Milnor K-theory, so unramified classes go to unramified classes,
and because it is natural in the field (`UnramifiedTheory.sheafHom`). For `n < 0` it is zero, as
`KM k n` is.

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

variable (k : Type u) [Field k]

/-- **The map `𝐊^{MW}_n → 𝐊^M_n` of unramified sheaves**, for every integer `n`: on the generic
points the map `K^{MW}_n → K^M_n` that sends `[a]` to `{a}` and `η` to zero (Morel, Remark 2.2);
zero for `n < 0`, where `𝐊^M_n` is zero. -/
def kmwToKM : (n : ℤ) → (KMW k n ⟶ KM k n)
  | Int.ofNat n => UnramifiedTheory.sheafHom (T := milnorWittTheory (n : ℤ))
      (T' := milnorTheory n) k (fun F _ ↦ MilnorWittK.degreeToMilnor F n)
      (fun φ x ↦ MilnorWittK.degreeToMilnor_degreeMap φ n x)
      fun v _ ↦ degreeToMilnor_mem_milnorUnramified v
  | Int.negSucc _ => 0

/-- On the sections over a smooth scheme it is, at every generic point, the map
`K^{MW}_n → K^M_n` of the residue field. -/
theorem kmwToKM_app_apply (n : ℕ) (X : SmFlat (Spec (CommRingCat.of k)))
    (α : (milnorWittTheory (n : ℤ)).sections X.left) (η : MinimalPoint X.left) :
    (show (milnorTheory n).sections X.left from (kmwToKM k (n : ℤ)).hom.app (op X) α).1 η =
      MilnorWittK.degreeToMilnor (X.left.residueField η) n (α.1 η) :=
  rfl

/-- A morphism of sheaves on the sections over `Spec k`. -/
def FlatAbSheaf.sectionsHom {F G : FlatAbSheaf k} (φ : F ⟶ G) : F.sections →+ G.sections :=
  (φ.hom.app (op (smFlatBase _))).hom

/-- **Over `Spec k` the map of sheaves is the map `K^{MW}_n(k) → K^M_n(k)`.** -/
theorem KM.sectionsEquiv_kmwToKM (n : ℕ) (α : (KMW k (n : ℤ)).sections) :
    KM.sectionsEquiv k n (FlatAbSheaf.sectionsHom k (kmwToKM k (n : ℤ)) α) =
      MilnorWittK.degreeToMilnor k n (KMW.sectionsEquiv k (n : ℤ) α) := by
  exact (MilnorWittK.degreeToMilnor_degreeMap
    (UnramifiedTheory.residueFieldSpecEquiv k).symm.toRingHom n
    ((show (milnorWittTheory (n : ℤ)).sections (Spec (CommRingCat.of k)) from α).1 default)).symm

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
