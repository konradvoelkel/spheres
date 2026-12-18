import AtlasOfSpheres.Theory.Motivic.SmoothNisnevich
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Category.Grp.Kernels

/-!
# Localized sheaves: `F ⊗ A`, `F[1/n]`, `F ⊗ ℚ` and the `n`-torsion of `F`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For a Nisnevich sheaf `F` of abelian groups on smooth `k`-schemes and an abelian group `A`,
`AbSheaf.tensor F A` is the sheaf associated to the presheaf `U ↦ F(U) ⊗_ℤ A`
(`AbSheaf.tensorPresheaf`). With `A = ℤ[1/n]` (`Localization.Away (n : ℤ)`) this is `F[1/n]`, with
`A = ℚ` it is `F ⊗ ℚ`: the statements of the atlas with the characteristic inverted and the
rationalized ones are about these sheaves. `AbSheaf.torsion F n` is the kernel of multiplication by
`n`.

Checks that the definition is the intended one: `F ⊗ ℤ ≅ F` (`AbSheaf.tensorIntIso`), and tensoring
with a group in which every element is zero gives the zero sheaf
(`AbSheaf.isZero_tensor_of_subsingleton`).

Not here: that the sections of `F ⊗ A` over a field are `F(k) ⊗ A` (every Nisnevich covering of
the spectrum of a field splits, so the presheaf and its sheaf have the same sections there). The
atlas states an item on the level of sections as `F(k) ⊗ A`, and an item on the level of sheaves
with `AbSheaf.tensor`.
-/

universe u

open CategoryTheory Limits Opposite TensorProduct

noncomputable section

namespace AtlasOfSpheres

namespace AbSheaf

variable {k : Type u} [CommRing k]

/-- The presheaf `U ↦ F(U) ⊗_ℤ A` on smooth `k`-schemes. -/
def tensorPresheaf (F : AbSheaf k) (A : Type) [AddCommGroup A] :
    (SmSite (AlgebraicGeometry.Spec (CommRingCat.of k)))ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (F.obj.obj U ⊗[ℤ] A)
  map f := AddCommGrpCat.ofHom
    (TensorProduct.map (F.obj.map f).hom.toIntLinearMap LinearMap.id).toAddMonoidHom
  map_id U := by
    ext x
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  map_comp f g := by
    ext x
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]

/-- `F ⊗ A`: the sheaf associated to `U ↦ F(U) ⊗_ℤ A`, for a sheaf `F` of abelian groups and an
abelian group `A`. `F[1/n]` is `F ⊗ ℤ[1/n]` and the rationalization is `F ⊗ ℚ`. -/
def tensor (F : AbSheaf k) (A : Type) [AddCommGroup A] : AbSheaf k :=
  (presheafToSheaf _ _).obj (tensorPresheaf F A)

/-- The `n`-torsion of `F`: the kernel of multiplication by `n`. -/
def torsion (F : AbSheaf k) (n : ℕ) : AbSheaf k := kernel (n • 𝟙 F)

/-- The presheaf `U ↦ F(U) ⊗ ℤ` is the presheaf `F`. -/
def tensorPresheafIntIso (F : AbSheaf k) : tensorPresheaf F ℤ ≅ F.obj :=
  NatIso.ofComponents
    (fun U ↦ (TensorProduct.rid ℤ (F.obj.obj U)).toAddEquiv.toAddCommGrpIso)
    (fun {U V} f ↦ by
      ext x
      induction x using TensorProduct.inductionOn with
      | tmul a b =>
        change b • (F.obj.map f).hom a = (F.obj.map f).hom (b • a)
        exact (map_zsmul _ _ _).symm
      | add x y hx hy =>
        exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm))

/-- `F ⊗ ℤ ≅ F`. -/
def tensorIntIso (F : AbSheaf k) : tensor F ℤ ≅ F :=
  (presheafToSheaf _ _).mapIso (tensorPresheafIntIso F) ≪≫
    asIso ((sheafificationAdjunction _ AddCommGrpCat.{u}).counit.app F)

/-- Tensoring with a group with one element gives the zero sheaf. -/
theorem isZero_tensor_of_subsingleton (F : AbSheaf k) (A : Type) [AddCommGroup A]
    [Subsingleton A] : IsZero (tensor F A) := by
  have h : IsZero (tensorPresheaf F A) := by
    refine Functor.isZero _ fun U ↦ ?_
    have : Subsingleton (F.obj.obj U ⊗[ℤ] A) := by
      refine subsingleton_of_forall_eq 0 fun x ↦ ?_
      induction x using TensorProduct.inductionOn with
      | tmul a b => rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    exact AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (F.obj.obj U ⊗[ℤ] A))
  exact (presheafToSheaf _ AddCommGrpCat.{u}).map_isZero h

end AbSheaf

end AtlasOfSpheres
