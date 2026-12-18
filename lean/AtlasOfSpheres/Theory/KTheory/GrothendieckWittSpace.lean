import AtlasOfSpheres.Theory.KTheory.HermitianR
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Basic
import TauCeti.Topology.Homotopy.MappingPath.Exact

/-!
# The Grothendieck–Witt space and the higher Grothendieck–Witt groups

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

* `diagNerve X`: the diagonal `[n] ↦ N_n(X_n)` of the levelwise nerve of a simplicial category,
  and `simplicialRealization X = |diagNerve X|` (Schlichting's topological realization of a
  simplicial category, arXiv:1209.0848v3, §4).
* `gwSpace 𝓔 x₀`: the Grothendieck–Witt space (4.2), the homotopy fibre of the realization of the
  map (4.1) `(wR• 𝓔)_h ⟶ wS• 𝓔` over the image of the base point `x₀` (p. 42, §4.4), and
  `GWGroup 𝓔 x₀ n = π_n` of it at the base point, with the constant path.

The base point is an argument: a symmetric space of `R₀ 𝓔`, in practice the zero form on the zero
object. For `n ≥ 1` the homotopy groups are groups and for `n ≥ 2` abelian; that `π_1` is abelian
too (the space is an infinite loop space, §4.5) is not proved here.
-/

open CategoryTheory Limits Opposite
open TauCeti TauCeti.CategoryTheory
open scoped Topology Simplicial

namespace AtlasOfSpheres

universe w v u

/-! ## The realization of a simplicial category -/

/-- **The diagonal of the levelwise nerve** of a simplicial category, `[n] ↦ N_n(X_n)`. -/
def diagNerve (X : SimplexCategoryᵒᵖ ⥤ Cat.{v, u}) : SSet.{max u v} :=
  Functor.diag SimplexCategoryᵒᵖ ⋙ Functor.uncurry.obj (X ⋙ nerveFunctor)

/-- The map of diagonal nerves of a map of simplicial categories. -/
def diagNerveMap {X Y : SimplexCategoryᵒᵖ ⥤ Cat.{v, u}} (α : X ⟶ Y) : diagNerve X ⟶ diagNerve Y :=
  Functor.whiskerLeft (Functor.diag SimplexCategoryᵒᵖ)
    (Functor.uncurry.map (Functor.whiskerRight α nerveFunctor))

/-- **The topological realization of a simplicial category**: `|[n] ↦ N_n(X_n)|`. -/
noncomputable abbrev simplicialRealization (X : SimplexCategoryᵒᵖ ⥤ Cat.{v, u}) :
    TopCat.{max u v} :=
  SSet.toTop.obj (diagNerve X)

/-- The realization of a map of simplicial categories. -/
noncomputable abbrev simplicialRealizationMap {X Y : SimplexCategoryᵒᵖ ⥤ Cat.{v, u}} (α : X ⟶ Y) :
    simplicialRealization X ⟶ simplicialRealization Y :=
  SSet.toTop.map (diagNerveMap α)

/-- The point of the realization given by an object of the category of `0`-simplices. -/
noncomputable def simplicialRealization.vertex (X : SimplexCategoryᵒᵖ ⥤ Cat.{v, u})
    (c : X.obj (op ⦋0⦌)) : simplicialRealization X :=
  SSet.toTopPoint (X := diagNerve X) (nerveEquiv.symm c)

/-! ## The Grothendieck–Witt space -/

variable {C : Type u} [Category.{v} C] [Preadditive C] (𝓔 : FormCategory C) [𝓔.w.IsMultiplicative]

/-- The realization of the map (4.1). -/
noncomputable abbrev gwForgetMap :
    simplicialRealization (hermitianR 𝓔) ⟶ simplicialRealization (waldhausenS 𝓔) :=
  simplicialRealizationMap (hermitianRForget 𝓔)

/-- The base point of `|(wR• 𝓔)_h|` given by a symmetric space of `R₀ 𝓔`. -/
noncomputable abbrev gwVertex (x₀ : (hermitianRForm 𝓔 0).SymmetricSpace) :
    simplicialRealization (hermitianR 𝓔) :=
  simplicialRealization.vertex (hermitianR 𝓔) x₀

/-- **The Grothendieck–Witt space** (4.2): the homotopy fibre of `|(wR• 𝓔)_h| → |wS• 𝓔|` over the
image of the base point. -/
noncomputable abbrev gwSpace (x₀ : (hermitianRForm 𝓔 0).SymmetricSpace) : Type (max u v) :=
  MappingPathFiber (gwForgetMap 𝓔).hom (gwForgetMap 𝓔 (gwVertex 𝓔 x₀))

/-- The base point of the Grothendieck–Witt space: `x₀` with the constant path. -/
noncomputable def gwSpace.basepoint (x₀ : (hermitianRForm 𝓔 0).SymmetricSpace) :
    gwSpace 𝓔 x₀ :=
  (TopCat.Hom.homotopyFiberBasepoint (gwForgetMap 𝓔) (gwVertex 𝓔 x₀)).val

/-- **The Grothendieck–Witt groups** `GW_n(𝓔) = π_n` of the Grothendieck–Witt space at its base
point (Schlichting, arXiv:1209.0848v3, §4.4, p. 42); written additively. -/
def GWGroup (x₀ : (hermitianRForm 𝓔 0).SymmetricSpace) (n : ℕ) : Type (max u v) :=
  Additive (π_ n (gwSpace 𝓔 x₀) (gwSpace.basepoint 𝓔 x₀))

noncomputable instance (x₀ : (hermitianRForm 𝓔 0).SymmetricSpace) (n : ℕ) :
    AddGroup (GWGroup 𝓔 x₀ (n + 1)) :=
  inferInstanceAs (AddGroup (Additive (π_ (n + 1) _ _)))

noncomputable instance (x₀ : (hermitianRForm 𝓔 0).SymmetricSpace) (n : ℕ) :
    AddCommGroup (GWGroup 𝓔 x₀ (n + 2)) :=
  inferInstanceAs (AddCommGroup (Additive (π_ (n + 2) _ _)))

end AtlasOfSpheres
