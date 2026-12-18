import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import AtlasOfSpheres.Theory.KTheory.VectorBundleDuality
import AtlasOfSpheres.Theory.KTheory.VectorBundleQuasiIso

/-!
# The Grothendieck–Witt group and the Witt group, by generators and relations

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

Source: M. Schlichting, *Hermitian K-theory, derived equivalences and Karoubi's fundamental
theorem*, arXiv:1209.0848v3, Definition 1.39, pp. 25–26 (read 2026-12-15).

* `FormCategory`: the data of an exact category with weak equivalences and duality, inside an
  ambient additive category: the objects (`obj`), the duality, the weak equivalences and the
  conflations. Only data: the axioms of Definition 1.37 are not asked for.
* `FormCategory.GW0`, `FormCategory.W0`: the groups of Definition 1.39. The generators are the
  symmetric spaces `(X, φ)`: `φ : X ⟶ X^∨` a weak equivalence with `φ^∨ ∘ can = φ`. The relations
  are (1) the orthogonal sum, (2) restriction along a weak equivalence, (3) for `GW0` the metabolic
  relation and (3') for `W0` that metabolic spaces are zero. A relation is imposed whenever all the
  forms it names are symmetric spaces; under the axioms of Definition 1.37 they always are, so this
  is the definition of the source.
* `DualityData.shifted`: the shifted duality `[-, 𝟙[j]]` of cochain complexes as a `DualityData`.
* `sPerf X j`: the bounded complexes of vector bundles on `X`, the quasi-isomorphisms of complexes
  of `𝒪_X`-modules, the degreewise split conflations (Definition 1.5 and Example 1.6, p. 10) and
  the shifted duality (§9.1, p. 77). `GW0Shifted X j` and `WShifted X j` are `GW^{[j]}_0(X)` and
  `W^{[j]}(X)`.

The generators of Definition 1.39 are taken in the pretriangulated hull; bounded complexes are
already pretriangulated (Example 1.8, p. 10), so the complexes themselves are used.

Not here: that the axioms hold for `sPerf X j`. `DualPreservesQuasiIso` (that the dual of a
quasi-isomorphism of bounded complexes of vector bundles is one) is stated here and proved in
`DualQuasiIso.lean`. Functoriality, smallness and the sheaves are not here either.
-/

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

namespace AtlasOfSpheres

universe v u

/-! ## The shifted duality of complexes as a duality -/

namespace DualityData

variable {C : Type u} [Category.{v} C] [Preadditive C] (δ : DualityData C) (j : ℤ)

instance dualFunctor_additive : (δ.dualFunctor j).Additive where
  map_add {E F f g} := by
    ext n : 1
    change δ.D.map ((f + g).unop.f (-j - n)).op =
      δ.D.map (f.unop.f (-j - n)).op + δ.D.map (g.unop.f (-j - n)).op
    rw [unop_add, HomologicalComplex.add_f_apply, op_add, δ.D.map_add]

/-- **The shifted duality** `E ↦ [E, 𝟙[j]]` of cochain complexes, with `can`. -/
noncomputable def shifted : DualityData (CochainComplex C ℤ) where
  D := δ.dualFunctor j
  η := NatIso.ofComponents (δ.can j) fun f ↦ δ.can_naturality j f
  triangle E := δ.can_triangle j E

end DualityData

/-! ## Grothendieck–Witt and Witt groups of a category with weak equivalences and duality -/

/-- The data of an exact category with weak equivalences and duality (Schlichting,
arXiv:1209.0848v3, Definition 1.37), as a class of objects `obj` of an ambient additive category:
a duality, weak equivalences and conflations. The axioms are not part of the data. -/
structure FormCategory (C : Type u) [Category.{v} C] [Preadditive C] where
  /-- The objects of the exact category. -/
  obj : ObjectProperty C
  /-- The duality. -/
  duality : DualityData C
  /-- The weak equivalences. -/
  w : MorphismProperty C
  /-- The conflations. -/
  conf : ShortComplex C → Prop

namespace FormCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] (𝓔 : FormCategory C)

/-- A form: an object with a map to its dual. -/
abbrev Form : Type (max u v) := Σ X : C, X ⟶ 𝓔.duality.D.obj (op X)

/-- A symmetric space: `φ : X ⟶ X^∨` a weak equivalence with `φ^∨ ∘ can = φ`, `X` an object of
the exact category. -/
def IsSymmetricSpace (p : 𝓔.Form) : Prop :=
  𝓔.obj p.1 ∧ 𝓔.w p.2 ∧ 𝓔.duality.η.hom.app p.1 ≫ 𝓔.duality.D.map p.2.op = p.2

/-- The symmetric spaces. -/
def SymmetricSpace : Type (max u v) := {p : 𝓔.Form // 𝓔.IsSymmetricSpace p}

/-- The restriction `(X, g^∨ ψ g)` of a form `(Y, ψ)` along `g : X ⟶ Y`. -/
def restrict {X : C} (q : 𝓔.Form) (g : X ⟶ q.1) : 𝓔.Form :=
  ⟨X, g ≫ q.2 ≫ 𝓔.duality.D.map g.op⟩

/-- A symmetric space in the category of conflations (Definition 1.39 (3)): a conflation
`E₋₁ ↣ E₀ ↠ E₁` with weak equivalences `φ₋₁ : E₋₁ ⟶ E₁^∨`, `φ₀ : E₀ ⟶ E₀^∨`, `φ₁ : E₁ ⟶ E₋₁^∨`
forming a map to the dual sequence `E₁^∨ ↣ E₀^∨ ↠ E₋₁^∨`, with
`(φ₋₁, φ₀, φ₁) = (φ₁^∨ can, φ₀^∨ can, φ₋₁^∨ can)`. The fields ask for the first square and the first
two of these equations; the second square (`SymmetricConflation.comm₂₃`) and the third equation
(`SymmetricConflation.symm₃`) follow. -/
structure SymmetricConflation where
  /-- The conflation `E₋₁ ↣ E₀ ↠ E₁`. -/
  S : ShortComplex C
  conf : 𝓔.conf S
  obj₁ : 𝓔.obj S.X₁
  obj₂ : 𝓔.obj S.X₂
  obj₃ : 𝓔.obj S.X₃
  /-- `φ₋₁`. -/
  φ₁ : S.X₁ ⟶ 𝓔.duality.D.obj (op S.X₃)
  /-- `φ₀`. -/
  φ₂ : S.X₂ ⟶ 𝓔.duality.D.obj (op S.X₂)
  /-- `φ₁`. -/
  φ₃ : S.X₃ ⟶ 𝓔.duality.D.obj (op S.X₁)
  w₁ : 𝓔.w φ₁
  w₂ : 𝓔.w φ₂
  w₃ : 𝓔.w φ₃
  comm₁₂ : S.f ≫ φ₂ = φ₁ ≫ 𝓔.duality.D.map S.g.op
  symm₁ : φ₁ = 𝓔.duality.η.hom.app S.X₁ ≫ 𝓔.duality.D.map φ₃.op
  symm₂ : φ₂ = 𝓔.duality.η.hom.app S.X₂ ≫ 𝓔.duality.D.map φ₂.op

namespace SymmetricConflation

variable {𝓔} (M : 𝓔.SymmetricConflation)

/-- The third symmetry: by the triangle identity it is the dual of the first. -/
theorem symm₃ : M.φ₃ = 𝓔.duality.η.hom.app M.S.X₃ ≫ 𝓔.duality.D.map M.φ₁.op := by
  have h := 𝓔.duality.η.hom.naturality M.φ₃
  dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map,
    Functor.rightOp_obj, Functor.rightOp_map] at h
  rw [M.symm₁, op_comp, Functor.map_comp, ← Category.assoc, ← h, Category.assoc]
  exact ((congrArg (M.φ₃ ≫ ·) (𝓔.duality.triangle M.S.X₁)).trans (Category.comp_id _)).symm

/-- The second square: by the symmetries it is the dual of the first. -/
theorem comm₂₃ : M.S.g ≫ M.φ₃ = M.φ₂ ≫ 𝓔.duality.D.map M.S.f.op := by
  have h := 𝓔.duality.η.hom.naturality M.S.g
  dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map,
    Functor.rightOp_obj, Functor.rightOp_map] at h
  conv_lhs => rw [M.symm₃]
  conv_rhs => rw [M.symm₂]
  rw [← Category.assoc, h, Category.assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, ← op_comp, ← op_comp, M.comm₁₂]

/-- The middle form `(E₀, φ₀)` of a symmetric conflation. -/
def middle : 𝓔.Form := ⟨M.S.X₂, M.φ₂⟩

/-- The form `(E₋₁ ⊕ E₁, [[0, φ₁], [φ₋₁, 0]])` of a symmetric conflation. -/
noncomputable def hyperbolic [HasBinaryBiproducts C] : 𝓔.Form :=
  ⟨M.S.X₁ ⊞ M.S.X₃,
    biprod.desc (M.φ₁ ≫ 𝓔.duality.D.map (biprod.snd : M.S.X₁ ⊞ M.S.X₃ ⟶ M.S.X₃).op)
      (M.φ₃ ≫ 𝓔.duality.D.map (biprod.fst : M.S.X₁ ⊞ M.S.X₃ ⟶ M.S.X₁).op)⟩

end SymmetricConflation

variable [HasBinaryBiproducts C]

/-- The orthogonal sum `(X ⊕ Y, φ ⊕ ψ)`. -/
noncomputable def orthogonalSum (p q : 𝓔.Form) : 𝓔.Form :=
  ⟨p.1 ⊞ q.1, biprod.desc (p.2 ≫ 𝓔.duality.D.map (biprod.fst : p.1 ⊞ q.1 ⟶ p.1).op)
    (q.2 ≫ 𝓔.duality.D.map (biprod.snd : p.1 ⊞ q.1 ⟶ q.1).op)⟩

/-- The relations (1) and (2) of Definition 1.39. -/
def relations₁₂ : Set (FreeAddCommGroup 𝓔.SymmetricSpace) :=
  {r | (∃ A B D : 𝓔.SymmetricSpace, D.1 = 𝓔.orthogonalSum A.1 B.1 ∧
      r = FreeAddCommGroup.of A + FreeAddCommGroup.of B - FreeAddCommGroup.of D) ∨
    (∃ (A B : 𝓔.SymmetricSpace) (g : A.1.1 ⟶ B.1.1), 𝓔.w g ∧ A.1 = 𝓔.restrict B.1 g ∧
      r = FreeAddCommGroup.of B - FreeAddCommGroup.of A)}

/-- The relation (3) of Definition 1.39: `[E₀, φ₀] = [E₋₁ ⊕ E₁, [[0, φ₁], [φ₋₁, 0]]]`. -/
def relations₃ : Set (FreeAddCommGroup 𝓔.SymmetricSpace) :=
  {r | ∃ (M : 𝓔.SymmetricConflation) (A B : 𝓔.SymmetricSpace), A.1 = M.middle ∧
    B.1 = M.hyperbolic ∧ r = FreeAddCommGroup.of A - FreeAddCommGroup.of B}

/-- The relation (3') of Definition 1.39: `[E₀, φ₀] = 0`. -/
def relations₃' : Set (FreeAddCommGroup 𝓔.SymmetricSpace) :=
  {r | ∃ (M : 𝓔.SymmetricConflation) (A : 𝓔.SymmetricSpace), A.1 = M.middle ∧
    r = FreeAddCommGroup.of A}

/-- **The Grothendieck–Witt group** `GW₀` (Schlichting, arXiv:1209.0848v3, Definition 1.39). -/
abbrev GW0 : Type (max u v) :=
  FreeAddCommGroup 𝓔.SymmetricSpace ⧸ AddSubgroup.closure (𝓔.relations₁₂ ∪ 𝓔.relations₃)

/-- **The Witt group** `W₀` (Schlichting, arXiv:1209.0848v3, Definition 1.39). -/
abbrev W0 : Type (max u v) :=
  FreeAddCommGroup 𝓔.SymmetricSpace ⧸ AddSubgroup.closure (𝓔.relations₁₂ ∪ 𝓔.relations₃')

end FormCategory

/-! ## Bounded complexes of vector bundles -/

instance {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C] :
    HasBinaryBiproducts (CochainComplex C ℤ) :=
  ⟨fun _ _ ↦ inferInstance⟩

section sPerf

variable (X : Scheme.{u})

/-- The degreewise split short exact sequences of complexes. -/
def IsDegreewiseSplit {C : Type*} [Category C] [Preadditive C]
    (S : ShortComplex (CochainComplex C ℤ)) : Prop :=
  ∀ n, Nonempty (S.map (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting

/-- **`sPerf(X)` with the shifted duality `[-, 𝒪_X[j]]`** (Schlichting, arXiv:1209.0848v3, §9.1,
p. 77): bounded complexes of vector bundles, quasi-isomorphisms, degreewise split conflations. -/
noncomputable def sPerf (j : ℤ) : FormCategory (CochainComplex (FiniteLocallyFreeSheaf X) ℤ) where
  obj := IsBoundedComplex
  duality := (vectorBundleDuality X).shifted j
  w := vectorBundleQuasiIso X
  conf := IsDegreewiseSplit

/-- The axiom of Definition 1.37 for `sPerf X j` that is not immediate: the dual of a
quasi-isomorphism of bounded complexes of vector bundles is one. Proved in `DualQuasiIso.lean`. (The
other axiom, that `can` is a weak equivalence, holds: `can` is an isomorphism.) -/
def DualPreservesQuasiIso (X : Scheme.{u}) (j : ℤ) : Prop :=
  ∀ ⦃E F : CochainComplex (FiniteLocallyFreeSheaf X) ℤ⦄ (φ : E ⟶ F), IsBoundedComplex E →
    IsBoundedComplex F → vectorBundleQuasiIso X φ →
      vectorBundleQuasiIso X (((vectorBundleDuality X).shifted j).D.map φ.op)

/-- **`GW^{[j]}_0(X)`**, the Grothendieck–Witt group of `sPerf(X)` with the duality shifted by
`j`. -/
abbrev GW0Shifted (j : ℤ) : Type (u + 1) := (sPerf X j).GW0

/-- **`W^{[j]}(X)`**, the Witt group of `sPerf(X)` with the duality shifted by `j`. -/
abbrev WShifted (j : ℤ) : Type (u + 1) := (sPerf X j).W0

end sPerf

end AtlasOfSpheres
