import AtlasOfSpheres.GrothendieckWittDeloop
import AtlasOfSpheres.GrothendieckWittSheaf

/-!
# `GW^{[j]}_1` of schemes, and its Nisnevich sheaf

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

`GW_1` is `π_1` of the Grothendieck–Witt space (`GWGroup`), which is not shown to be abelian here.
By the decision of 2026-12-15 it is **defined** as `π_2` of the next space of Schlichting's
Grothendieck–Witt spectrum, `|(wR• sPerf(X)^{[j+1]})_h|` ((5.1), p. 49 of arXiv:1209.0848v3), an
abelian group by construction. That the two agree when `2` is invertible is his Theorem 5.5 with
Proposition 5.6 (pp. 53–54), stated as the `Prop` `GW1Comparison`, neither proved nor assumed.

* `sPerf_confDualClosed`, `sPerf_confIsoClosed`, `sPerfZero`: what the constructions need of
  `sPerf X j`.
* `GW1Shifted X j`, its pullbacks `GW1Shifted.map` with `map_id` and `map_comp`, the presheaf
  `gw1ShiftedPresheaf j`, smallness (`small_GW1Shifted`), the sheaf `gw1ShiftedSheaf S j`.
-/

open CategoryTheory Limits Opposite
open scoped ZeroObject

namespace AtlasOfSpheres

universe v u

/-! ## The zero space -/

/-- The zero form on a flag that is a zero object. -/
def FormCategory.ZeroSpace.ofIsZero {C : Type u} [Category.{v} C] [Preadditive C]
    (𝓔 : FormCategory C) [𝓔.w.IsMultiplicative] [𝓔.w.RespectsIso] (Z : Arr (Dbl 0) ⥤ C)
    (hZ : IsZero Z) (hf : IsFlag 𝓔 Z) : 𝓔.ZeroSpace :=
  have hZ' : IsZero ((hermitianRForm 𝓔 0).duality.D.obj (op Z)) :=
    (hermitianRForm 𝓔 0).duality.D.map_isZero hZ.op
  ⟨⟨⟨Z, 0⟩, hf,
    have : IsIso (0 : Z ⟶ (hermitianRForm 𝓔 0).duality.D.obj (op Z)) :=
      ⟨0, hZ.eq_of_src _ _, hZ'.eq_of_src _ _⟩
    MorphismProperty.of_isIso _ _, hZ.eq_of_src _ _⟩, hZ⟩

section sPerf

open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

variable (X : Scheme.{u}) (j : ℤ)

instance : (vectorBundleQuasiIso X).IsMultiplicative where
  comp_mem f g hf hg := by
    change QuasiIso _ at hf hg ⊢
    rw [Functor.map_comp]
    exact quasiIso_comp _ _

instance : (sPerf X j).w.IsMultiplicative :=
  inferInstanceAs (vectorBundleQuasiIso X).IsMultiplicative

/-- Isomorphic to a degreewise split sequence is degreewise split. -/
theorem sPerf_confIsoClosed : (sPerf X j).ConfIsoClosed := fun _ _ e hS n ↦
  ⟨(hS n).some.ofIso ((HomologicalComplex.eval _ _ n).mapShortComplex.mapIso e)⟩

/-- **The dual of a degreewise split sequence is degreewise split.** -/
theorem sPerf_confDualClosed : (sPerf X j).ConfDualClosed := fun _ hS n ↦
  ⟨(hS (-j - n)).some.op.map (vectorBundleDuality X).D⟩

/-- The zero flag of complexes. -/
noncomputable abbrev sPerfZeroFlag :
    Arr (Dbl 0) ⥤ CochainComplex (FiniteLocallyFreeSheaf X) ℤ :=
  (Functor.const _).obj 0

theorem isFlag_sPerfZeroFlag : IsFlag (sPerf X j) (sPerfZeroFlag X) where
  zero _ := isZero_zero _
  obj _ := ⟨0, 0, fun n _ ↦ (HomologicalComplex.eval _ _ n).map_isZero (isZero_zero _)⟩
  conf _ _ _ _ _ n :=
    have h : IsZero ((0 : CochainComplex (FiniteLocallyFreeSheaf X) ℤ).X n) :=
      (HomologicalComplex.eval _ _ n).map_isZero (isZero_zero _)
    ⟨{ r := 0, s := 0, f_r := h.eq_of_src _ _, s_g := h.eq_of_src _ _, id := h.eq_of_src _ _ }⟩

/-- **The base point of `sPerf(X)^{[j]}`**: the zero form on the zero complex. -/
noncomputable def sPerfZero : (sPerf X j).ZeroSpace :=
  FormCategory.ZeroSpace.ofIsZero _ (sPerfZeroFlag X)
    (Functor.isZero _ fun _ ↦ isZero_zero _) (isFlag_sPerfZeroFlag X j)

/-! ## `GW^{[j]}_1` -/

/-- **`GW^{[j]}_1(X)`**, defined as `π_2 |(wR• sPerf(X)^{[j+1]})_h|` (see the header). -/
def GW1Shifted : Type (u + 1) :=
  FormCategory.GWDeloop (sPerf X (j + 1)) (sPerfZero X (j + 1)) 1

noncomputable instance : AddCommGroup (GW1Shifted X j) :=
  inferInstanceAs (AddCommGroup (FormCategory.GWDeloop _ _ (0 + 1)))

/-- **The definition of `GW_1` agrees with `π_1` of the Grothendieck–Witt space**, as a statement
(neither proved nor assumed): for a scheme on which `2` is invertible, `π_1` of the
Grothendieck–Witt space of `sPerf(X)^{[j]}` is isomorphic to `π_2 |(wR• sPerf(X)^{[j+1]})_h|`
(Schlichting, arXiv:1209.0848v3, Theorem 5.5 and Proposition 5.6). In particular the former is then
abelian. Only the existence of an isomorphism is stated, not its naturality. -/
def GW1Comparison : Prop :=
  ∀ (X : Scheme.{u}) (j : ℤ), IsUnit (2 : Γ(X, ⊤)) →
    Nonempty (GWGroup (sPerf X j) (sPerfZero X j).1 1 ≃+ GW1Shifted X j)

variable {X} {Y Z : Scheme.{u}}

/-- **The pullback `GW^{[j]}_1(Y) ⟶ GW^{[j]}_1(X)`.** -/
noncomputable def GW1Shifted.map (f : X ⟶ Y) (j : ℤ) : GW1Shifted Y j →+ GW1Shifted X j :=
  (sPerfPullback f (j + 1)).mapDeloop (sPerf_isDualClosed Y _) (sPerf_confDualClosed Y _) _ _ 1

theorem GW1Shifted.map_id (X : Scheme.{u}) (j : ℤ) :
    GW1Shifted.map (𝟙 X) j = AddMonoidHom.id _ :=
  (FormCategory.FormFunctor.mapDeloop_eq_of_iso _ (FormCategory.FormFunctor.id _) _ _
    (((vectorBundleDualityPullbackIdIso X).shifted (j + 1)).trans
      (DualityData.Hom.shiftedIdIso _ (j + 1))) _ _ 1).trans
    (FormCategory.FormFunctor.mapDeloop_id _ _ _ 1)

theorem GW1Shifted.map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (j : ℤ) :
    GW1Shifted.map (f ≫ g) j = (GW1Shifted.map f j).comp (GW1Shifted.map g j) :=
  (FormCategory.FormFunctor.mapDeloop_eq_of_iso _
    ((sPerfPullback g (j + 1)).comp (sPerfPullback f (j + 1))) _ _
    (((vectorBundleDualityPullbackCompIso f g).shifted (j + 1)).trans
      (DualityData.Hom.shiftedCompIso _ _ (j + 1))) _ _ 1).trans
    (FormCategory.FormFunctor.mapDeloop_comp _ _ _ _ (sPerf_isDualClosed Y _)
      (sPerf_confDualClosed Y _) _ (sPerfZero Y (j + 1)) _ 1)

/-- **`X ↦ GW^{[j]}_1(X)`**, a presheaf of abelian groups on all schemes, one universe up. -/
noncomputable def gw1ShiftedPresheaf (j : ℤ) : Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u + 1} where
  obj X := AddCommGrpCat.of (GW1Shifted X.unop j)
  map f := AddCommGrpCat.ofHom (GW1Shifted.map f.unop j)
  map_id X := by
    ext x
    simp [GW1Shifted.map_id]
  map_comp f g := by
    ext x
    simp [GW1Shifted.map_comp]

instance small_GW1Shifted (X : Scheme.{u}) (j : ℤ) : Small.{u} (GW1Shifted X j) :=
  FormCategory.small_GWDeloop _ (sPerf_isDualClosed X _) (sPerf_confDualClosed X _)
    (sPerf_confIsoClosed X _) _ 1

instance (j : ℤ) (X : Scheme.{u}ᵒᵖ) : Small.{u} ((gw1ShiftedPresheaf j).obj X) :=
  small_GW1Shifted X.unop j

-- As in `SmoothNisnevich.lean`: needed for the category instance of `SmSite S`.
set_option backward.isDefEq.respectTransparency.types false in
/-- **The sheaf `𝐆𝐖^{[j]}_1`**: the Nisnevich sheaf on the smooth `S`-schemes associated to
`X ↦ GW^{[j]}_1(X)`. -/
noncomputable def gw1ShiftedSheaf (S : Scheme.{u}) (j : ℤ) : AbSheafOn S :=
  (presheafToSheaf (smNisnevichTopology S) AddCommGrpCat.{u}).obj
    ((SmSite.toScheme S).op ⋙ shrinkPresheaf (gw1ShiftedPresheaf j))

end sPerf

end AtlasOfSpheres
