import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Tactic.Ring

/-!
# The shifted dualities of cochain complexes

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib
only, no `sorry`, no axioms beyond the standard three.

A preadditive category `C` with an additive duality `D : Cᵒᵖ ⥤ C` and a natural isomorphism
`η : 1 ≅ D D` satisfying the triangle identity gives, for every integer `j`, a duality
`E ↦ [E, O[j]]` of the cochain complexes of `C`: in degree `n` it is `D (E^{-j-n})`, with
differential `(-1)^{n+1} D d`, and the identification of `E` with its double dual is
`(-1)^{p(p+j)} η` in degree `p`. These are the signs of `can(x)(f) = (-1)^{|x||f|} f(x)` and of
`df = d f - (-1)^{|f|} f d` (M. Schlichting, *Hermitian K-theory, derived equivalences and
Karoubi's fundamental theorem*, arXiv:1209.0848v3, §1.1, p. 7, and §9.1, p. 77).

* `DualityData.dualFunctor j`, `DualityData.can j`: the duality and the identification with the
  double dual, an isomorphism of complexes;
* `DualityData.can_triangle`: the dual of `can` after `can` of the dual is the identity.
-/

open CategoryTheory Limits Opposite

namespace AtlasOfSpheres

universe v u

/-- A duality on a preadditive category: an additive functor `Cᵒᵖ ⥤ C` with an isomorphism of the
identity with its square which satisfies the triangle identity. -/
structure DualityData (C : Type u) [Category.{v} C] [Preadditive C] where
  /-- The dual. -/
  D : Cᵒᵖ ⥤ C
  [additive : D.Additive]
  /-- The identification of an object with its double dual. -/
  η : 𝟭 C ≅ D.rightOp ⋙ D
  triangle : ∀ X : C, η.hom.app (D.obj (op X)) ≫ D.map (η.hom.app X).op = 𝟙 _

attribute [instance] DualityData.additive

namespace DualityData

section Signs

variable {C : Type u} [Category.{v} C] [Preadditive C] {X Y Z : C}

theorem sign_comp (a : ℤˣ) (f : X ⟶ Y) (g : Y ⟶ Z) : f ≫ (a • g) = a • (f ≫ g) := by
  simp [Units.smul_def]

theorem comp_sign (a : ℤˣ) (f : X ⟶ Y) (g : Y ⟶ Z) : (a • f) ≫ g = a • (f ≫ g) := by
  simp [Units.smul_def]

theorem map_sign {D : Type*} [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    (a : ℤˣ) (f : X ⟶ Y) : F.map (a • f) = a • F.map f := by
  rw [Units.smul_def, Units.smul_def, Functor.map_zsmul]

theorem map_sign_op {D : Type*} [Category D] [Preadditive D] (F : Cᵒᵖ ⥤ D) [F.Additive]
    (a : ℤˣ) (f : X ⟶ Y) : F.map (a • f).op = a • F.map f.op := by
  rw [Units.smul_def, Units.smul_def, op_zsmul, Functor.map_zsmul]

end Signs

variable {C : Type u} [Category.{v} C] [Preadditive C] (δ : DualityData C) (j : ℤ)

/-- The dual `[E, O[j]]` of a cochain complex. -/
noncomputable def dual (E : CochainComplex C ℤ) : CochainComplex C ℤ :=
  CochainComplex.of (fun n ↦ δ.D.obj (op (E.X (-j - n))))
    (fun n ↦ (n + 1).negOnePow • δ.D.map (E.d (-j - (n + 1)) (-j - n)).op)
    fun n ↦ by
      rw [comp_sign, sign_comp, ← δ.D.map_comp, ← op_comp,
        E.d_comp_d, op_zero, δ.D.map_zero, smul_zero, smul_zero]

@[simp]
theorem dual_X (E : CochainComplex C ℤ) (n : ℤ) : (δ.dual j E).X n = δ.D.obj (op (E.X (-j - n))) :=
  rfl

theorem dual_d (E : CochainComplex C ℤ) (n : ℤ) :
    (δ.dual j E).d n (n + 1) =
      (n + 1).negOnePow • δ.D.map (E.d (-j - (n + 1)) (-j - n)).op :=
  by
  dsimp only [dual]
  rw [CochainComplex.of_d]

/-- The dual of a morphism of complexes. -/
noncomputable def dualMap {E F : CochainComplex C ℤ} (f : E ⟶ F) : δ.dual j F ⟶ δ.dual j E where
  f n := δ.D.map (f.f (-j - n)).op
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    erw [dual_d, dual_d, sign_comp, comp_sign, ← δ.D.map_comp,
      ← δ.D.map_comp, ← op_comp, ← op_comp, f.comm]

@[simp]
theorem dualMap_f {E F : CochainComplex C ℤ} (f : E ⟶ F) (n : ℤ) :
    (δ.dualMap j f).f n = δ.D.map (f.f (-j - n)).op :=
  rfl

/-- **The shifted duality of cochain complexes**, a contravariant functor. -/
noncomputable def dualFunctor : (CochainComplex C ℤ)ᵒᵖ ⥤ CochainComplex C ℤ where
  obj E := δ.dual j E.unop
  map f := δ.dualMap j f.unop
  map_id E := by
    ext n : 1
    exact δ.D.map_id _
  map_comp f g := by
    ext n : 1
    exact δ.D.map_comp _ _

/-- The index of the double dual is the index itself. -/
theorem index_dual_dual (p : ℤ) : p = -j - (-j - p) := by omega

/-- The degree `p` part of the identification of `E` with its double dual: `(-1)^{p(p+j)} η`. -/
noncomputable def canX (E : CochainComplex C ℤ) (p : ℤ) :
    E.X p ≅ (δ.dual j (δ.dual j E)).X p :=
  (E.XIsoOfEq (index_dual_dual j p)) ≪≫ δ.η.app (E.X (-j - (-j - p)))

/-- The sign of `can` in degree `p`. -/
def canSign (p : ℤ) : ℤˣ := (p * (p + j)).negOnePow

theorem canSign_succ (p : ℤ) : canSign j (p + 1) = canSign j p * (j + 1).negOnePow := by
  unfold canSign
  rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
  exact ⟨p, by ring⟩

/-- The double dual differential is `(-1)^{j+1}` times the differential. -/
theorem dual_dual_d (E : CochainComplex C ℤ) (p : ℤ) :
    (δ.dual j (δ.dual j E)).d p (p + 1) = (j + 1).negOnePow •
      δ.D.map (δ.D.map (E.d (-j - (-j - p)) (-j - (-j - (p + 1)))).op).op := by
  rw [dual_d]
  have h : (δ.dual j E).d (-j - (p + 1)) (-j - p) = (-j - p).negOnePow •
      δ.D.map (E.d (-j - (-j - p)) (-j - (-j - (p + 1)))).op := by
    have key : ∀ (m m' : ℤ) (h : m' = m + 1), (δ.dual j E).d m m' =
        m'.negOnePow • δ.D.map (E.d (-j - m') (-j - m)).op := by
      rintro m _ rfl
      exact δ.dual_d j E m
    exact key _ _ (by omega)
  rw [h]
  erw [map_sign_op, smul_smul, ← Int.negOnePow_add]
  congr 1
  rw [Int.negOnePow_eq_iff]
  exact ⟨-j, by ring⟩

/-- **The identification of a complex with its double dual** `can : E ≅ [[E, O[j]], O[j]]`. -/
noncomputable def can (E : CochainComplex C ℤ) : E ≅ δ.dual j (δ.dual j E) :=
  HomologicalComplex.Hom.isoOfComponents (fun p ↦ canSign j p • δ.canX j E p) fun p q hpq ↦ by
    obtain rfl : p + 1 = q := hpq
    have hη : E.d (-j - (-j - p)) (-j - (-j - (p + 1))) ≫ δ.η.hom.app _ =
        δ.η.hom.app _ ≫
          δ.D.map (δ.D.map (E.d (-j - (-j - p)) (-j - (-j - (p + 1)))).op).op :=
      δ.η.hom.naturality _
    have hx : (E.XIsoOfEq (index_dual_dual j p)).hom ≫
        E.d (-j - (-j - p)) (-j - (-j - (p + 1))) =
        E.d p (p + 1) ≫ (E.XIsoOfEq (index_dual_dual j (p + 1))).hom := by
      rw [HomologicalComplex.XIsoOfEq_hom_comp_d, HomologicalComplex.d_comp_XIsoOfEq_hom]
    change (canSign j p • (δ.canX j E p).hom) ≫ (δ.dual j (δ.dual j E)).d p (p + 1) =
      E.d p (p + 1) ≫ (canSign j (p + 1) • (δ.canX j E (p + 1)).hom)
    erw [dual_dual_d, comp_sign, sign_comp, sign_comp, smul_smul, canSign_succ, canX, canX]
    congr 1
    change (_ ≫ δ.η.hom.app _) ≫ _ = _ ≫ _ ≫ δ.η.hom.app _
    rw [Category.assoc, ← hη, reassoc_of% hx]

@[simp]
theorem can_hom_f (E : CochainComplex C ℤ) (p : ℤ) :
    (δ.can j E).hom.f p = canSign j p • (δ.canX j E p).hom :=
  rfl

/-- `can` is natural. -/
theorem can_naturality {E F : CochainComplex C ℤ} (f : E ⟶ F) :
    f ≫ (δ.can j F).hom = (δ.can j E).hom ≫ δ.dualMap j (δ.dualMap j f) := by
  ext p : 1
  simp only [HomologicalComplex.comp_f, can_hom_f, dualMap_f]
  erw [comp_sign, sign_comp]
  congr 1
  have hη : f.f (-j - (-j - p)) ≫ δ.η.hom.app _ =
      δ.η.hom.app _ ≫ δ.D.map (δ.D.map (f.f (-j - (-j - p))).op).op :=
    δ.η.hom.naturality _
  have hx : f.f p ≫ (F.XIsoOfEq (index_dual_dual j p)).hom =
      (E.XIsoOfEq (index_dual_dual j p)).hom ≫ f.f (-j - (-j - p)) := by
    have key : ∀ (q : ℤ) (h : p = q), f.f p ≫ (F.XIsoOfEq h).hom =
        (E.XIsoOfEq h).hom ≫ f.f q := by
      rintro q rfl
      simp
    exact key _ _
  change f.f p ≫ _ ≫ δ.η.hom.app _ = (_ ≫ δ.η.hom.app _) ≫ _
  erw [Category.assoc, ← hη, reassoc_of% hx]

/-- **The triangle identity**: the dual of `can` after `can` of the dual is the identity. -/
theorem can_triangle (E : CochainComplex C ℤ) :
    (δ.can j (δ.dual j E)).hom ≫ δ.dualMap j (δ.can j E).hom = 𝟙 (δ.dual j E) := by
  ext n : 1
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, can_hom_f, dualMap_f]
  have hs : canSign j (-j - n) = canSign j n := by
    unfold canSign
    congr 1
    ring
  erw [map_sign_op, comp_sign, sign_comp, smul_smul, hs, Int.units_mul_self, one_smul]
  have key : ∀ (m : ℤ) (h : n = m) (h' : -j - n = -j - m),
      ((δ.dual j E).XIsoOfEq h).hom = δ.D.map (E.XIsoOfEq h').inv.op := by
    rintro m rfl h'
    simp [HomologicalComplex.XIsoOfEq]
    rfl
  have h' : -j - n = -j - (-j - (-j - n)) := index_dual_dual j (-j - n)
  have hdual := key (-j - (-j - n)) (index_dual_dual j n) h'
  change (((δ.dual j E).XIsoOfEq (index_dual_dual j n)).hom ≫ δ.η.hom.app _) ≫
    δ.D.map ((E.XIsoOfEq h').hom ≫ δ.η.hom.app _).op = 𝟙 _
  erw [hdual, op_comp, δ.D.map_comp, Category.assoc, reassoc_of% (δ.triangle _),
    ← δ.D.map_comp, ← op_comp, Iso.hom_inv_id, op_id, δ.D.map_id]
  rfl

end DualityData

/-- A morphism of categories with duality: an additive functor commuting with the duals, compatibly
with the identifications with the double duals. -/
structure DualityData.Hom {C : Type u} [Category.{v} C] [Preadditive C]
    {C' : Type u} [Category.{v} C'] [Preadditive C'] (δ : DualityData C) (δ' : DualityData C') where
  /-- The functor. -/
  F : C ⥤ C'
  [additive : F.Additive]
  /-- The comparison of the duals. -/
  φ : δ.D ⋙ F ≅ F.op ⋙ δ'.D
  compat : ∀ X : C, δ'.η.hom.app (F.obj X) ≫ δ'.D.map (φ.hom.app (op X)).op =
    F.map (δ.η.hom.app X) ≫ φ.hom.app (op (δ.D.obj (op X)))

attribute [instance] DualityData.Hom.additive

namespace DualityData.Hom

variable {C : Type u} [Category.{v} C] [Preadditive C] {C' : Type u} [Category.{v} C']
  [Preadditive C'] {δ : DualityData C} {δ' : DualityData C'} (G : Hom δ δ') (j : ℤ)

/-- The component at `X` of the comparison of the duals. -/
def φX (X : C) : G.F.obj (δ.D.obj (op X)) ≅ δ'.D.obj (op (G.F.obj X)) :=
  G.φ.app (op X)

theorem φX_naturality {X Y : C} (f : X ⟶ Y) :
    G.F.map (δ.D.map f.op) ≫ (G.φX X).hom = (G.φX Y).hom ≫ δ'.D.map (G.F.map f).op :=
  G.φ.hom.naturality f.op

theorem compat_φX (X : C) :
    δ'.η.hom.app (G.F.obj X) ≫ δ'.D.map (G.φX X).hom.op =
      G.F.map (δ.η.hom.app X) ≫ (G.φX (δ.D.obj (op X))).hom :=
  G.compat X

/-- A morphism of categories with duality commutes with the shifted duals of complexes. -/
noncomputable def dualIso (E : CochainComplex C ℤ) :
    (G.F.mapHomologicalComplex _).obj (δ.dual j E) ≅
      δ'.dual j ((G.F.mapHomologicalComplex _).obj E) :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ G.φX (E.X (-j - n))) fun n m h ↦ by
    obtain rfl : n + 1 = m := h
    have hd : (δ'.dual j ((G.F.mapHomologicalComplex _).obj E)).d n (n + 1) =
        (n + 1).negOnePow • δ'.D.map (G.F.map (E.d (-j - (n + 1)) (-j - n))).op :=
      δ'.dual_d j _ n
    have hd' : ((G.F.mapHomologicalComplex _).obj (δ.dual j E)).d n (n + 1) =
        (n + 1).negOnePow • G.F.map (δ.D.map (E.d (-j - (n + 1)) (-j - n)).op) := by
      rw [Functor.mapHomologicalComplex_obj_d, δ.dual_d]
      exact DualityData.map_sign _ _ _
    erw [hd, hd', DualityData.sign_comp, DualityData.comp_sign, G.φX_naturality]
    rfl

@[simp]
theorem dualIso_hom_f (E : CochainComplex C ℤ) (n : ℤ) :
    (G.dualIso j E).hom.f n = (G.φX (E.X (-j - n))).hom :=
  rfl

/-- The comparison of the shifted duals is compatible with the identification of a complex with its
double dual. -/
theorem can_dualIso (E : CochainComplex C ℤ) :
    (δ'.can j ((G.F.mapHomologicalComplex _).obj E)).hom ≫ δ'.dualMap j (G.dualIso j E).hom =
      (G.F.mapHomologicalComplex _).map (δ.can j E).hom ≫ (G.dualIso j (δ.dual j E)).hom := by
  ext p : 1
  have hx : (((G.F.mapHomologicalComplex _).obj E).XIsoOfEq
      (DualityData.index_dual_dual j p)).hom =
      G.F.map (E.XIsoOfEq (DualityData.index_dual_dual j p)).hom := by
    have key : ∀ (q : ℤ) (h : p = q), (((G.F.mapHomologicalComplex _).obj E).XIsoOfEq h).hom =
        G.F.map (E.XIsoOfEq h).hom := by
      rintro q rfl
      simp [HomologicalComplex.XIsoOfEq]
    exact key _ _
  have hl : (δ'.can j ((G.F.mapHomologicalComplex _).obj E)).hom.f p =
      DualityData.canSign j p • (G.F.map (E.XIsoOfEq (DualityData.index_dual_dual j p)).hom ≫
        δ'.η.hom.app (G.F.obj (E.X (-j - (-j - p))))) := by
    rw [← hx]
    rfl
  have hr : G.F.map ((δ.can j E).hom.f p) =
      DualityData.canSign j p • (G.F.map (E.XIsoOfEq (DualityData.index_dual_dual j p)).hom ≫
        G.F.map (δ.η.hom.app (E.X (-j - (-j - p))))) := by
    rw [δ.can_hom_f, ← G.F.map_comp]
    exact DualityData.map_sign _ _ _
  have main : DualityData.canSign j p • (G.F.map (E.XIsoOfEq
        (DualityData.index_dual_dual j p)).hom ≫ δ'.η.hom.app (G.F.obj (E.X (-j - (-j - p))))) ≫
          δ'.D.map (G.φX (E.X (-j - (-j - p)))).hom.op =
      DualityData.canSign j p • (G.F.map (E.XIsoOfEq (DualityData.index_dual_dual j p)).hom ≫
        G.F.map (δ.η.hom.app (E.X (-j - (-j - p))))) ≫
          (G.φX (δ.D.obj (op (E.X (-j - (-j - p)))))).hom := by
    rw [Category.assoc, Category.assoc, G.compat_φX]
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    hl, hr, DualityData.dualMap_f, G.dualIso_hom_f, G.dualIso_hom_f]
  erw [DualityData.comp_sign, DualityData.comp_sign]
  exact main

end DualityData.Hom

end AtlasOfSpheres
