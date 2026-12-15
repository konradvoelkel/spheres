import AtlasOfSpheres.GrothendieckWitt

/-!
# Functoriality of the Grothendieck–Witt and Witt groups

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

An exact form functor `(F, φ)` (a `DualityData.Hom` preserving the objects, the weak equivalences
between objects and the conflations) sends a symmetric space `(X, ψ)` to `(F X, φ ∘ F ψ)` and
induces homomorphisms `GW0`, `W0` (`FormFunctor.mapGW0`, `FormFunctor.mapW0`). The target is asked
to have weak equivalences containing the isomorphisms and objects closed under isomorphisms, the
source objects closed under the duality.
-/

open CategoryTheory Limits Opposite

namespace AtlasOfSpheres

universe v u

namespace FormCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

section General

variable {𝓔 : FormCategory C}

omit [HasBinaryBiproducts C] in
/-- The restriction of a symmetric form along any map is symmetric. -/
theorem symm_restrict {X : C} (q : 𝓔.Form) (g : X ⟶ q.1)
    (h : 𝓔.duality.η.hom.app q.1 ≫ 𝓔.duality.D.map q.2.op = q.2) :
    𝓔.duality.η.hom.app X ≫ 𝓔.duality.D.map (𝓔.restrict q g).2.op = (𝓔.restrict q g).2 := by
  have hn : g ≫ 𝓔.duality.η.hom.app q.1 =
      𝓔.duality.η.hom.app X ≫ 𝓔.duality.D.map (𝓔.duality.D.map g.op).op :=
    𝓔.duality.η.hom.naturality g
  simp only [restrict, op_comp, Functor.map_comp]
  rw [← Category.assoc, ← Category.assoc, ← hn]
  simp only [Category.assoc]
  rw [reassoc_of% h]

variable (𝓔)

/-- The objects are closed under the duality. -/
def IsDualClosed : Prop :=
  ∀ X, 𝓔.obj X → 𝓔.obj (𝓔.duality.D.obj (op X))

variable [𝓔.w.RespectsIso] [𝓔.w.ContainsIdentities] [𝓔.obj.IsClosedUnderIsomorphisms]

/-- The restriction of a symmetric space along an isomorphism. -/
def restrictIso (q : 𝓔.SymmetricSpace) {X : C} (e : X ≅ q.1.1) : 𝓔.SymmetricSpace :=
  ⟨𝓔.restrict q.1 e.hom, 𝓔.obj.prop_of_iso e.symm q.2.1,
    by
      have : IsIso (𝓔.duality.D.map e.hom.op) := inferInstance
      exact MorphismProperty.RespectsIso.precomp _ e.hom _
        (MorphismProperty.RespectsIso.postcomp _ _ _ q.2.2.1),
    symm_restrict q.1 e.hom q.2.2.2⟩

theorem restrictIso_mem (q : 𝓔.SymmetricSpace) {X : C} (e : X ≅ q.1.1) :
    FreeAddCommGroup.of q - FreeAddCommGroup.of (𝓔.restrictIso q e) ∈ 𝓔.relations₁₂ :=
  Or.inr ⟨𝓔.restrictIso q e, q, e.hom, MorphismProperty.of_isIso _ e.hom, rfl, rfl⟩

end General

section Functor

variable {C' : Type u} [Category.{v} C'] [Preadditive C'] [HasBinaryBiproducts C']

/-- **An exact form functor** (Schlichting, arXiv:1209.0848v3, §1.10 and Definition 1.37): a
functor commuting with the dualities, compatibly with `can`, which preserves the objects, the weak
equivalences between objects and the conflations of objects. -/
structure FormFunctor (𝓔 : FormCategory C) (𝓔' : FormCategory C') where
  /-- The functor with its comparison of the duals. -/
  G : DualityData.Hom 𝓔.duality 𝓔'.duality
  obj : ∀ X, 𝓔.obj X → 𝓔'.obj (G.F.obj X)
  w : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), 𝓔.obj X → 𝓔.obj Y → 𝓔.w f → 𝓔'.w (G.F.map f)
  conf : ∀ S : ShortComplex C, 𝓔.conf S → 𝓔.obj S.X₁ → 𝓔.obj S.X₂ → 𝓔.obj S.X₃ →
    𝓔'.conf (S.map G.F)

namespace FormFunctor

variable {𝓔 : FormCategory C} {𝓔' : FormCategory C'} (Φ : FormFunctor 𝓔 𝓔')

/-- The image `(F X, φ ∘ F ψ)` of a form. -/
def mapForm (p : 𝓔.Form) : 𝓔'.Form :=
  ⟨Φ.G.F.obj p.1, Φ.G.F.map p.2 ≫ (Φ.G.φX p.1).hom⟩

omit [HasBinaryBiproducts C] [HasBinaryBiproducts C'] in
/-- The image of a pair of maps exchanged by the duality is such a pair. -/
theorem map_symm {X Y : C} (a : X ⟶ 𝓔.duality.D.obj (op Y)) (b : Y ⟶ 𝓔.duality.D.obj (op X))
    (h : a = 𝓔.duality.η.hom.app X ≫ 𝓔.duality.D.map b.op) :
    Φ.G.F.map a ≫ (Φ.G.φX Y).hom =
      𝓔'.duality.η.hom.app (Φ.G.F.obj X) ≫
        𝓔'.duality.D.map (Φ.G.F.map b ≫ (Φ.G.φX X).hom).op := by
  rw [op_comp, Functor.map_comp, ← Category.assoc, Φ.G.compat_φX, Category.assoc,
    ← Φ.G.φX_naturality, ← Category.assoc, ← Functor.map_comp, ← h]

/-- The comparison `F X ⊕ F Y ⟶ F (X ⊕ Y)`. -/
noncomputable def biprodComparison (X Y : C) :
    Φ.G.F.obj X ⊞ Φ.G.F.obj Y ⟶ Φ.G.F.obj (X ⊞ Y) :=
  biprod.desc (Φ.G.F.map biprod.inl) (Φ.G.F.map biprod.inr)

instance isIso_biprodComparison (X Y : C) : IsIso (Φ.biprodComparison X Y) :=
  ⟨biprod.lift (Φ.G.F.map biprod.fst) (Φ.G.F.map biprod.snd), by
    ext <;> simp [biprodComparison], by
    simp only [biprodComparison, biprod.lift_desc, ← Functor.map_comp, ← Functor.map_add,
      biprod.total]
    exact Φ.G.F.map_id _⟩

@[reassoc (attr := simp)]
theorem inl_biprodComparison (X Y : C) :
    biprod.inl ≫ Φ.biprodComparison X Y = Φ.G.F.map biprod.inl :=
  biprod.inl_desc _ _

@[reassoc (attr := simp)]
theorem inr_biprodComparison (X Y : C) :
    biprod.inr ≫ Φ.biprodComparison X Y = Φ.G.F.map biprod.inr :=
  biprod.inr_desc _ _

theorem biprodComparison_fst (X Y : C) :
    Φ.biprodComparison X Y ≫ Φ.G.F.map biprod.fst = biprod.fst := by
  ext <;> simp [biprodComparison]

theorem biprodComparison_snd (X Y : C) :
    Φ.biprodComparison X Y ≫ Φ.G.F.map biprod.snd = biprod.snd := by
  ext <;> simp [biprodComparison]

/-- **The image of a form on a biproduct, restricted to the biproduct of the images.** -/
theorem restrict_mapForm_biprod {X Y P Q : C} (a : X ⟶ 𝓔.duality.D.obj (op P))
    (b : Y ⟶ 𝓔.duality.D.obj (op Q)) (p : X ⊞ Y ⟶ P) (q : X ⊞ Y ⟶ Q)
    (p' : Φ.G.F.obj X ⊞ Φ.G.F.obj Y ⟶ Φ.G.F.obj P) (q' : Φ.G.F.obj X ⊞ Φ.G.F.obj Y ⟶ Φ.G.F.obj Q)
    (hp : Φ.biprodComparison X Y ≫ Φ.G.F.map p = p')
    (hq : Φ.biprodComparison X Y ≫ Φ.G.F.map q = q') :
    𝓔'.restrict (Φ.mapForm ⟨X ⊞ Y, biprod.desc (a ≫ 𝓔.duality.D.map p.op)
        (b ≫ 𝓔.duality.D.map q.op)⟩) (Φ.biprodComparison X Y) =
      ⟨Φ.G.F.obj X ⊞ Φ.G.F.obj Y,
        biprod.desc ((Φ.G.F.map a ≫ (Φ.G.φX P).hom) ≫ 𝓔'.duality.D.map p'.op)
          ((Φ.G.F.map b ≫ (Φ.G.φX Q).hom) ≫ 𝓔'.duality.D.map q'.op)⟩ := by
  refine congrArg (Sigma.mk _) ?_
  have hnp := Φ.G.φX_naturality p
  have hnq := Φ.G.φX_naturality q
  ext
  · simp only [mapForm, inl_biprodComparison_assoc, biprod.inl_desc, Category.assoc]
    rw [← Functor.map_comp_assoc, biprod.inl_desc, Functor.map_comp, Category.assoc,
      reassoc_of% hnp, ← Functor.map_comp, ← op_comp, hp]
  · simp only [mapForm, inr_biprodComparison_assoc, biprod.inr_desc, Category.assoc]
    rw [← Functor.map_comp_assoc, biprod.inr_desc, Functor.map_comp, Category.assoc,
      reassoc_of% hnq, ← Functor.map_comp, ← op_comp, hq]

omit [HasBinaryBiproducts C] [HasBinaryBiproducts C'] in
/-- The image of a restriction is the restriction of the image. -/
theorem mapForm_restrict (q : 𝓔.Form) {X : C} (g : X ⟶ q.1) :
    Φ.mapForm (𝓔.restrict q g) = 𝓔'.restrict (Φ.mapForm q) (Φ.G.F.map g) := by
  refine congrArg (Sigma.mk _) ?_
  simp only [mapForm, restrict, Functor.map_comp, Category.assoc]
  rw [Φ.G.φX_naturality]

variable [𝓔'.w.RespectsIso] [𝓔'.w.ContainsIdentities] [𝓔'.obj.IsClosedUnderIsomorphisms]
  (hD : 𝓔.IsDualClosed)

omit [HasBinaryBiproducts C] [HasBinaryBiproducts C'] [𝓔'.w.ContainsIdentities]
  [𝓔'.obj.IsClosedUnderIsomorphisms] in
include hD in
theorem isSymmetricSpace_mapForm (p : 𝓔.SymmetricSpace) : 𝓔'.IsSymmetricSpace (Φ.mapForm p.1) :=
  ⟨Φ.obj _ p.2.1,
    MorphismProperty.RespectsIso.postcomp _ _ _ (Φ.w _ p.2.1 (hD _ p.2.1) p.2.2.1),
    (Φ.map_symm p.1.2 p.1.2 p.2.2.2.symm).symm⟩

/-- The image of a symmetric space. -/
def mapSpace (p : 𝓔.SymmetricSpace) : 𝓔'.SymmetricSpace :=
  ⟨Φ.mapForm p.1, Φ.isSymmetricSpace_mapForm hD p⟩

include hD in
/-- The image of a symmetric conflation. -/
def mapConflation (M : 𝓔.SymmetricConflation) : 𝓔'.SymmetricConflation where
  S := M.S.map Φ.G.F
  conf := Φ.conf _ M.conf M.obj₁ M.obj₂ M.obj₃
  obj₁ := Φ.obj _ M.obj₁
  obj₂ := Φ.obj _ M.obj₂
  obj₃ := Φ.obj _ M.obj₃
  φ₁ := Φ.G.F.map M.φ₁ ≫ (Φ.G.φX M.S.X₃).hom
  φ₂ := Φ.G.F.map M.φ₂ ≫ (Φ.G.φX M.S.X₂).hom
  φ₃ := Φ.G.F.map M.φ₃ ≫ (Φ.G.φX M.S.X₁).hom
  w₁ := MorphismProperty.RespectsIso.postcomp _ _ _ (Φ.w _ M.obj₁ (hD _ M.obj₃) M.w₁)
  w₂ := MorphismProperty.RespectsIso.postcomp _ _ _ (Φ.w _ M.obj₂ (hD _ M.obj₂) M.w₂)
  w₃ := MorphismProperty.RespectsIso.postcomp _ _ _ (Φ.w _ M.obj₃ (hD _ M.obj₁) M.w₃)
  comm₁₂ := by
    dsimp only [ShortComplex.map_f, ShortComplex.map_g, ShortComplex.map_X₁, ShortComplex.map_X₂,
      ShortComplex.map_X₃]
    rw [← Functor.map_comp_assoc, M.comm₁₂, Functor.map_comp_assoc, Φ.G.φX_naturality,
      Category.assoc]
  comm₂₃ := by
    dsimp only [ShortComplex.map_f, ShortComplex.map_g, ShortComplex.map_X₁, ShortComplex.map_X₂,
      ShortComplex.map_X₃]
    rw [← Functor.map_comp_assoc, M.comm₂₃, Functor.map_comp_assoc, Φ.G.φX_naturality,
      Category.assoc]
  symm₁ := Φ.map_symm _ _ M.symm₁
  symm₂ := Φ.map_symm _ _ M.symm₂
  symm₃ := Φ.map_symm _ _ M.symm₃

/-- The map on generators. -/
noncomputable def mapGen : FreeAddCommGroup 𝓔.SymmetricSpace →+ FreeAddCommGroup 𝓔'.SymmetricSpace :=
  FreeAddCommGroup.map (Φ.mapSpace hD)

omit [HasBinaryBiproducts C] [HasBinaryBiproducts C'] [𝓔'.w.ContainsIdentities]
  [𝓔'.obj.IsClosedUnderIsomorphisms] in
theorem mapGen_of (p : 𝓔.SymmetricSpace) :
    Φ.mapGen hD (FreeAddCommGroup.of p) = FreeAddCommGroup.of (Φ.mapSpace hD p) :=
  rfl

/-- The image of a symmetric space on a biproduct, restricted to the biproduct of the images. -/
theorem exists_restrict_biprod (D : 𝓔.SymmetricSpace) {X Y P Q : C}
    (a : X ⟶ 𝓔.duality.D.obj (op P)) (b : Y ⟶ 𝓔.duality.D.obj (op Q))
    (p : X ⊞ Y ⟶ P) (q : X ⊞ Y ⟶ Q)
    (p' : Φ.G.F.obj X ⊞ Φ.G.F.obj Y ⟶ Φ.G.F.obj P) (q' : Φ.G.F.obj X ⊞ Φ.G.F.obj Y ⟶ Φ.G.F.obj Q)
    (hp : Φ.biprodComparison X Y ≫ Φ.G.F.map p = p')
    (hq : Φ.biprodComparison X Y ≫ Φ.G.F.map q = q')
    (hDform : D.1 = ⟨X ⊞ Y, biprod.desc (a ≫ 𝓔.duality.D.map p.op) (b ≫ 𝓔.duality.D.map q.op)⟩) :
    ∃ D' : 𝓔'.SymmetricSpace, D'.1 = ⟨Φ.G.F.obj X ⊞ Φ.G.F.obj Y,
        biprod.desc ((Φ.G.F.map a ≫ (Φ.G.φX P).hom) ≫ 𝓔'.duality.D.map p'.op)
          ((Φ.G.F.map b ≫ (Φ.G.φX Q).hom) ≫ 𝓔'.duality.D.map q'.op)⟩ ∧
      FreeAddCommGroup.of (Φ.mapSpace hD D) - FreeAddCommGroup.of D' ∈ 𝓔'.relations₁₂ := by
  obtain ⟨⟨DX, Dφ⟩, hD'⟩ := D
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hDform
  cases eq_of_heq h
  refine ⟨𝓔'.restrictIso (Φ.mapSpace hD ⟨_, hD'⟩)
    (@asIso _ _ _ _ _ (Φ.isIso_biprodComparison X Y)), ?_,
    𝓔'.restrictIso_mem _ _⟩
  exact Φ.restrict_mapForm_biprod a b p q p' q' hp hq

include hD in
theorem mapGen_mem_closure_relations₁₂ {r} (hr : r ∈ 𝓔.relations₁₂) :
    Φ.mapGen hD r ∈ AddSubgroup.closure 𝓔'.relations₁₂ := by
  rcases hr with ⟨A, B, D, hD₁, rfl⟩ | ⟨A, B, g, hg, hA, rfl⟩
  · obtain ⟨D', hD'₁, hD'₂⟩ := Φ.exists_restrict_biprod hD D A.1.2 B.1.2 biprod.fst biprod.snd
      biprod.fst biprod.snd (Φ.biprodComparison_fst _ _) (Φ.biprodComparison_snd _ _) hD₁
    have h₁ : FreeAddCommGroup.of (Φ.mapSpace hD A) + FreeAddCommGroup.of (Φ.mapSpace hD B) -
        FreeAddCommGroup.of D' ∈ 𝓔'.relations₁₂ :=
      Or.inl ⟨Φ.mapSpace hD A, Φ.mapSpace hD B, D', hD'₁, rfl⟩
    have : Φ.mapGen hD (FreeAddCommGroup.of A + FreeAddCommGroup.of B - FreeAddCommGroup.of D) =
        (FreeAddCommGroup.of (Φ.mapSpace hD A) + FreeAddCommGroup.of (Φ.mapSpace hD B) -
          FreeAddCommGroup.of D') -
        (FreeAddCommGroup.of (Φ.mapSpace hD D) - FreeAddCommGroup.of D') := by
      simp only [map_sub, map_add, mapGen_of]
      abel
    rw [this]
    exact sub_mem (AddSubgroup.subset_closure h₁) (AddSubgroup.subset_closure hD'₂)
  · refine AddSubgroup.subset_closure (Or.inr ⟨Φ.mapSpace hD A, Φ.mapSpace hD B, Φ.G.F.map g,
      Φ.w g A.2.1 B.2.1 hg, ?_, by simp only [map_sub, mapGen_of]⟩)
    exact (congrArg Φ.mapForm hA).trans (Φ.mapForm_restrict B.1 g)

include hD in
theorem mapGen_mem_closure_relations₃ {r} (hr : r ∈ 𝓔.relations₃) :
    Φ.mapGen hD r ∈ AddSubgroup.closure (𝓔'.relations₁₂ ∪ 𝓔'.relations₃) := by
  obtain ⟨M, A, B, hA, hB, rfl⟩ := hr
  obtain ⟨B', hB'₁, hB'₂⟩ := Φ.exists_restrict_biprod hD B M.φ₁ M.φ₃ biprod.snd biprod.fst
    biprod.snd biprod.fst (Φ.biprodComparison_snd _ _) (Φ.biprodComparison_fst _ _) hB
  have h₁ : FreeAddCommGroup.of (Φ.mapSpace hD A) - FreeAddCommGroup.of B' ∈ 𝓔'.relations₃ :=
    ⟨Φ.mapConflation hD M, Φ.mapSpace hD A, B', congrArg Φ.mapForm hA, hB'₁, rfl⟩
  have : Φ.mapGen hD (FreeAddCommGroup.of A - FreeAddCommGroup.of B) =
      (FreeAddCommGroup.of (Φ.mapSpace hD A) - FreeAddCommGroup.of B') -
        (FreeAddCommGroup.of (Φ.mapSpace hD B) - FreeAddCommGroup.of B') := by
    simp only [map_sub, mapGen_of]
    abel
  rw [this]
  exact sub_mem (AddSubgroup.subset_closure (Or.inr h₁))
    (AddSubgroup.subset_closure (Or.inl hB'₂))

omit [HasBinaryBiproducts C] [𝓔'.w.ContainsIdentities] [𝓔'.obj.IsClosedUnderIsomorphisms] in
include hD in
theorem mapGen_mem_closure_relations₃' {r} (hr : r ∈ 𝓔.relations₃') :
    Φ.mapGen hD r ∈ AddSubgroup.closure (𝓔'.relations₁₂ ∪ 𝓔'.relations₃') := by
  obtain ⟨M, A, hA, rfl⟩ := hr
  exact AddSubgroup.subset_closure
    (Or.inr ⟨Φ.mapConflation hD M, Φ.mapSpace hD A, congrArg Φ.mapForm hA, rfl⟩)

/-- **The map of Grothendieck–Witt groups** induced by an exact form functor. -/
noncomputable def mapGW0 : 𝓔.GW0 →+ 𝓔'.GW0 :=
  QuotientAddGroup.map _ _ (Φ.mapGen hD) <| (AddSubgroup.closure_le _).2 fun r hr ↦ by
    rcases hr with hr | hr
    · exact AddSubgroup.closure_mono Set.subset_union_left (Φ.mapGen_mem_closure_relations₁₂ hD hr)
    · exact Φ.mapGen_mem_closure_relations₃ hD hr

/-- **The map of Witt groups** induced by an exact form functor. -/
noncomputable def mapW0 : 𝓔.W0 →+ 𝓔'.W0 :=
  QuotientAddGroup.map _ _ (Φ.mapGen hD) <| (AddSubgroup.closure_le _).2 fun r hr ↦ by
    rcases hr with hr | hr
    · exact AddSubgroup.closure_mono Set.subset_union_left (Φ.mapGen_mem_closure_relations₁₂ hD hr)
    · exact Φ.mapGen_mem_closure_relations₃' hD hr

theorem mapGW0_mk (p : 𝓔.SymmetricSpace) :
    Φ.mapGW0 hD (QuotientAddGroup.mk (FreeAddCommGroup.of p)) =
      QuotientAddGroup.mk (FreeAddCommGroup.of (Φ.mapSpace hD p)) :=
  rfl

theorem mapW0_mk (p : 𝓔.SymmetricSpace) :
    Φ.mapW0 hD (QuotientAddGroup.mk (FreeAddCommGroup.of p)) =
      QuotientAddGroup.mk (FreeAddCommGroup.of (Φ.mapSpace hD p)) :=
  rfl

end FormFunctor

end Functor

end FormCategory

/-! ## Morphisms of dualities on complexes -/

namespace DualityData.Hom

variable {C : Type u} [Category.{v} C] [Preadditive C] {C' : Type u} [Category.{v} C']
  [Preadditive C'] {δ : DualityData C} {δ' : DualityData C'} (G : Hom δ δ') (j : ℤ)

/-- A morphism of dualities induces one of the shifted dualities of complexes. -/
noncomputable def shifted : Hom (δ.shifted j) (δ'.shifted j) where
  F := G.F.mapHomologicalComplex _
  φ := NatIso.ofComponents (fun E ↦ G.dualIso j E.unop) fun {E E'} f ↦ by
    ext n
    change G.F.map (δ.D.map (f.unop.f (-j - n)).op) ≫ (G.φX (E'.unop.X (-j - n))).hom =
      (G.φX (E.unop.X (-j - n))).hom ≫ δ'.D.map (G.F.map (f.unop.f (-j - n))).op
    exact G.φX_naturality _
  compat E := G.can_dualIso j E

end DualityData.Hom

/-! ## Pullback on `sPerf` -/

section sPerf

open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

/-- The dual of a bounded complex is bounded. -/
theorem isBoundedComplex_dual {C : Type u} [Category.{v} C] [Preadditive C] (δ : DualityData C)
    (j : ℤ) {E : CochainComplex C ℤ} (hE : IsBoundedComplex E) : IsBoundedComplex (δ.dual j E) := by
  obtain ⟨a, b, h⟩ := hE
  refine ⟨-j - b, -j - a, fun n hn ↦ ?_⟩
  exact δ.D.map_isZero (h _ (by omega)).op

/-- An additive functor keeps complexes bounded. -/
theorem isBoundedComplex_map {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] (F : C ⥤ D) [F.Additive] {E : CochainComplex C ℤ} (hE : IsBoundedComplex E) :
    IsBoundedComplex ((F.mapHomologicalComplex _).obj E) := by
  obtain ⟨a, b, h⟩ := hE
  exact ⟨a, b, fun n hn ↦ F.map_isZero (h n hn)⟩

instance {C : Type*} [Category C] [Preadditive C] :
    (IsBoundedComplex (C := C)).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨a, b, h⟩ ↦ ⟨a, b, fun n hn ↦
    (h n hn).of_iso ((HomologicalComplex.eval _ _ n).mapIso e.symm)⟩

variable (X : Scheme.{u})

instance : (vectorBundleQuasiIso X).RespectsIso :=
  MorphismProperty.RespectsIso.of_respects_arrow_iso _ fun f g e hf ↦ by
    change QuasiIso _ at hf ⊢
    exact (quasiIso_iff_of_arrow_mk_iso _ _
      (((Scheme.Modules.isFiniteLocallyFree X).ι.mapHomologicalComplex _).mapArrow.mapIso e)).1 hf

instance : (vectorBundleQuasiIso X).ContainsIdentities where
  id_mem E := by
    change QuasiIso _
    rw [CategoryTheory.Functor.map_id]
    infer_instance

theorem sPerf_isDualClosed (j : ℤ) : (sPerf X j).IsDualClosed := fun _ hE ↦
  isBoundedComplex_dual _ j hE

instance (j : ℤ) : (sPerf X j).w.RespectsIso := inferInstanceAs (vectorBundleQuasiIso X).RespectsIso

instance (j : ℤ) : (sPerf X j).w.ContainsIdentities :=
  inferInstanceAs (vectorBundleQuasiIso X).ContainsIdentities

instance (j : ℤ) : (sPerf X j).obj.IsClosedUnderIsomorphisms :=
  inferInstanceAs (IsBoundedComplex (C := FiniteLocallyFreeSheaf X)).IsClosedUnderIsomorphisms

variable {X} {Y : Scheme.{u}}

/-- **Pullback along `f : X ⟶ Y` as an exact form functor `sPerf(Y) ⟶ sPerf(X)`.** -/
noncomputable def sPerfPullback (f : X ⟶ Y) (j : ℤ) : FormCategory.FormFunctor (sPerf Y j) (sPerf X j) where
  G := (vectorBundleDualityPullback f).shifted j
  obj _ hE := isBoundedComplex_map _ hE
  w _ _ _ hE hF hφ := vectorBundleQuasiIso_pullback f hE hF hφ
  conf _ hS _ _ _ n := ⟨((hS n).some.map (FiniteLocallyFreeSheaf.pullback f))⟩

/-- **The pullback `GW^{[j]}_0(Y) ⟶ GW^{[j]}_0(X)`.** -/
noncomputable def GW0Shifted.map (f : X ⟶ Y) (j : ℤ) : GW0Shifted Y j →+ GW0Shifted X j :=
  (sPerfPullback f j).mapGW0 (sPerf_isDualClosed Y j)

/-- **The pullback `W^{[j]}(Y) ⟶ W^{[j]}(X)`.** -/
noncomputable def WShifted.map (f : X ⟶ Y) (j : ℤ) : WShifted Y j →+ WShifted X j :=
  (sPerfPullback f j).mapW0 (sPerf_isDualClosed Y j)

end sPerf

end AtlasOfSpheres
