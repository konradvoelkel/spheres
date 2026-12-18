import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.Localization
import AtlasOfSpheres.Theory.KTheory.VectorBundleExact

/-!
# Quasi-isomorphisms of bounded complexes of vector bundles

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

* `quasiIso_iff_acyclic_mappingCone`: a map of cochain complexes in an abelian category is a
  quasi-isomorphism if and only if its mapping cone is acyclic (from the homotopy category).
* `acyclic_map_of_shortExact_cycles`: a functor preserving epimorphisms keeps an acyclic complex
  acyclic when it keeps the short exact sequences `Zⁿ ↣ Eⁿ ↠ Zⁿ⁺¹` of its cycles short exact.
* `hasProjectiveStalks_cycles`: the cycles of a bounded above acyclic complex of `𝒪_Y`-modules with
  projective stalks have projective stalks (descending induction; a direct summand of a projective
  module is projective), so `acyclic_map_pullback`: pullback keeps such a complex acyclic, the
  sequences of its cycles splitting on stalks.
* `vectorBundleQuasiIso_pullback`: **pullback along any morphism of schemes preserves
  quasi-isomorphisms of bounded complexes of vector bundles** (apply the above to the mapping cone).
-/

open CategoryTheory Limits

namespace AtlasOfSpheres

universe v u v' u'

section Cone

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **A map of cochain complexes is a quasi-isomorphism iff its mapping cone is acyclic.** -/
theorem quasiIso_iff_acyclic_mappingCone {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    QuasiIso φ ↔ (CochainComplex.mappingCone φ).Acyclic := by
  have h₁ := (HomotopyCategory.subcategoryAcyclic C).trW_iff_of_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished φ)
  have h₂ := HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic
    (CochainComplex.mappingCone φ)
  rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic] at h₁
  exact ((HomologicalComplex.mem_quasiIso_iff φ).symm.trans
    (HomotopyCategory.quotient_map_mem_quasiIso_iff φ).symm).trans (h₁.trans h₂)

end Cone

section Cycles

variable {C : Type u} [Category.{v} C] [Abelian C] (K : CochainComplex C ℤ)

/-- `toCycles i n` is an epimorphism where the complex is exact, for `i + 1 = n`. -/
theorem epi_toCycles_of_exactAt (i n : ℤ) (hi : i + 1 = n) (h : K.ExactAt n) :
    Epi (K.toCycles i n) :=
  Preadditive.epi_of_isZero_cokernel' _ (K.homologyIsCokernel i n (by simp; omega))
    ((K.exactAt_iff_isZero_homology n).1 h)

/-- The sequence `Zⁿ ↣ Eⁿ ↠ Zⁿ⁺¹` of the cycles of a complex. -/
noncomputable def cyclesSequence (n : ℤ) : ShortComplex C :=
  ShortComplex.mk (K.iCycles n) (K.toCycles n (n + 1)) (by
    rw [← cancel_mono (K.iCycles (n + 1)), Category.assoc, HomologicalComplex.toCycles_i,
      HomologicalComplex.iCycles_d, zero_comp])

/-- **The sequences of the cycles of an acyclic complex are short exact.** -/
theorem shortExact_cyclesSequence (hK : K.Acyclic) (n : ℤ) : (cyclesSequence K n).ShortExact := by
  have hepi : Epi (K.toCycles n (n + 1)) := epi_toCycles_of_exactAt K n (n + 1) rfl (hK (n + 1))
  refine { exact := ?_, mono_f := inferInstanceAs (Mono (K.iCycles n)), epi_g := hepi }
  let S' : ShortComplex C := ShortComplex.mk (K.iCycles n) (K.d n (n + 1)) (K.iCycles_d n (n + 1))
  let φ : cyclesSequence K n ⟶ S' :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := K.iCycles (n + 1)
      comm₁₂ := by simp [cyclesSequence, S']
      comm₂₃ := by simp [cyclesSequence, S'] }
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (K.iCycles (n + 1)))
  rw [ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ]
  exact ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel n (n + 1) (by simp))

variable {D : Type u'} [Category.{v'} D] [Abelian D] (F : C ⥤ D) [F.Additive]
  [F.PreservesEpimorphisms]

/-- **A functor preserving epimorphisms keeps an acyclic complex acyclic** when it keeps the
sequences `Zⁿ ↣ Eⁿ ↠ Zⁿ⁺¹` of its cycles short exact. -/
theorem acyclic_map_of_shortExact_cycles (hK : K.Acyclic)
    (hF : ∀ n, ((cyclesSequence K n).map F).ShortExact) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic := by
  intro n
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
  have hepi : Epi (K.toCycles (n - 1) n) := epi_toCycles_of_exactAt K (n - 1) n (by omega) (hK n)
  have hmono : Mono (F.map (K.iCycles (n + 1))) := (hF (n + 1)).mono_f
  let SA : ShortComplex D := ShortComplex.mk (F.map (K.d (n - 1) n)) (F.map (K.toCycles n (n + 1)))
    (by rw [← F.map_comp, HomologicalComplex.d_toCycles, F.map_zero])
  let φ₁ : SA ⟶ (cyclesSequence K n).map F :=
    { τ₁ := F.map (K.toCycles (n - 1) n), τ₂ := 𝟙 _, τ₃ := 𝟙 _
      comm₁₂ := by simp [SA, cyclesSequence, ← F.map_comp]
      comm₂₃ := by simp [SA, cyclesSequence] }
  let φ₂ : SA ⟶ ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).sc' (n - 1) n (n + 1) :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := F.map (K.iCycles (n + 1))
      comm₁₂ := by simp [SA]
      comm₂₃ := by simp [SA, ← F.map_comp] }
  have : Epi φ₁.τ₁ := inferInstanceAs (Epi (F.map (K.toCycles (n - 1) n)))
  have : IsIso φ₁.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono φ₁.τ₃ := inferInstanceAs (Mono (𝟙 _))
  have : Epi φ₂.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have : IsIso φ₂.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono φ₂.τ₃ := hmono
  rw [← ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₂,
    ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₁]
  exact (hF n).exact

end Cycles

/-! ## Bounded acyclic complexes of vector bundles stay acyclic under pullback -/

section Stalks

open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- The subobject of an extension by a module with projective stalks has projective stalks if the
middle term has. -/
theorem hasProjectiveStalks_X₁ {S : ShortComplex Y.Modules} (hS : S.ShortExact)
    (h₂ : HasProjectiveStalks S.X₂) (h₃ : HasProjectiveStalks S.X₃) : HasProjectiveStalks S.X₁ :=
  fun y ↦ by
    obtain ⟨r, hr⟩ := exists_retraction_stalk_of_projective hS h₃ y
    have := h₂ y
    exact Module.Projective.of_split _ r hr

/-- A zero module has projective stalks. -/
theorem hasProjectiveStalks_of_isZero {M : Y.Modules} (h : IsZero M) : HasProjectiveStalks M :=
  fun y ↦ by
    have : Subsingleton ↑((moduleStalkFunctor Y y).obj M) :=
      AddCommGrpCat.isZero_iff_subsingleton.1 ((moduleStalkFunctor Y y).map_isZero h)
    have : Subsingleton ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.val.presheaf y) :=
      this
    infer_instance

/-- **The cycles of a bounded above acyclic complex whose terms have projective stalks have
projective stalks**, by descending induction. -/
theorem hasProjectiveStalks_cycles (K : CochainComplex Y.Modules ℤ) (hK : K.Acyclic)
    (hb : ∃ b : ℤ, ∀ n, b < n → IsZero (K.X n)) (hX : ∀ n, HasProjectiveStalks (K.X n)) (n : ℤ) :
    HasProjectiveStalks (K.cycles n) := by
  obtain ⟨b, hb⟩ := hb
  have top : ∀ n, b < n → HasProjectiveStalks (K.cycles n) := fun n h ↦
    hasProjectiveStalks_of_isZero (IsZero.of_mono (K.iCycles n) (hb n h))
  have step : ∀ n, HasProjectiveStalks (K.cycles (n + 1)) → HasProjectiveStalks (K.cycles n) :=
    fun n h ↦ hasProjectiveStalks_X₁ (shortExact_cyclesSequence K hK n) (hX n) h
  suffices ∀ k : ℕ, ∀ n : ℤ, b + 1 - n ≤ k → HasProjectiveStalks (K.cycles n) from
    this (b + 1 - n).toNat n (Int.self_le_toNat _)
  intro k
  induction k with
  | zero => exact fun n hn ↦ top n (by omega)
  | succ k ih =>
    intro n hn
    by_cases h : b < n
    · exact top n h
    · exact step n (ih (n + 1) (by omega))

/-- **Pullback keeps a bounded above acyclic complex with projective stalks acyclic**, along every
morphism of schemes. -/
theorem acyclic_map_pullback (f : X ⟶ Y) (K : CochainComplex Y.Modules ℤ) (hK : K.Acyclic)
    (hb : ∃ b : ℤ, ∀ n, b < n → IsZero (K.X n)) (hX : ∀ n, HasProjectiveStalks (K.X n)) :
    (((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic := by
  have : (Scheme.Modules.pullback f).Additive :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).left_adjoint_additive
  have : (Scheme.Modules.pullback f).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (Scheme.Modules.pullbackPushforwardAdjunction f)
  exact acyclic_map_of_shortExact_cycles K _ hK fun n ↦
    shortExact_map_pullback_of_projective f (shortExact_cyclesSequence K hK n)
      (hasProjectiveStalks_cycles K hK hb hX (n + 1))

end Stalks

/-! ## Quasi-isomorphisms of bounded complexes of vector bundles -/

section VectorBundles

open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

/-- A complex is bounded: its terms are zero outside an interval. -/
def IsBoundedComplex {C : Type*} [Category C] [HasZeroMorphisms C] :
    ObjectProperty (CochainComplex C ℤ) :=
  fun E ↦ ∃ a b : ℤ, ∀ n, n < a ∨ b < n → IsZero (E.X n)

/-- The quasi-isomorphisms of complexes of vector bundles: those which are quasi-isomorphisms of
complexes of `𝒪_X`-modules. -/
def vectorBundleQuasiIso (X : Scheme.{u}) :
    MorphismProperty (CochainComplex (FiniteLocallyFreeSheaf X) ℤ) :=
  fun _ _ f ↦ QuasiIso (((Scheme.Modules.isFiniteLocallyFree X).ι.mapHomologicalComplex
    (ComplexShape.up ℤ)).map f)

variable {X Y : Scheme.{u}}

/-- The mapping cone of a map of bounded complexes is bounded. -/
theorem isBoundedComplex_mappingCone {C : Type*} [Category C] [Preadditive C]
    [HasBinaryBiproducts C] {E F : CochainComplex C ℤ} (φ : E ⟶ F) (hE : IsBoundedComplex E)
    (hF : IsBoundedComplex F) : IsBoundedComplex (CochainComplex.mappingCone φ) := by
  obtain ⟨a, b, h⟩ := hE
  obtain ⟨a', b', h'⟩ := hF
  refine ⟨min (a - 1) a', max b b', fun n hn ↦ ?_⟩
  rw [CochainComplex.mappingCone.isZero_X_iff]
  exact ⟨h _ (by omega), h' _ (by omega)⟩

/-- Underlying the pullback of a complex of vector bundles is the pullback of its complex of
modules. -/
noncomputable def pullbackComplexIso (f : X ⟶ Y) (K : CochainComplex (FiniteLocallyFreeSheaf Y) ℤ) :
    ((Scheme.Modules.isFiniteLocallyFree X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((FiniteLocallyFreeSheaf.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅
      ((Scheme.Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((Scheme.Modules.isFiniteLocallyFree Y).ι.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) :=
  have : (Scheme.Modules.pullback f).Additive :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).left_adjoint_additive
  let e : FiniteLocallyFreeSheaf.pullback f ⋙ (Scheme.Modules.isFiniteLocallyFree X).ι ≅
      (Scheme.Modules.isFiniteLocallyFree Y).ι ⋙ Scheme.Modules.pullback f :=
    ObjectProperty.liftCompιIso _ _ _
  ((Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)) ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℤ)).symm).app K

/-- **Pullback preserves quasi-isomorphisms of bounded complexes of vector bundles**, along every
morphism of schemes. -/
theorem vectorBundleQuasiIso_pullback (f : X ⟶ Y)
    {E F : CochainComplex (FiniteLocallyFreeSheaf Y) ℤ}
    (hE : IsBoundedComplex E) (hF : IsBoundedComplex F) {φ : E ⟶ F}
    (hφ : vectorBundleQuasiIso Y φ) :
    vectorBundleQuasiIso X
      (((FiniteLocallyFreeSheaf.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  let ιY := (Scheme.Modules.isFiniteLocallyFree Y).ι
  let ιX := (Scheme.Modules.isFiniteLocallyFree X).ι
  let P := (FiniteLocallyFreeSheaf.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)
  let cone := CochainComplex.mappingCone φ
  -- the cone of the underlying map of modules is acyclic
  have h₁ : ((ιY.mapHomologicalComplex (ComplexShape.up ℤ)).obj cone).Acyclic := fun n ↦
    (((quasiIso_iff_acyclic_mappingCone _).1 hφ) n).of_iso
      (CochainComplex.mappingCone.mapHomologicalComplexIso φ ιY).symm
  -- so is its pullback
  obtain ⟨a, b, hb⟩ := isBoundedComplex_mappingCone φ hE hF
  have h₂ := acyclic_map_pullback f _ h₁ ⟨b, fun n hn ↦ ιY.map_isZero (hb n (Or.inr hn))⟩
    fun n ↦ hasProjectiveStalks_of_isFiniteLocallyFree (cone.X n).property
  -- which is the cone of the pulled back map
  change QuasiIso _
  rw [quasiIso_iff_acyclic_mappingCone]
  intro n
  exact (h₂ n).of_iso ((pullbackComplexIso f cone).symm ≪≫
    (ιX.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
      (CochainComplex.mappingCone.mapHomologicalComplexIso φ
        (FiniteLocallyFreeSheaf.pullback f)) ≪≫
    CochainComplex.mappingCone.mapHomologicalComplexIso (P.map φ) ιX)

end VectorBundles

end AtlasOfSpheres
