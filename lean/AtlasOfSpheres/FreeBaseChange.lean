import AtlasOfSpheres.StrictFormFunctors

/-!
# Base change and the Bott form functor on free complexes

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

* `freeBaseChange φ j`: base change along `φ : R → R'` as an exact form functor, with the equalities
  `freeBaseChange_id` and `freeBaseChange_comp`.
* `bottFunctor s j`: the product with the Bott form of `s`, as an exact form functor from shift `j`
  to shift `j + 1`; `bottFunctorUnit` is its factorization through the contractible complexes for a
  unit `s`.
* `bott_baseChange`: the two commute, as an equality.
-/

open CategoryTheory Limits Opposite

namespace AtlasOfSpheres

universe v v' w w' u

open BasedFree BottForm FormCategory

variable {R : Type u} [CommRing R] {R' : Type u} [CommRing R'] {R'' : Type u} [CommRing R'']

/-! ## Base change -/

theorem isHomotopyEquiv_map {C : Type w} {C' : Type w'} [Category.{v} C] [Preadditive C]
    [Category.{v'} C'] [Preadditive C'] (F : C ⥤ C') [F.Additive]
    {E E' : CochainComplex C ℤ} {f : E ⟶ E'}
    (hf : isHomotopyEquiv C f) : isHomotopyEquiv C' ((F.mapHomologicalComplex _).map f) := by
  obtain ⟨g, ⟨h₁⟩, ⟨h₂⟩⟩ := hf
  refine ⟨(F.mapHomologicalComplex _).map g, ⟨?_⟩, ⟨?_⟩⟩
  · exact (Homotopy.ofEq (Functor.map_comp _ _ _).symm).trans
      ((F.mapHomotopy h₁).trans (Homotopy.ofEq (CategoryTheory.Functor.map_id _ _)))
  · exact (Homotopy.ofEq (Functor.map_comp _ _ _).symm).trans
      ((F.mapHomotopy h₂).trans (Homotopy.ofEq (CategoryTheory.Functor.map_id _ _)))

theorem isContractible_map {C : Type w} {C' : Type w'} [Category.{v} C] [Preadditive C]
    [Category.{v'} C'] [Preadditive C'] (F : C ⥤ C') [F.Additive] {E : CochainComplex C ℤ}
    (hE : IsContractible E) :
    IsContractible ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj E) := by
  obtain ⟨h⟩ := hE
  exact ⟨(Homotopy.ofEq (CategoryTheory.Functor.map_id _ _).symm).trans
    ((F.mapHomotopy h).trans (Homotopy.ofEq (Functor.map_zero _ _ _)))⟩

/-- **Base change of complexes as an exact form functor.** -/
noncomputable def freeBaseChange (φ : R →+* R') (j : ℤ) :
    FormFunctor (freePerf R j) (freePerf R' j) where
  G := (baseChangeHom φ).shifted j
  obj _ hE := isBoundedComplex_map _ hE
  w _ _ _ _ _ hf := isHomotopyEquiv_map (baseChange φ) hf
  conf _ hS _ _ _ n := ⟨(hS n).some.map (baseChange φ)⟩

/-- Base change of contractible complexes. -/
noncomputable def freeBaseChangeAcyclic (φ : R →+* R') (j : ℤ) :
    FormFunctor (freeAcyclic R j) (freeAcyclic R' j) where
  G := (baseChangeHom φ).shifted j
  obj _ hE := ⟨isBoundedComplex_map _ hE.1, isContractible_map (baseChange φ) hE.2⟩
  w _ _ _ _ _ hf := isHomotopyEquiv_map (baseChange φ) hf
  conf _ hS _ _ _ n := ⟨(hS n).some.map (baseChange φ)⟩

/-- The inclusion of the contractible complexes. -/
noncomputable def acyclicIncl (R : Type u) [CommRing R] (j : ℤ) :
    FormFunctor (freeAcyclic R j) (freePerf R j) where
  G := DualityData.Hom.id _
  obj _ hE := hE.1
  w _ _ _ _ _ hf := hf
  conf _ hS _ _ _ := hS

/-! ## The Bott form functors -/

/-- Degreewise split sequences of cones. -/
theorem isDegreewiseSplit_cone (s : R) (S : ShortComplex (CochainComplex (BasedFree R) ℤ))
    (hS : IsDegreewiseSplit S) : IsDegreewiseSplit (S.map (coneFunctor s)) := fun n ↦ by
  let σ := (hS n).some
  let τ := (hS (n + 1)).some
  refine ⟨{ r := blk τ.r 0 0 σ.r
            s := blk τ.s 0 0 σ.s
            f_r := ?_
            s_g := ?_
            id := ?_ }⟩
  · refine (blk_comp _ _ _ _ _ _ _ _).trans (Eq.trans ?_ blk_one)
    have h₁ : (S.f.f (n + 1)) ≫ τ.r = 𝟙 _ := τ.f_r
    have h₂ : (S.f.f n) ≫ σ.r = 𝟙 _ := σ.f_r
    congr 1 <;> simp [h₁, h₂]
  · refine (blk_comp _ _ _ _ _ _ _ _).trans (Eq.trans ?_ blk_one)
    have h₁ : τ.s ≫ (S.g.f (n + 1)) = 𝟙 _ := τ.s_g
    have h₂ : σ.s ≫ (S.g.f n) = 𝟙 _ := σ.s_g
    congr 1 <;> simp [h₁, h₂]
  · refine (congrArg₂ (· + ·) (blk_comp _ _ _ _ _ _ _ _) (blk_comp _ _ _ _ _ _ _ _)).trans ?_
    refine (blk_add _ _ _ _ _ _ _ _).trans (Eq.trans ?_ blk_one)
    congr 1
    · simpa using τ.id
    · simp
    · simp
    · simpa using σ.id

/-- **The Bott form functor** `[𝒪 —s→ 𝒪] ⊗ -`. -/
noncomputable def bottFunctor (s : R) (j : ℤ) :
    FormFunctor (freePerf R j) (freePerf R (j + 1)) where
  G := bottHom s j
  obj _ hE := isBoundedComplex_cone s hE
  w _ _ _ _ _ hf := isHomotopyEquiv_cone s hf
  conf _ hS _ _ _ := isDegreewiseSplit_cone s _ hS

/-- The Bott form functor on contractible complexes. -/
noncomputable def bottFunctorAcyclic (s : R) (j : ℤ) :
    FormFunctor (freeAcyclic R j) (freeAcyclic R (j + 1)) where
  G := bottHom s j
  obj _ hE := ⟨isBoundedComplex_cone s hE.1, isContractible_cone s hE.2⟩
  w _ _ _ _ _ hf := isHomotopyEquiv_cone s hf
  conf _ hS _ _ _ := isDegreewiseSplit_cone s _ hS

/-- The Bott form functor of a unit has contractible values. -/
noncomputable def bottFunctorUnit {s : R} (hs : IsUnit s) (j : ℤ) :
    FormFunctor (freePerf R j) (freeAcyclic R (j + 1)) where
  G := bottHom s j
  obj E hE := ⟨isBoundedComplex_cone s hE, isContractible_cone_of_isUnit s hs E⟩
  w _ _ _ _ _ hf := isHomotopyEquiv_cone s hf
  conf _ hS _ _ _ := isDegreewiseSplit_cone s _ hS

/-! ## The strict identities -/

theorem baseChange_id_map {a b : BasedFree R} (f : a ⟶ b) :
    (baseChange (RingHom.id R)).map f = f :=
  rfl

/-- Base change along the identity. -/
noncomputable def baseChangeIdIso (R : Type u) [CommRing R] :
    DualityData.Hom.Iso (baseChangeHom (RingHom.id R)) (DualityData.Hom.id (duality R)) where
  θ := NatIso.ofComponents (fun a ↦ Iso.refl a) fun f ↦
    (Category.comp_id _).trans (Category.id_comp _).symm
  compat a := by
    change 𝟙 a = 𝟙 a ≫ 𝟙 a ≫ tr (𝟙 a)
    rw [tr_id, Category.comp_id, Category.comp_id]

/-- Base change along a composite. -/
noncomputable def baseChangeCompIso (φ : R →+* R') (ψ : R' →+* R'') :
    DualityData.Hom.Iso (baseChangeHom (ψ.comp φ)) ((baseChangeHom φ).comp (baseChangeHom ψ)) where
  θ := NatIso.ofComponents (fun a ↦ Iso.refl _) fun f ↦
    (Category.comp_id _).trans (Category.id_comp _).symm
  compat a := by
    have h : (baseChange ψ).map (𝟙 ((baseChange φ).obj a)) =
        𝟙 ((baseChange ψ).obj ((baseChange φ).obj a)) := CategoryTheory.Functor.map_id _ _
    refine Eq.symm ((Category.id_comp _).trans ?_)
    refine (congrArg₂ (· ≫ ·) ((congrArg (· ≫ _) h).trans (Category.comp_id _)) tr_id).trans ?_
    exact Category.comp_id _

theorem freeBaseChange_id (j : ℤ) : freeBaseChange (RingHom.id R) j = FormFunctor.id _ :=
  FormFunctor.ext_G (DualityData.Hom.eq_of_iso_complex
    (((baseChangeIdIso R).shifted j).trans (DualityData.Hom.shiftedIdIso _ j)) (fun _ _ ↦ rfl)
    fun _ _ ↦ Category.comp_id _)

theorem freeBaseChange_comp (φ : R →+* R') (ψ : R' →+* R'') (j : ℤ) :
    freeBaseChange (ψ.comp φ) j = (freeBaseChange φ j).comp (freeBaseChange ψ j) :=
  FormFunctor.ext_G (DualityData.Hom.eq_of_iso_complex
    (((baseChangeCompIso φ ψ).shifted j).trans (DualityData.Hom.shiftedCompIso _ _ j))
    (fun _ _ ↦ rfl) fun _ _ ↦ Category.comp_id _)

theorem freeBaseChange_incl (φ : R →+* R') (j : ℤ) :
    (freeBaseChangeAcyclic φ j).comp (acyclicIncl R' j) =
      (acyclicIncl R j).comp (freeBaseChange φ j) :=
  FormFunctor.ext_G ((DualityData.Hom.comp_id _).trans (DualityData.Hom.id_comp _).symm)

theorem bottFunctor_incl (s : R) (j : ℤ) :
    (bottFunctorAcyclic s j).comp (acyclicIncl R (j + 1)) =
      (acyclicIncl R j).comp (bottFunctor s j) :=
  FormFunctor.ext_G ((DualityData.Hom.comp_id _).trans (DualityData.Hom.id_comp _).symm)

theorem bottFunctorUnit_incl {s : R} (hs : IsUnit s) (j : ℤ) :
    (bottFunctorUnit hs j).comp (acyclicIncl R (j + 1)) = bottFunctor s j :=
  FormFunctor.ext_G (DualityData.Hom.comp_id _)

theorem baseChange_tw (φ : R →+* R') (E : CochainComplex (BasedFree R) ℤ) (a b : ℤ) :
    (baseChange φ).map (tw E a b) =
      tw (((baseChange φ).mapHomologicalComplex _).obj E) a b := by
  by_cases h : a = b
  · subst h
    rw [tw_self, tw_self]
    exact CategoryTheory.Functor.map_id _ _
  · rw [tw_ne _ h, tw_ne _ h]
    exact (baseChange φ).map_zero _ _

/-- Base change commutes with the cones. -/
noncomputable def coneBaseChange (φ : R →+* R') (s : R) (E : CochainComplex (BasedFree R) ℤ) :
    ((baseChange φ).mapHomologicalComplex _).obj (cone s E) ≅
      cone (φ s) (((baseChange φ).mapHomologicalComplex _).obj E) :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ Iso.refl _) fun n m h ↦ by
    obtain rfl : n + 1 = m := h
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    refine (cone_d _ _ _).trans (Eq.trans ?_ (congrArg (baseChange φ).map (cone_d _ _ _)).symm)
    refine Eq.trans ?_ (baseChange_blk φ _ _ _ _).symm
    congr 1
    · exact ((baseChange φ).map_neg).symm
    · exact ((baseChange_smul φ s _).trans
        (congrArg (φ s • ·) (CategoryTheory.Functor.map_id _ _))).symm
    · exact ((baseChange φ).map_zero _ _).symm

theorem comp_aux {C : Type u} [Category.{v} C] {X Y : C} (A A' : X ⟶ Y) (B : X ⟶ X) (T : Y ⟶ Y)
    (hB : B = 𝟙 X) (hT : T = 𝟙 Y) (h : A = A') : A ≫ 𝟙 Y = 𝟙 X ≫ (B ≫ A') ≫ T := by
  subst hB hT h
  simp

theorem baseChange_swapHom (φ : R →+* R') (s : R) (j : ℤ) (E : CochainComplex (BasedFree R) ℤ)
    (n : ℤ) : (baseChange φ).map (swapHom s j E n) =
      swapHom (φ s) j (((baseChange φ).mapHomologicalComplex _).obj E) n := by
  refine (baseChange_blk φ _ _ _ _).trans ?_
  rw [swapHom, DualityData.map_sign, baseChange_tw, baseChange_tw, Functor.map_zero,
    Functor.map_zero]

/-- The Bott form functor commutes with base change. -/
noncomputable def bottBaseChangeIso (φ : R →+* R') (s : R) (j : ℤ) :
    DualityData.Hom.Iso ((bottHom s j).comp ((baseChangeHom φ).shifted (j + 1)))
      (((baseChangeHom φ).shifted j).comp (bottHom (φ s) j)) where
  θ := NatIso.ofComponents (coneBaseChange φ s) fun f ↦ by
    ext n : 1
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine (baseChange_blk φ _ _ _ _).trans ?_
    rw [Functor.map_zero, Functor.map_zero]
    rfl
  compat E := by
    ext n : 1
    exact comp_aux _ _ _ _ blk_one tr_id (baseChange_swapHom φ s j E n)

theorem bott_baseChange (φ : R →+* R') (s : R) (j : ℤ) :
    (bottFunctor s j).comp (freeBaseChange φ (j + 1)) =
      (freeBaseChange φ j).comp (bottFunctor (φ s) j) :=
  FormFunctor.ext_G (DualityData.Hom.eq_of_iso_complex (bottBaseChangeIso φ s j) (fun _ _ ↦ rfl)
    fun _ _ ↦ rfl)

end AtlasOfSpheres
