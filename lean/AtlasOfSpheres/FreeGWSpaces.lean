import AtlasOfSpheres.FreeBaseChange
import Mathlib.CategoryTheory.Category.Pointed

/-!
# Grothendieck–Witt spaces of free complexes, as functors

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

* `gwTop 𝓔`: the Grothendieck–Witt space of a form category, as the homotopy pullback of
  `GrothendieckWittHigher.lean` without a choice of base point.
* `freeGW j`: the functor `R ↦ Sing GW^{[j]}(R)` on commutative rings, for the bounded complexes of
  based free modules.
* `acyclicSet R j p`: its `p`-simplices that come from the contractible complexes. They are carried
  to each other by base change, by the simplicial operators and by the Bott maps.
* `bottMap R s j : GW^{[j]}(R) ⟶ GW^{[j+1]}(R)`, natural in `R` (`bottMap_naturality`), with values
  in the contractible complexes if `s` is a unit (`bottMap_mem_of_isUnit`).
* `Collapse A`: a set with a subset collapsed to a point.

The space of the contractible complexes is contractible, so that collapsing it does not change the
homotopy type. This is our argument and is not formalized.
-/

open CategoryTheory Limits Opposite Simplicial

namespace AtlasOfSpheres

universe u

open FormCategory

section

variable {C : Type u} [Category.{u} C] [Preadditive C] [HasBinaryBiproducts C]
  {C' : Type u} [Category.{u} C'] [Preadditive C'] [HasBinaryBiproducts C']
  {C'' : Type u} [Category.{u} C''] [Preadditive C''] [HasBinaryBiproducts C'']
  (𝓔 : FormCategory C) {𝓔' : FormCategory C'} {𝓔'' : FormCategory C''}
  [𝓔.w.IsMultiplicative] [𝓔'.w.IsMultiplicative] [𝓔''.w.IsMultiplicative]
  [𝓔.w.RespectsIso] [𝓔'.w.RespectsIso] [𝓔''.w.RespectsIso]

/-- **The Grothendieck–Witt space without a choice of base point**: the homotopy pullback of
`|(wR• 𝓔)_h| → |wS• 𝓔|` and the space `|wS₀ 𝓔|` of the zero objects. -/
noncomputable def gwTop : TopCat.{u} :=
  TopCat.of (sqPullback (hermitianRForget 𝓔))

variable {𝓔}

/-- **The map of Grothendieck–Witt spaces** of an exact form functor. -/
noncomputable def gwTopMap (Φ : FormFunctor 𝓔 𝓔') (hD : 𝓔.IsDualClosed) (hc : 𝓔.ConfDualClosed) :
    gwTop 𝓔 ⟶ gwTop 𝓔' :=
  TopCat.ofHom (sqMap (Φ.mapHermitianR hD hc) Φ.mapWaldhausenS
    (Φ.hermitianRForget_comp_mapWaldhausenS hD hc))

theorem sqMap_congr {X Y X' Y' : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}} {φ : X ⟶ Y} {φ' : X' ⟶ Y'}
    {α α' : X ⟶ X'} {β β' : Y ⟶ Y'} (hα : α = α') (hβ : β = β') (h : φ ≫ β = α ≫ φ')
    (h' : φ ≫ β' = α' ≫ φ') : sqMap α β h = sqMap α' β' h' := by
  subst hα hβ
  rfl

theorem gwTopMap_id (hD : 𝓔.IsDualClosed) (hc : 𝓔.ConfDualClosed) :
    gwTopMap (FormFunctor.id 𝓔) hD hc = 𝟙 _ :=
  congrArg TopCat.ofHom ((sqMap_congr (FormFunctor.mapHermitianR_id hD hc)
    FormFunctor.mapWaldhausenS_id _ rfl).trans (sqMap_id (hermitianRForget 𝓔) rfl))

omit [𝓔.w.RespectsIso] in
theorem gwTopMap_comp (Φ : FormFunctor 𝓔 𝓔') (Ψ : FormFunctor 𝓔' 𝓔'') (hD : 𝓔.IsDualClosed)
    (hc : 𝓔.ConfDualClosed) (hD' : 𝓔'.IsDualClosed) (hc' : 𝓔'.ConfDualClosed) :
    gwTopMap (Φ.comp Ψ) hD hc = gwTopMap Φ hD hc ≫ gwTopMap Ψ hD' hc' :=
  congrArg TopCat.ofHom ((sqMap_congr (FormFunctor.mapHermitianR_comp Φ Ψ hD hc hD' hc')
    (FormFunctor.mapWaldhausenS_comp Φ Ψ) _
      (by rw [← Category.assoc, Φ.hermitianRForget_comp_mapWaldhausenS hD hc, Category.assoc,
        Ψ.hermitianRForget_comp_mapWaldhausenS hD' hc', Category.assoc])).trans
          (sqMap_comp (Φ.mapHermitianR hD hc) Φ.mapWaldhausenS
            (Φ.hermitianRForget_comp_mapWaldhausenS hD hc) (Ψ.mapHermitianR hD' hc')
            Ψ.mapWaldhausenS (Ψ.hermitianRForget_comp_mapWaldhausenS hD' hc') _))

omit [𝓔.w.RespectsIso] in
/-- A strictly commutative square of exact form functors induces one of singular sets. -/
theorem gwTopMap_square {D : Type u} [Category.{u} D] [Preadditive D] [HasBinaryBiproducts D]
    {𝓓 : FormCategory D} [𝓓.w.IsMultiplicative] [𝓓.w.RespectsIso] {Φ : FormFunctor 𝓔 𝓔'}
    {Ψ : FormFunctor 𝓔' 𝓔''} {Φ' : FormFunctor 𝓔 𝓓} {Ψ' : FormFunctor 𝓓 𝓔''}
    (h : Φ.comp Ψ = Φ'.comp Ψ') (hD : 𝓔.IsDualClosed) (hc : 𝓔.ConfDualClosed)
    (hD' : 𝓔'.IsDualClosed) (hc' : 𝓔'.ConfDualClosed) (hD'' : 𝓓.IsDualClosed)
    (hc'' : 𝓓.ConfDualClosed) :
    TopCat.toSSet.map (gwTopMap Φ hD hc) ≫ TopCat.toSSet.map (gwTopMap Ψ hD' hc') =
      TopCat.toSSet.map (gwTopMap Φ' hD hc) ≫ TopCat.toSSet.map (gwTopMap Ψ' hD'' hc'') := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← gwTopMap_comp, ← gwTopMap_comp, h]

end

/-! ## Collapsing a subset -/

/-- The quotient of a type in which a subset becomes a point. -/
def Collapse {X : Type u} (A : Set X) : Type u :=
  Quot fun x y : X ↦ x ∈ A ∧ y ∈ A

namespace Collapse

variable {X Y Z : Type u} {A : Set X} {B : Set Y}

/-- The class of an element. -/
def mk (A : Set X) (x : X) : Collapse A :=
  Quot.mk _ x

theorem mk_eq {x y : X} (hx : x ∈ A) (hy : y ∈ A) : mk A x = mk A y :=
  Quot.sound ⟨hx, hy⟩

/-- The collapsed type, pointed by the class of the subset. -/
noncomputable def pointed (A : Set X) (h : A.Nonempty) : Pointed.{u} :=
  ⟨Collapse A, mk A h.some⟩

theorem point_eq (h : A.Nonempty) {x : X} (hx : x ∈ A) : (pointed A h).point = mk A x :=
  mk_eq h.some_mem hx

/-- A map that respects the subsets. -/
def map (f : X → Y) (h : ∀ x ∈ A, f x ∈ B) : Collapse A → Collapse B :=
  Quot.map f fun _ _ hxy ↦ ⟨h _ hxy.1, h _ hxy.2⟩

/-- The same as a map of pointed types. -/
def pointedMap (f : X → Y) (h : ∀ x ∈ A, f x ∈ B) (hA : A.Nonempty) (hB : B.Nonempty) :
    pointed A hA ⟶ pointed B hB :=
  ⟨map f h, (mk_eq (h _ hA.some_mem) hB.some_mem)⟩

end Collapse

/-! ## The Grothendieck–Witt spaces of free complexes, modulo the contractible complexes -/

section Free

/-- The Grothendieck–Witt space of the bounded complexes of based free modules, as a functor of the
ring. -/
noncomputable def freeGW (j : ℤ) : CommRingCat.{u} ⥤ SSet.{u} where
  obj R := TopCat.toSSet.obj (gwTop (freePerf R j))
  map φ := TopCat.toSSet.map
    (gwTopMap (freeBaseChange φ.hom j) freePerf_isDualClosed freePerf_confDualClosed)
  map_id R := by
    rw [CommRingCat.hom_id, freeBaseChange_id, gwTopMap_id, CategoryTheory.Functor.map_id]
  map_comp φ ψ := by
    rw [CommRingCat.hom_comp, freeBaseChange_comp, gwTopMap_comp _ _ _ _ freePerf_isDualClosed
      freePerf_confDualClosed, Functor.map_comp]

/-- The same for the contractible complexes, with its map to `freeGW`. -/
noncomputable def acyclicMap (R : Type u) [CommRing R] (j : ℤ) :
    TopCat.toSSet.obj (gwTop (freeAcyclic R j)) ⟶ TopCat.toSSet.obj (gwTop (freePerf R j)) :=
  TopCat.toSSet.map (gwTopMap (acyclicIncl R j) freeAcyclic_isDualClosed freeAcyclic_confDualClosed)

/-- The simplices of the Grothendieck–Witt space that come from contractible complexes. -/
noncomputable def acyclicSet (R : CommRingCat.{u}) (j : ℤ) (p : SimplexCategoryᵒᵖ) :
    Set (((freeGW j).obj R).obj p) :=
  Set.range ((acyclicMap R j).app p)

instance (R : Type u) [CommRing R] : HasZeroObject (BasedFree R) :=
  ⟨⟨BasedFree.zero R, BasedFree.isZero_zero⟩⟩

open ZeroObject

theorem isContractible_zero (R : Type u) [CommRing R] :
    IsContractible (0 : CochainComplex (BasedFree R) ℤ) :=
  ⟨Homotopy.ofEq ((isZero_zero _).eq_of_src _ _)⟩

/-- The zero flag of complexes. -/
noncomputable abbrev freeZeroFlag (R : Type u) [CommRing R] :
    Arr (Dbl 0) ⥤ CochainComplex (BasedFree R) ℤ :=
  (Functor.const _).obj 0

theorem isFlag_freeZeroFlag (R : Type u) [CommRing R] (j : ℤ) :
    IsFlag (freeAcyclic R j) (freeZeroFlag R) where
  zero _ := isZero_zero _
  obj _ := ⟨⟨0, 0, fun n _ ↦ (HomologicalComplex.eval _ _ n).map_isZero (isZero_zero _)⟩,
    isContractible_zero R⟩
  conf _ _ _ _ _ n :=
    have h : IsZero ((0 : CochainComplex (BasedFree R) ℤ).X n) :=
      (HomologicalComplex.eval _ _ n).map_isZero (isZero_zero _)
    ⟨{ r := 0, s := 0, f_r := h.eq_of_src _ _, s_g := h.eq_of_src _ _, id := h.eq_of_src _ _ }⟩

/-- The zero space of the contractible complexes. -/
noncomputable def freeZero (R : Type u) [CommRing R] (j : ℤ) : (freeAcyclic R j).ZeroSpace :=
  ZeroSpace.ofIsZero _ (freeZeroFlag R) (Functor.isZero _ fun _ ↦ isZero_zero _)
    (isFlag_freeZeroFlag R j)

theorem acyclicSet_nonempty (R : CommRingCat.{u}) (j : ℤ) (p : SimplexCategoryᵒᵖ) :
    (acyclicSet R j p).Nonempty :=
  ⟨_, (TopCat.toSSetObjEquiv (gwTop (freeAcyclic R j)) p).symm
    (ContinuousMap.const _ (sqVertex (hermitianRForget (freeAcyclic R j)) (freeZero R j).1)), rfl⟩

theorem freeGW_map_mem {R R' : CommRingCat.{u}} (φ : R ⟶ R') (j : ℤ) (p : SimplexCategoryᵒᵖ)
    {x : ((freeGW j).obj R).obj p} (hx : x ∈ acyclicSet R j p) :
    ((freeGW j).map φ).app p x ∈ acyclicSet R' j p := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨(TopCat.toSSet.map (gwTopMap (freeBaseChangeAcyclic φ.hom j) freeAcyclic_isDualClosed
    freeAcyclic_confDualClosed)).app p y, ?_⟩
  have h : TopCat.toSSet.map (gwTopMap (freeBaseChangeAcyclic φ.hom j) freeAcyclic_isDualClosed
      freeAcyclic_confDualClosed) ≫ acyclicMap R' j = acyclicMap R j ≫ (freeGW j).map φ :=
    gwTopMap_square (freeBaseChange_incl φ.hom j) _ _ _ _ _ _
  exact congrArg (fun g ↦ (g.app p) y) h

theorem freeGW_obj_map_mem {R : CommRingCat.{u}} (j : ℤ) {p q : SimplexCategoryᵒᵖ} (θ : p ⟶ q)
    {x : ((freeGW j).obj R).obj p} (hx : x ∈ acyclicSet R j p) :
    ((freeGW j).obj R).map θ x ∈ acyclicSet R j q := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨(TopCat.toSSet.obj (gwTop (freeAcyclic R j))).map θ y,
    congrArg (fun g ↦ g y) ((acyclicMap R j).naturality θ)⟩

/-! ### The Bott maps -/

/-- The map of Grothendieck–Witt spaces of the Bott form functor `[𝒪 —s→ 𝒪] ⊗ -`. -/
noncomputable def bottMap (R : CommRingCat.{u}) (s : R) (j : ℤ) :
    (freeGW j).obj R ⟶ (freeGW (j + 1)).obj R :=
  TopCat.toSSet.map (gwTopMap (bottFunctor s j) freePerf_isDualClosed freePerf_confDualClosed)

theorem bottMap_naturality {R R' : CommRingCat.{u}} (φ : R ⟶ R') (s : R) (j : ℤ) :
    bottMap R s j ≫ (freeGW (j + 1)).map φ = (freeGW j).map φ ≫ bottMap R' (φ s) j := by
  exact gwTopMap_square (bott_baseChange φ.hom s j) _ _ _ _ _ _

theorem bottMap_mem {R : CommRingCat.{u}} (s : R) (j : ℤ) (p : SimplexCategoryᵒᵖ)
    {x : ((freeGW j).obj R).obj p} (hx : x ∈ acyclicSet R j p) :
    (bottMap R s j).app p x ∈ acyclicSet R (j + 1) p := by
  obtain ⟨y, rfl⟩ := hx
  have h : TopCat.toSSet.map (gwTopMap (bottFunctorAcyclic s j) freeAcyclic_isDualClosed
      freeAcyclic_confDualClosed) ≫ acyclicMap R (j + 1) = acyclicMap R j ≫ bottMap R s j :=
    gwTopMap_square (bottFunctor_incl s j) _ _ _ _ _ _
  exact ⟨_, congrArg (fun g ↦ (g.app p) y) h⟩

/-- **The Bott map of a unit has values in the contractible complexes.** -/
theorem bottMap_mem_of_isUnit {R : CommRingCat.{u}} {s : R} (hs : IsUnit s) (j : ℤ)
    (p : SimplexCategoryᵒᵖ) (x : ((freeGW j).obj R).obj p) :
    (bottMap R s j).app p x ∈ acyclicSet R (j + 1) p := by
  have h : TopCat.toSSet.map (gwTopMap (bottFunctorUnit hs j) freePerf_isDualClosed
      freePerf_confDualClosed) ≫ acyclicMap R (j + 1) = bottMap R s j := by
    rw [acyclicMap, bottMap, ← Functor.map_comp, ← gwTopMap_comp, bottFunctorUnit_incl]
  exact ⟨_, congrArg (fun g ↦ (g.app p) x) h⟩

end Free

end AtlasOfSpheres
