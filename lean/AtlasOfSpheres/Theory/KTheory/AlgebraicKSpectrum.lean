import AtlasOfSpheres.Theory.KTheory.HermitianKSpectrum

/-!
# The algebraic K-theory spectrum `𝐊𝐆𝐋`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`KGL S : MotSpectrumOn S`, an `S¹ ∧ 𝔾ₘ`-spectrum over a scheme `S`, built like `KQ`
(`HermitianKSpectrum.lean`) without the forms.

* `kTop 𝓔`: the loop space of the realization of Waldhausen's `wS•`, as the paths between points
  of the zero objects `|wS₀|`.
* Every space of the spectrum is `U ↦ K(𝒪(U)[Δ^•])`: this K-theory space of the bounded complexes
  of based free modules, with homotopy equivalences and degreewise split conflations, on the
  algebraic simplices over the ring of global functions, with the subspace of the contractible
  complexes collapsed to the base point. The `n`-th space takes the exact category of
  `freePerf R n`; only the duality, which is not used, depends on `n`.
* The structure map is the tensor product with the two-term complex `𝒪 —e→ 𝒪` of the path `e` from
  a unit to `1`, as in `KQ`.

## What is and is not proved

Proved: all the spaces are presheaves and the structure maps are maps of pointed motivic spaces.

That this is the spectrum `𝐊𝐆𝐋` of the literature is our argument and is not formalized. It is
meant for regular schemes such as smooth schemes over a field: (1) a complex of vector bundles is
free over local rings, so that the K-theory of free and of perfect complexes agree Nisnevich
locally; (2) the algebraic singular construction `F ↦ F(- × Δ^•)` is an `𝔸¹`-equivalence;
(3) the K-theory space of the contractible complexes is contractible; (4) the complex used here
corresponds to the Bott element of `ℙ¹` under `ℙ¹ ≃ S¹ ∧ 𝔾ₘ`, up to sign. The forgetful map
`𝐊𝐐 ⟶ 𝐊𝐆𝐋` is not defined.
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial TauCeti AlgebraicGeometry
open TauCeti.CategoryTheory TauCeti.CategoryTheory.classifyingSpace

noncomputable section

namespace AtlasOfSpheres

open MotSpaceFtOn FormCategory

/-! ## The K-theory space -/

section Loops

variable {X Y Z : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}}

/-- The paths in `|X|` between points of `|X₀|`. -/
abbrev loopsOn (X : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}) : Type _ :=
  HPullback (constRealization X).hom (constRealization X).hom

/-- The map of the spaces of paths of a map of simplicial categories. -/
noncomputable def loopsMap (α : X ⟶ Y) : C(loopsOn X, loopsOn Y) :=
  HPullback.map (α.app (op ⦋0⦌)).toFunctor.classifyingSpaceMap.hom
    (simplicialRealizationMap α).hom (α.app (op ⦋0⦌)).toFunctor.classifyingSpaceMap.hom
    (constRealization_naturality α) (constRealization_naturality α)

theorem loopsMap_id : loopsMap (𝟙 X) = ContinuousMap.id _ := by
  ext1 q
  exact Subtype.ext (Prod.ext (ConcreteCategory.congr_hom Functor.classifyingSpaceMap_id _)
    (Prod.ext (ContinuousMap.ext fun _ ↦ ConcreteCategory.congr_hom simplicialRealizationMap_id _)
      (ConcreteCategory.congr_hom Functor.classifyingSpaceMap_id _)))

theorem loopsMap_comp (α : X ⟶ Y) (β : Y ⟶ Z) :
    loopsMap (α ≫ β) = (loopsMap β).comp (loopsMap α) := by
  ext1 q
  exact Subtype.ext (Prod.ext (ConcreteCategory.congr_hom (Functor.classifyingSpaceMap_comp _ _) _)
    (Prod.ext (ContinuousMap.ext fun _ ↦
      ConcreteCategory.congr_hom (simplicialRealizationMap_comp α β) _)
      (ConcreteCategory.congr_hom (Functor.classifyingSpaceMap_comp _ _) _)))

end Loops

section

variable {C C' C'' : Type u} [Category.{u} C] [Preadditive C] [Category.{u} C']
  [Preadditive C'] [Category.{u} C''] [Preadditive C'']
  (𝓔 : FormCategory C) {𝓔' : FormCategory C'} {𝓔'' : FormCategory C''}
  [𝓔.w.IsMultiplicative] [𝓔'.w.IsMultiplicative] [𝓔''.w.IsMultiplicative]

/-- *The K-theory space* `Ω|wS• 𝓔|`: the paths in `|wS• 𝓔|` between points of the zero objects. -/
noncomputable def kTop : TopCat.{u} :=
  TopCat.of (loopsOn (waldhausenS 𝓔))

variable {𝓔}

/-- The map of K-theory spaces of an exact form functor. -/
noncomputable def kTopMap (Φ : FormFunctor 𝓔 𝓔') : kTop 𝓔 ⟶ kTop 𝓔' :=
  TopCat.ofHom (loopsMap Φ.mapWaldhausenS)

theorem kTopMap_id : kTopMap (FormFunctor.id 𝓔) = 𝟙 _ :=
  congrArg TopCat.ofHom ((congrArg loopsMap FormFunctor.mapWaldhausenS_id).trans loopsMap_id)

theorem kTopMap_comp (Φ : FormFunctor 𝓔 𝓔') (Ψ : FormFunctor 𝓔' 𝓔'') :
    kTopMap (Φ.comp Ψ) = kTopMap Φ ≫ kTopMap Ψ :=
  congrArg TopCat.ofHom
    ((congrArg loopsMap (FormFunctor.mapWaldhausenS_comp Φ Ψ)).trans (loopsMap_comp _ _))

/-- A strictly commutative square of exact form functors induces one of singular sets. -/
theorem kTopMap_square {D : Type u} [Category.{u} D] [Preadditive D]
    {𝓓 : FormCategory D} [𝓓.w.IsMultiplicative] {Φ : FormFunctor 𝓔 𝓔'} {Ψ : FormFunctor 𝓔' 𝓔''}
    {Φ' : FormFunctor 𝓔 𝓓} {Ψ' : FormFunctor 𝓓 𝓔''} (h : Φ.comp Ψ = Φ'.comp Ψ') :
    TopCat.toSSet.map (kTopMap Φ) ≫ TopCat.toSSet.map (kTopMap Ψ) =
      TopCat.toSSet.map (kTopMap Φ') ≫ TopCat.toSSet.map (kTopMap Ψ') := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← kTopMap_comp, ← kTopMap_comp, h]

end

/-! ## The K-theory spaces of free complexes -/

section Free

/-- The K-theory space of the bounded complexes of based free modules, as a functor of the ring. -/
noncomputable def freeKSpace (j : ℤ) : CommRingCat.{u} ⥤ SSet.{u} where
  obj R := TopCat.toSSet.obj (kTop (freePerf R j))
  map φ := TopCat.toSSet.map (kTopMap (freeBaseChange φ.hom j))
  map_id R := by
    rw [CommRingCat.hom_id, freeBaseChange_id, kTopMap_id, CategoryTheory.Functor.map_id]
  map_comp φ ψ := by
    rw [CommRingCat.hom_comp, freeBaseChange_comp, kTopMap_comp, Functor.map_comp]

/-- The same for the contractible complexes, with its map to `freeKSpace`. -/
noncomputable def acyclicKMap (R : Type u) [CommRing R] (j : ℤ) :
    TopCat.toSSet.obj (kTop (freeAcyclic R j)) ⟶ TopCat.toSSet.obj (kTop (freePerf R j)) :=
  TopCat.toSSet.map (kTopMap (acyclicIncl R j))

/-- The simplices of the K-theory space that come from contractible complexes. -/
noncomputable def acyclicKSet (R : CommRingCat.{u}) (j : ℤ) (p : SimplexCategoryᵒᵖ) :
    Set (((freeKSpace j).obj R).obj p) :=
  Set.range ((acyclicKMap R j).app p)

theorem acyclicKSet_nonempty (R : CommRingCat.{u}) (j : ℤ) (p : SimplexCategoryᵒᵖ) :
    (acyclicKSet R j p).Nonempty := by
  let c := ((hermitianRForget (freeAcyclic R j)).app (op ⦋0⦌)).toFunctor.obj (freeZero R j).val
  let v := vertex c
  let x : kTop (freeAcyclic R j) :=
    ⟨(v, ContinuousMap.const _ (constRealization (waldhausenS (freeAcyclic R j)) v), v),
      rfl, rfl⟩
  exact ⟨_, (TopCat.toSSetObjEquiv (kTop (freeAcyclic R j)) p).symm (ContinuousMap.const _ x), rfl⟩

theorem freeK_map_mem {R R' : CommRingCat.{u}} (φ : R ⟶ R') (j : ℤ) (p : SimplexCategoryᵒᵖ)
    {x : ((freeKSpace j).obj R).obj p} (hx : x ∈ acyclicKSet R j p) :
    ((freeKSpace j).map φ).app p x ∈ acyclicKSet R' j p := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨(TopCat.toSSet.map (kTopMap (freeBaseChangeAcyclic φ.hom j))).app p y, ?_⟩
  have h : TopCat.toSSet.map (kTopMap (freeBaseChangeAcyclic φ.hom j)) ≫ acyclicKMap R' j =
      acyclicKMap R j ≫ (freeKSpace j).map φ :=
    kTopMap_square (freeBaseChange_incl φ.hom j)
  exact congrArg (fun g ↦ (g.app p) y) h

theorem freeK_obj_map_mem {R : CommRingCat.{u}} (j : ℤ) {p q : SimplexCategoryᵒᵖ} (θ : p ⟶ q)
    {x : ((freeKSpace j).obj R).obj p} (hx : x ∈ acyclicKSet R j p) :
    ((freeKSpace j).obj R).map θ x ∈ acyclicKSet R j q := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨(TopCat.toSSet.obj (kTop (freeAcyclic R j))).map θ y,
    congrArg (fun g ↦ g y) ((acyclicKMap R j).naturality θ)⟩

/-! ### The Bott maps -/

/-- The map of K-theory spaces of the tensor product with `[𝒪 —s→ 𝒪]`. -/
noncomputable def bottKMap (R : CommRingCat.{u}) (s : R) (j : ℤ) :
    (freeKSpace j).obj R ⟶ (freeKSpace (j + 1)).obj R :=
  TopCat.toSSet.map (kTopMap (bottFunctor s j))

theorem bottKMap_naturality {R R' : CommRingCat.{u}} (φ : R ⟶ R') (s : R) (j : ℤ) :
    bottKMap R s j ≫ (freeKSpace (j + 1)).map φ = (freeKSpace j).map φ ≫ bottKMap R' (φ s) j := by
  exact kTopMap_square (bott_baseChange φ.hom s j)

theorem bottKMap_mem {R : CommRingCat.{u}} (s : R) (j : ℤ) (p : SimplexCategoryᵒᵖ)
    {x : ((freeKSpace j).obj R).obj p} (hx : x ∈ acyclicKSet R j p) :
    (bottKMap R s j).app p x ∈ acyclicKSet R (j + 1) p := by
  obtain ⟨y, rfl⟩ := hx
  have h : TopCat.toSSet.map (kTopMap (bottFunctorAcyclic s j)) ≫ acyclicKMap R (j + 1) =
      acyclicKMap R j ≫ bottKMap R s j :=
    kTopMap_square (bottFunctor_incl s j)
  exact ⟨_, congrArg (fun g ↦ (g.app p) y) h⟩

/-- The Bott map of a unit has values in the contractible complexes. -/
theorem bottKMap_mem_of_isUnit {R : CommRingCat.{u}} {s : R} (hs : IsUnit s) (j : ℤ)
    (p : SimplexCategoryᵒᵖ) (x : ((freeKSpace j).obj R).obj p) :
    (bottKMap R s j).app p x ∈ acyclicKSet R (j + 1) p := by
  have h : TopCat.toSSet.map (kTopMap (bottFunctorUnit hs j)) ≫ acyclicKMap R (j + 1) =
      bottKMap R s j := by
    rw [acyclicKMap, bottKMap, ← Functor.map_comp, ← kTopMap_comp, bottFunctorUnit_incl]
  exact ⟨_, congrArg (fun g ↦ (g.app p) x) h⟩

end Free

/-! ## The pointed simplicial sets `K(R[Δ^•])` modulo the contractible complexes -/

/-- In degree `p`: the `p`-simplices of `K(R[Δ^p])`, with those of the contractible complexes
collapsed to the base point. -/
def kglPt (j : ℤ) (R : CommRingCat.{u}) (p : SimplexCategoryᵒᵖ) : Pointed.{u} :=
  Collapse.pointed (acyclicKSet ((algSimplex.obj R).obj p) j p) (acyclicKSet_nonempty _ j p)

/-- The maps in the ring and in the simplex. -/
def kglPtMap (j : ℤ) {R R' : CommRingCat.{u}} {p q : SimplexCategoryᵒᵖ}
    (f : (algSimplex.obj R).obj p ⟶ (algSimplex.obj R').obj q) (θ : p ⟶ q) :
    kglPt j R p ⟶ kglPt j R' q :=
  Collapse.pointedMap (fun x ↦ ((freeKSpace j).obj _).map θ (((freeKSpace j).map f).app p x))
    (fun _ hx ↦ freeK_obj_map_mem j θ (freeK_map_mem f j p hx)) _ _

theorem kglPtMap_id (j : ℤ) (R : CommRingCat.{u}) (p : SimplexCategoryᵒᵖ) :
    kglPtMap j (𝟙 ((algSimplex.obj R).obj p)) (𝟙 p) = 𝟙 _ := by
  refine Pointed.Hom.ext (funext fun x ↦ Quot.inductionOn x fun x ↦ congrArg (Quot.mk _) ?_)
  have h₁ : ((freeKSpace j).map (𝟙 ((algSimplex.obj R).obj p))).app p x = x := by
    rw [CategoryTheory.Functor.map_id]
    rfl
  refine (congrArg (((freeKSpace j).obj _).map (𝟙 p)) h₁).trans ?_
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem kglPtMap_comp (j : ℤ) {R R' R'' : CommRingCat.{u}} {p q r : SimplexCategoryᵒᵖ}
    (f : (algSimplex.obj R).obj p ⟶ (algSimplex.obj R').obj q) (θ : p ⟶ q)
    (g : (algSimplex.obj R').obj q ⟶ (algSimplex.obj R'').obj r) (η : q ⟶ r) :
    kglPtMap j (f ≫ g) (θ ≫ η) = kglPtMap j f θ ≫ kglPtMap j g η := by
  refine Pointed.Hom.ext (funext fun x ↦ Quot.inductionOn x fun x ↦ congrArg (Quot.mk _) ?_)
  have h₁ : ((freeKSpace j).map (f ≫ g)).app p x =
      ((freeKSpace j).map g).app p (((freeKSpace j).map f).app p x) := by
    rw [Functor.map_comp]
    rfl
  have h₂ : ((freeKSpace j).map g).app q
      (((freeKSpace j).obj _).map θ (((freeKSpace j).map f).app p x)) =
      ((freeKSpace j).obj _).map θ
        (((freeKSpace j).map g).app p (((freeKSpace j).map f).app p x)) :=
    ConcreteCategory.congr_hom (((freeKSpace j).map g).naturality θ) _
  refine (congrArg (((freeKSpace j).obj _).map (θ ≫ η)) h₁).trans ?_
  rw [Functor.map_comp]
  exact congrArg (((freeKSpace j).obj _).map η) h₂.symm

/-- *`R ↦ K(R[Δ^•])`* modulo the contractible complexes, a functor to the simplicial
pointed sets. -/
def kglSimplicial (j : ℤ) : CommRingCat.{u} ⥤ SimplicialObject Pointed.{u} where
  obj R :=
    { obj := kglPt j R
      map := fun θ ↦ kglPtMap j ((algSimplex.obj R).map θ) θ
      map_id := fun p ↦ by rw [CategoryTheory.Functor.map_id, kglPtMap_id]
      map_comp := fun θ η ↦ by rw [Functor.map_comp, kglPtMap_comp] }
  map φ :=
    { app := fun p ↦ kglPtMap j ((algSimplex.map φ).app p) (𝟙 p)
      naturality := fun p q θ ↦ by
        dsimp only
        rw [← kglPtMap_comp, ← kglPtMap_comp, (algSimplex.map φ).naturality, Category.comp_id,
          Category.id_comp] }
  map_id R := NatTrans.ext (funext fun p ↦ by
    dsimp only
    rw [CategoryTheory.Functor.map_id]
    exact kglPtMap_id j R p)
  map_comp φ ψ := NatTrans.ext (funext fun p ↦ by
    dsimp only
    rw [Functor.map_comp, NatTrans.comp_app]
    exact (congrArg _ (Category.comp_id _).symm).trans (kglPtMap_comp j _ _ _ _))

/-! ## The Bott maps on them -/

/-- The Bott map of `e ∈ R[Δ^p]`. -/
def bottKPt (j : ℤ) {R : CommRingCat.{u}} {p : SimplexCategoryᵒᵖ} (e : (algSimplex.obj R).obj p)
    (x : (kglPt j R p).X) : (kglPt (j + 1) R p).X :=
  Collapse.map ((bottKMap _ e j).app p) (fun _ hx ↦ bottKMap_mem e j p hx) x

theorem bottKPt_natural (j : ℤ) {R R' : CommRingCat.{u}} {p q : SimplexCategoryᵒᵖ}
    (f : (algSimplex.obj R).obj p ⟶ (algSimplex.obj R').obj q) (θ : p ⟶ q)
    (e : (algSimplex.obj R).obj p) (x : (kglPt j R p).X) :
    (kglPtMap (j + 1) f θ).toFun (bottKPt j e x) = bottKPt j (f e) ((kglPtMap j f θ).toFun x) := by
  induction x using Quot.ind with | mk x
  refine congrArg (Quot.mk _) ?_
  have h₁ : ((freeKSpace (j + 1)).map f).app p ((bottKMap _ e j).app p x) =
      (bottKMap _ (f e) j).app p (((freeKSpace j).map f).app p x) :=
    ConcreteCategory.congr_hom (congr_app (bottKMap_naturality f e j) p) x
  exact (congrArg (((freeKSpace (j + 1)).obj _).map θ) h₁).trans
    (ConcreteCategory.congr_hom ((bottKMap _ (f e) j).naturality θ) _).symm

theorem bottKPt_point (j : ℤ) {R : CommRingCat.{u}} {p : SimplexCategoryᵒᵖ}
    (e : (algSimplex.obj R).obj p) : bottKPt j e (kglPt j R p).point = (kglPt (j + 1) R p).point :=
  Collapse.mk_eq (bottKMap_mem e j p (acyclicKSet_nonempty _ j p).some_mem)
    (acyclicKSet_nonempty _ (j + 1) p).some_mem

theorem bottKPt_of_isUnit (j : ℤ) {R : CommRingCat.{u}} {p : SimplexCategoryᵒᵖ}
    {e : (algSimplex.obj R).obj p} (he : IsUnit e) (x : (kglPt j R p).X) :
    bottKPt j e x = (kglPt (j + 1) R p).point := by
  induction x using Quot.ind with | mk x
  exact Collapse.mk_eq (bottKMap_mem_of_isUnit he j p x)
    (acyclicKSet_nonempty _ (j + 1) p).some_mem

/-! ## The spectrum -/

variable (S)

/-- The `n`-th space of `𝐊𝐆𝐋`: `U ↦ K(𝒪(U)[Δ^•])` modulo the contractible complexes. -/
def kglSpace (j : ℤ) : MotSpaceFtOn S :=
  smFtFunctions S ⋙ kglSimplicial j ⋙ PointedSSet.fromSimplicialPointed

theorem kglStructure_map (j : ℤ) (U : (SmFtSite S)ᵒᵖ) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (s : (Δ[1] : SSet.{u}).obj n) (x : ((kglSpace S j).obj U).right.obj n)
    (a : ((gm S).obj U).right.obj n) :
    ((kglSpace S (j + 1)).obj U).right.map θ (bottKPt j (R := (smFtFunctions S).obj U)
        (pathElt (gmUnitOf a : (smFtFunctions S).obj U) s) x) =
      bottKPt j (R := (smFtFunctions S).obj U)
        (pathElt (gmUnitOf (((gm S).obj U).right.map θ a) : (smFtFunctions S).obj U)
          ((Δ[1] : SSet.{u}).map θ s)) (((kglSpace S j).obj U).right.map θ x) :=
  (bottKPt_natural j _ θ _ x).trans (congrArg (fun e ↦ bottKPt j e _) (pathElt_map _ θ s))

/-- The structure map over `U`: `(s, x, a) ↦ [𝒪 —path from a to 1→ 𝒪] ⊗ x`. -/
def kglStructureApp (j : ℤ) (U : (SmFtSite S)ᵒᵖ) :
    (PtSSet.circle.{u} ⊗ (kglSpace S j).obj U) ⊗ (gm S).obj U ⟶ (kglSpace S (j + 1)).obj U :=
  PtSSet.circleSmashLift
    (fun n s x a ↦ bottKPt j (R := (smFtFunctions S).obj U)
      (pathElt (gmUnitOf a : (smFtFunctions S).obj U) s) x)
    (kglStructure_map S j U)
    (fun n s x a hs ↦ bottKPt_of_isUnit j (isUnit_pathElt (gmUnitOf a).isUnit hs) x)
    (fun n s a ↦ bottKPt_point j _)
    (fun n s x ↦ bottKPt_of_isUnit j (by
      rw [gmUnitOf_point]
      exact isUnit_pathElt_one s) x)

theorem kglStructureApp_apply (j : ℤ) (U : (SmFtSite S)ᵒᵖ) {n : SimplexCategoryᵒᵖ}
    (s : (Δ[1] : SSet.{u}).obj n) (x : ((kglSpace S j).obj U).right.obj n)
    (a : ((gm S).obj U).right.obj n) :
    (kglStructureApp S j U).right.app n (PointedSSet.smashMk (PointedSSet.smashMk
      (PtSSet.circleQuotient.{u}.right.app n s) x) a) =
      bottKPt j (R := (smFtFunctions S).obj U)
        (pathElt (gmUnitOf a : (smFtFunctions S).obj U) s) x := by
  unfold kglStructureApp
  exact PtSSet.circleSmashLift_apply _ (kglStructure_map S j U) _ _ _ n s x a

-- Without this option `rw [bottKPt_natural]` below fails: the simplices of the interval, an
-- object of `Under`, are those of `Δ[1]` only by unfolding a type.
set_option backward.isDefEq.respectTransparency.types false in
/-- *The structure map `(S¹ ∧ 𝒦) ∧ 𝔾ₘ ⟶ 𝒦`*, the product with the Bott element. -/
def kglStructure (j : ℤ) : (circle S ⊗ kglSpace S j) ⊗ gm S ⟶ kglSpace S (j + 1) where
  app U := kglStructureApp S j U
  naturality U V f := by
    refine PtSSet.circleSmash_ext fun n s x a ↦ ?_
    let φ := (smFtFunctions S).map f
    have h₁ :
        bottKPt j (pathElt (gmUnitOf (((gm S).map f).right.app n a) : (smFtFunctions S).obj V) s)
        ((kglPtMap j ((algSimplex.map φ).app n) (𝟙 n)).toFun x) =
        (kglPtMap (j + 1) ((algSimplex.map φ).app n) (𝟙 n)).toFun
          (bottKPt j (pathElt (gmUnitOf a : (smFtFunctions S).obj U) s) x) := by
      rw [bottKPt_natural, pathElt_baseChange, gmUnitOf_map]
    have e₁ : ((kglSpace S j).map f).right.app n x =
      (kglPtMap j ((algSimplex.map φ).app n) (𝟙 n)).toFun x := rfl
    have e₂ (y) : ((kglSpace S (j + 1)).map f).right.app n y =
      (kglPtMap (j + 1) ((algSimplex.map φ).app n) (𝟙 n)).toFun y := rfl
    have e₃ := kglStructureApp_apply S j U s x a
    have e₄ := kglStructureApp_apply S j V s (((kglSpace S j).map f).right.app n x)
      (((gm S).map f).right.app n a)
    refine Eq.trans ?_ (e₄.trans (h₁.trans ((e₂ _).symm.trans
      (congrArg (((kglSpace S (j + 1)).map f).right.app n) e₃.symm))))
    rfl

/-- *The algebraic K-theory spectrum `𝐊𝐆𝐋`* over `S`. -/
def KGL : MotSpectrumOn S where
  obj n := kglSpace S n
  σ n := kglStructure S n

end AtlasOfSpheres
