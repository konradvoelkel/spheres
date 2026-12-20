import AtlasOfSpheres.Theory.KTheory.FreeGWSpaces
import AtlasOfSpheres.Theory.KTheory.AlgebraicSimplices
import AtlasOfSpheres.Theory.Simplicial.CircleSmash
import AtlasOfSpheres.Theory.Stable.Motivic.EffectiveCover
import AtlasOfSpheres.Theory.KTheory.VectorBundleSheaf

/-!
# The hermitian K-theory spectrum `𝐊𝐐`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`KQ S : MotSpectrumOn S`, an `S¹ ∧ 𝔾ₘ`-spectrum over a scheme `S`.

* The `n`-th space (`kqSpace S n`) is `U ↦ GW^{[n]}(𝒪(U)[Δ^•])`: the Grothendieck–Witt space of the
  bounded complexes of based free modules with the duality `Hom(-, 𝒪[n])`, on the algebraic
  simplices over the ring of global functions, with the subspace of the contractible complexes
  collapsed to the base point.
* The structure map `(S¹ ∧ 𝒢𝒲^{[n]}) ∧ 𝔾ₘ ⟶ 𝒢𝒲^{[n+1]}` (`kqStructure S n`) is the product with the
  Bott element. A simplex `s : [p] → [1]` of the interval and a unit `a` give the affine function
  `pathElt a s` on the algebraic `p`-simplex, the path from `a` to `1`; `x` goes to the product of
  `x` with the Bott form of this function (`kqStructureApp_apply`). On the boundary of the interval,
  and for `a = 1`, the function is a unit, and the value is the base point.

## What is and is not proved

Proved: all the spaces are presheaves and the structure maps are maps of pointed motivic spaces.

That this is the spectrum `𝐊𝐐` of the literature is our argument and is not formalized. It is meant
for schemes on which `2` is invertible, and regular ones such as smooth schemes over a field. The
steps are: (1) a complex of vector bundles is free over local rings, so that `GW^{[n]}` of free
complexes and of perfect complexes agree Nisnevich locally; (2) the algebraic singular construction
`F ↦ F(- × Δ^•)` is an `𝔸¹`-equivalence; (3) the space of the contractible complexes is
contractible; (4) the form over the suspension of `𝔾ₘ` used here corresponds to the Bott element of
`ℙ¹` under `ℙ¹ ≃ S¹ ∧ 𝔾ₘ`, up to a unit of `GW`, which does not change the spectrum up to
equivalence.
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial TauCeti AlgebraicGeometry


noncomputable section

namespace AtlasOfSpheres

open MotSpaceFtOn


/-! ## The pointed simplicial sets `GW^{[j]}(R[Δ^•])` modulo the contractible complexes -/

/-- In degree `p`: the `p`-simplices of `GW^{[j]}(R[Δ^p])`, with those of the contractible complexes
collapsed to the base point. -/
def kqPt (j : ℤ) (R : CommRingCat.{u}) (p : SimplexCategoryᵒᵖ) : Pointed.{u} :=
  Collapse.pointed (acyclicSet ((algSimplex.obj R).obj p) j p) (acyclicSet_nonempty _ j p)

/-- The maps in the ring and in the simplex. -/
def kqPtMap (j : ℤ) {R R' : CommRingCat.{u}} {p q : SimplexCategoryᵒᵖ}
    (f : (algSimplex.obj R).obj p ⟶ (algSimplex.obj R').obj q) (θ : p ⟶ q) :
    kqPt j R p ⟶ kqPt j R' q :=
  Collapse.pointedMap (fun x ↦ ((freeGW j).obj _).map θ (((freeGW j).map f).app p x))
    (fun _ hx ↦ freeGW_obj_map_mem j θ (freeGW_map_mem f j p hx)) _ _

theorem kqPtMap_id (j : ℤ) (R : CommRingCat.{u}) (p : SimplexCategoryᵒᵖ) :
    kqPtMap j (𝟙 ((algSimplex.obj R).obj p)) (𝟙 p) = 𝟙 _ := by
  refine Pointed.Hom.ext (funext fun x ↦ Quot.inductionOn x fun x ↦ congrArg (Quot.mk _) ?_)
  have h₁ : ((freeGW j).map (𝟙 ((algSimplex.obj R).obj p))).app p x = x := by
    rw [CategoryTheory.Functor.map_id]
    rfl
  refine (congrArg (((freeGW j).obj _).map (𝟙 p)) h₁).trans ?_
  rw [CategoryTheory.Functor.map_id]
  rfl

theorem kqPtMap_comp (j : ℤ) {R R' R'' : CommRingCat.{u}} {p q r : SimplexCategoryᵒᵖ}
    (f : (algSimplex.obj R).obj p ⟶ (algSimplex.obj R').obj q) (θ : p ⟶ q)
    (g : (algSimplex.obj R').obj q ⟶ (algSimplex.obj R'').obj r) (η : q ⟶ r) :
    kqPtMap j (f ≫ g) (θ ≫ η) = kqPtMap j f θ ≫ kqPtMap j g η := by
  refine Pointed.Hom.ext (funext fun x ↦ Quot.inductionOn x fun x ↦ congrArg (Quot.mk _) ?_)
  have h₁ : ((freeGW j).map (f ≫ g)).app p x =
      ((freeGW j).map g).app p (((freeGW j).map f).app p x) := by
    rw [Functor.map_comp]
    rfl
  have h₂ : ((freeGW j).map g).app q (((freeGW j).obj _).map θ (((freeGW j).map f).app p x)) =
      ((freeGW j).obj _).map θ (((freeGW j).map g).app p (((freeGW j).map f).app p x)) :=
    ConcreteCategory.congr_hom (((freeGW j).map g).naturality θ) _
  refine (congrArg (((freeGW j).obj _).map (θ ≫ η)) h₁).trans ?_
  rw [Functor.map_comp]
  exact congrArg (((freeGW j).obj _).map η) h₂.symm

/-- **`R ↦ GW^{[j]}(R[Δ^•])`** modulo the contractible complexes, a functor to the simplicial
pointed sets. -/
def kqSimplicial (j : ℤ) : CommRingCat.{u} ⥤ SimplicialObject Pointed.{u} where
  obj R :=
    { obj := kqPt j R
      map := fun θ ↦ kqPtMap j ((algSimplex.obj R).map θ) θ
      map_id := fun p ↦ by rw [CategoryTheory.Functor.map_id, kqPtMap_id]
      map_comp := fun θ η ↦ by rw [Functor.map_comp, kqPtMap_comp] }
  map φ :=
    { app := fun p ↦ kqPtMap j ((algSimplex.map φ).app p) (𝟙 p)
      naturality := fun p q θ ↦ by
        dsimp only
        rw [← kqPtMap_comp, ← kqPtMap_comp, (algSimplex.map φ).naturality, Category.comp_id,
          Category.id_comp] }
  map_id R := NatTrans.ext (funext fun p ↦ by
    dsimp only
    rw [CategoryTheory.Functor.map_id]
    exact kqPtMap_id j R p)
  map_comp φ ψ := NatTrans.ext (funext fun p ↦ by
    dsimp only
    rw [Functor.map_comp, NatTrans.comp_app]
    exact (congrArg _ (Category.comp_id _).symm).trans (kqPtMap_comp j _ _ _ _))

/-! ## The Bott maps on them -/

/-- The Bott map of `e ∈ R[Δ^p]`. -/
def bottPt (j : ℤ) {R : CommRingCat.{u}} {p : SimplexCategoryᵒᵖ} (e : (algSimplex.obj R).obj p)
    (x : (kqPt j R p).X) : (kqPt (j + 1) R p).X :=
  Collapse.map ((bottMap _ e j).app p) (fun _ hx ↦ bottMap_mem e j p hx) x

theorem bottPt_natural (j : ℤ) {R R' : CommRingCat.{u}} {p q : SimplexCategoryᵒᵖ}
    (f : (algSimplex.obj R).obj p ⟶ (algSimplex.obj R').obj q) (θ : p ⟶ q)
    (e : (algSimplex.obj R).obj p) (x : (kqPt j R p).X) :
    (kqPtMap (j + 1) f θ).toFun (bottPt j e x) = bottPt j (f e) ((kqPtMap j f θ).toFun x) := by
  induction x using Quot.ind with | mk x
  refine congrArg (Quot.mk _) ?_
  have h₁ : ((freeGW (j + 1)).map f).app p ((bottMap _ e j).app p x) =
      (bottMap _ (f e) j).app p (((freeGW j).map f).app p x) :=
    ConcreteCategory.congr_hom (congr_app (bottMap_naturality f e j) p) x
  exact (congrArg (((freeGW (j + 1)).obj _).map θ) h₁).trans
    (ConcreteCategory.congr_hom ((bottMap _ (f e) j).naturality θ) _).symm

theorem bottPt_point (j : ℤ) {R : CommRingCat.{u}} {p : SimplexCategoryᵒᵖ}
    (e : (algSimplex.obj R).obj p) : bottPt j e (kqPt j R p).point = (kqPt (j + 1) R p).point :=
  Collapse.mk_eq (bottMap_mem e j p (acyclicSet_nonempty _ j p).some_mem)
    (acyclicSet_nonempty _ (j + 1) p).some_mem

theorem bottPt_of_isUnit (j : ℤ) {R : CommRingCat.{u}} {p : SimplexCategoryᵒᵖ}
    {e : (algSimplex.obj R).obj p} (he : IsUnit e) (x : (kqPt j R p).X) :
    bottPt j e x = (kqPt (j + 1) R p).point := by
  induction x using Quot.ind with | mk x
  exact Collapse.mk_eq (bottMap_mem_of_isUnit he j p x)
    (acyclicSet_nonempty _ (j + 1) p).some_mem

/-! ## The path from a unit to `1` -/

/-- The function `a · ∑_{s i = 0} tᵢ + ∑_{s i = 1} tᵢ` on the algebraic `p`-simplex, for a simplex
`s : [p] → [1]` of the interval: the path from `a` to `1`. -/
def pathElt {R : CommRingCat.{u}} (a : R) {p : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{u}).obj p) :
    (algSimplex.obj R).obj p :=
  AlgSimplex.comb (R := R) (p := p.unop.len)
    fun i ↦ if SSet.stdSimplex.asOrderHom s i = 0 then a else 1

theorem pathElt_map {R : CommRingCat.{u}} (a : R) {p q : SimplexCategoryᵒᵖ} (θ : p ⟶ q)
    (s : (Δ[1] : SSet.{u}).obj p) :
    (algSimplex.obj R).map θ (pathElt a s) = pathElt a ((Δ[1] : SSet.{u}).map θ s) :=
  AlgSimplex.map_comb (RingHom.id R) θ.unop.toOrderHom _

theorem pathElt_baseChange {R R' : CommRingCat.{u}} (φ : R ⟶ R') (a : R) {p : SimplexCategoryᵒᵖ}
    (s : (Δ[1] : SSet.{u}).obj p) :
    (algSimplex.map φ).app p (pathElt a s) = pathElt (φ a) s := by
  refine (AlgSimplex.map_comb φ.hom id _).trans ?_
  refine congrArg AlgSimplex.comb (funext fun i ↦ ?_)
  by_cases h : SSet.stdSimplex.asOrderHom s i = 0
  · exact (congrArg φ.hom (ite_eq_left h)).trans (ite_eq_left h).symm
  · exact (congrArg φ.hom (ite_eq_right h)).trans ((map_one φ.hom).trans (ite_eq_right h).symm)

theorem isUnit_pathElt {R : CommRingCat.{u}} {a : R} (ha : IsUnit a) {p : SimplexCategoryᵒᵖ}
    {s : (Δ[1] : SSet.{u}).obj p} (hs : s ∈ (SSet.boundary 1).obj p) : IsUnit (pathElt a s) := by
  have h : ∃ c : R, IsUnit c ∧
      (fun i ↦ if SSet.stdSimplex.asOrderHom s i = 0 then a else 1) = fun _ ↦ c := by
    have hs' : ¬ Function.Surjective (SSet.stdSimplex.asOrderHom s) := hs
    simp only [Function.Surjective, not_forall, not_exists] at hs'
    obtain ⟨b, hb⟩ := hs'
    by_cases h0 : b = 0
    · exact ⟨1, isUnit_one, funext fun i ↦ ite_eq_right (h0 ▸ hb i)⟩
    · exact ⟨a, ha, funext fun i ↦ ite_eq_left (by have := hb i; omega)⟩
  obtain ⟨c, hc, h⟩ := h
  rw [pathElt, h, AlgSimplex.comb_const]
  exact hc.map (AlgSimplex.C R _)

theorem isUnit_pathElt_one {R : CommRingCat.{u}} {p : SimplexCategoryᵒᵖ}
    (s : (Δ[1] : SSet.{u}).obj p) : IsUnit (pathElt (1 : R) s) := by
  have h : (fun i ↦ if SSet.stdSimplex.asOrderHom s i = 0 then (1 : R) else 1) = fun _ ↦ 1 :=
    funext fun i ↦ ite_self _
  rw [pathElt, h, AlgSimplex.comb_const]
  exact isUnit_one.map (AlgSimplex.C R _)

/-! ## The units of a smooth scheme as maps to `𝔾ₘ` -/

variable {S : Scheme.{u}}

/-- The unit of a map `U ⟶ 𝔾ₘ`. -/
def gmUnitOf {U : (SmFtSite S)ᵒᵖ} {n : SimplexCategoryᵒᵖ} (g : ((gm S).obj U).right.obj n) :
    ((smFtFunctions S).obj U : Type u)ˣ :=
  GroupScheme.Gm.pointsMulEquiv
    ((MorphismProperty.Over.forget smoothMorphisms ⊤ S).obj ((SmFtSite.toSm S).obj U.unop))
    ((MorphismProperty.Over.forget smoothMorphisms ⊤ S).map
      (show (SmFtSite.toSm S).obj U.unop ⟶ gmSm S from g))

open scoped MonObj in
theorem gmUnitOf_point (U : (SmFtSite S)ᵒᵖ) (n : SimplexCategoryᵒᵖ) :
    gmUnitOf (((gm S).obj U).point n) = 1 := by
  refine Eq.trans (congrArg (GroupScheme.Gm.pointsMulEquiv _) ?_)
    (map_one (GroupScheme.Gm.pointsMulEquiv
      ((MorphismProperty.Over.forget smoothMorphisms ⊤ S).obj ((SmFtSite.toSm S).obj U.unop))))
  rw [Hom.one_def]
  refine Over.OverMorphism.ext ?_
  change (toSmBase ((SmFtSite.toSm S).obj U.unop)).left ≫ _ = _ ≫ _
  rfl

theorem gmUnitOf_map {U V : (SmFtSite S)ᵒᵖ} (f : U ⟶ V) {n : SimplexCategoryᵒᵖ}
    (g : ((gm S).obj U).right.obj n) :
    (gmUnitOf (((gm S).map f).right.app n g) : (smFtFunctions S).obj V) =
      (smFtFunctions S).map f (gmUnitOf g) := by
  have h := GroupScheme.Gm.pointsMulEquiv_naturality
    ((MorphismProperty.Over.forget smoothMorphisms ⊤ S).map ((SmFtSite.toSm S).map f.unop))
    ((MorphismProperty.Over.forget smoothMorphisms ⊤ S).map
      (show (SmFtSite.toSm S).obj U.unop ⟶ gmSm S from g))
  exact congrArg Units.val h

theorem gmUnitOf_degree {U : (SmFtSite S)ᵒᵖ} {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (g : ((gm S).obj U).right.obj n) :
    gmUnitOf (((gm S).obj U).right.map θ g) = gmUnitOf g := rfl

/-! ## The spectrum -/

variable (S)

/-- The `n`-th space of `𝐊𝐐`: `U ↦ GW^{[n]}(𝒪(U)[Δ^•])` modulo the contractible complexes. -/
def kqSpace (j : ℤ) : MotSpaceFtOn S :=
  smFtFunctions S ⋙ kqSimplicial j ⋙ PointedSSet.fromSimplicialPointed

theorem kqStructure_map (j : ℤ) (U : (SmFtSite S)ᵒᵖ) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (s : (Δ[1] : SSet.{u}).obj n) (x : ((kqSpace S j).obj U).right.obj n)
    (a : ((gm S).obj U).right.obj n) :
    ((kqSpace S (j + 1)).obj U).right.map θ (bottPt j (R := (smFtFunctions S).obj U)
        (pathElt (gmUnitOf a : (smFtFunctions S).obj U) s) x) =
      bottPt j (R := (smFtFunctions S).obj U)
        (pathElt (gmUnitOf (((gm S).obj U).right.map θ a) : (smFtFunctions S).obj U)
          ((Δ[1] : SSet.{u}).map θ s)) (((kqSpace S j).obj U).right.map θ x) :=
  (bottPt_natural j _ θ _ x).trans (congrArg (fun e ↦ bottPt j e _) (pathElt_map _ θ s))

/-- The structure map over `U`: `(s, x, a) ↦ [𝒪 —path from a to 1→ 𝒪] ⊗ x`. -/
def kqStructureApp (j : ℤ) (U : (SmFtSite S)ᵒᵖ) :
    (PtSSet.circle.{u} ⊗ (kqSpace S j).obj U) ⊗ (gm S).obj U ⟶ (kqSpace S (j + 1)).obj U :=
  PtSSet.circleSmashLift
    (fun n s x a ↦ bottPt j (R := (smFtFunctions S).obj U)
      (pathElt (gmUnitOf a : (smFtFunctions S).obj U) s) x)
    (kqStructure_map S j U)
    (fun n s x a hs ↦ bottPt_of_isUnit j (isUnit_pathElt (gmUnitOf a).isUnit hs) x)
    (fun n s a ↦ bottPt_point j _)
    (fun n s x ↦ bottPt_of_isUnit j (by
      rw [gmUnitOf_point]
      exact isUnit_pathElt_one s) x)

theorem kqStructureApp_apply (j : ℤ) (U : (SmFtSite S)ᵒᵖ) {n : SimplexCategoryᵒᵖ}
    (s : (Δ[1] : SSet.{u}).obj n) (x : ((kqSpace S j).obj U).right.obj n)
    (a : ((gm S).obj U).right.obj n) :
    (kqStructureApp S j U).right.app n (PointedSSet.smashMk (PointedSSet.smashMk
      (PtSSet.circleQuotient.{u}.right.app n s) x) a) =
      bottPt j (R := (smFtFunctions S).obj U)
        (pathElt (gmUnitOf a : (smFtFunctions S).obj U) s) x := by
  unfold kqStructureApp
  exact PtSSet.circleSmashLift_apply _ (kqStructure_map S j U) _ _ _ n s x a

-- Without this option `rw [bottPt_natural]` below fails: the simplices of the interval, an
-- object of `Under`, are those of `Δ[1]` only by unfolding a type.
set_option backward.isDefEq.respectTransparency.types false in
/-- **The structure map `(S¹ ∧ 𝒢𝒲^{[j]}) ∧ 𝔾ₘ ⟶ 𝒢𝒲^{[j+1]}`**, the product with the Bott element. -/
def kqStructure (j : ℤ) : (circle S ⊗ kqSpace S j) ⊗ gm S ⟶ kqSpace S (j + 1) where
  app U := kqStructureApp S j U
  naturality U V f := by
    refine PtSSet.circleSmash_ext fun n s x a ↦ ?_
    let φ := (smFtFunctions S).map f
    have h₁ :
        bottPt j (pathElt (gmUnitOf (((gm S).map f).right.app n a) : (smFtFunctions S).obj V) s)
        ((kqPtMap j ((algSimplex.map φ).app n) (𝟙 n)).toFun x) =
        (kqPtMap (j + 1) ((algSimplex.map φ).app n) (𝟙 n)).toFun
          (bottPt j (pathElt (gmUnitOf a : (smFtFunctions S).obj U) s) x) := by
      rw [bottPt_natural, pathElt_baseChange, gmUnitOf_map]
    have e₁ : ((kqSpace S j).map f).right.app n x =
      (kqPtMap j ((algSimplex.map φ).app n) (𝟙 n)).toFun x := rfl
    have e₂ (y) : ((kqSpace S (j + 1)).map f).right.app n y =
      (kqPtMap (j + 1) ((algSimplex.map φ).app n) (𝟙 n)).toFun y := rfl
    have e₃ := kqStructureApp_apply S j U s x a
    have e₄ := kqStructureApp_apply S j V s (((kqSpace S j).map f).right.app n x)
      (((gm S).map f).right.app n a)
    refine Eq.trans ?_ (e₄.trans (h₁.trans ((e₂ _).symm.trans
      (congrArg (((kqSpace S (j + 1)).map f).right.app n) e₃.symm))))
    rfl

/-- **The hermitian K-theory spectrum `𝐊𝐐`** over `S`. -/
def KQ : MotSpectrumOn S where
  obj n := kqSpace S n
  σ n := kqStructure S n

end AtlasOfSpheres
