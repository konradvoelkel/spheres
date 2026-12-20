import AtlasOfSpheres.Theory.Realization.RealizationPi
import AtlasOfSpheres.Theory.Realization.SingularSmash
import AtlasOfSpheres.Theory.Realization.EqLoopsEval
import AtlasOfSpheres.Theory.Simplicial.PointedZero
import AtlasOfSpheres.Theory.Equivariant.EquivariantSuspension

/-!
# The map from the motivic spheres to the points of the spheres

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For a realization functor with a loop in the points of `𝔾ₘ` and a map of the points of `𝔾ₘ` to
the circle (`GmSphere`), the motivic sphere `S^{d+q,q} = S^d ∧ 𝔾ₘ^{∧q}` maps to the pointed motivic
space `U ↦ Sing Map(T(U), S^{d+qσ})`: the simplicial sphere `S^d` by TauCeti's cube map to the
points of `S^d`, the factor `𝔾ₘ` by the map of points to the circle, and the factors together by
the smash maps of the representation spheres.

## Main definitions

* `Realization.spaceSmash`: the pairing of the spaces `Map(T(-), K)` under an equivariant pairing.
* `PtSSet.sphereTop`: the simplicial sphere `S^d` to the singular simplicial set of `S^d`.
* `Realization.gmPowMap`: `𝔾ₘ^{∧q}` to `Map(T(-), S^{qσ})`.
* `Realization.sphereMap`: the map `S^{d+q,q} ⟶ Map(T(-), S^{d+qσ})`.

## Generality

Any realization functor over any base scheme with the data of a `GmLoop` and a `GmSphere`; over
`ℂ` the circle is `S¹`, over `ℝ` with conjugation `S^σ` (`ComplexRealization.lean`).

## References

None read for this file: the construction is ours.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory TauCeti AlgebraicGeometry


noncomputable section

namespace AtlasOfSpheres

namespace Realization

open PtSSet

variable {S : Scheme.{u}} (R : Realization S Unit)

/-! ### Pairings -/

section Pairing

variable {K₁ K₂ K₃ : EqSpace.{u}} (μ : C(K₁.X × K₂.X, K₃.X))
  (hl : ∀ y, μ (K₁.pt, y) = K₃.pt) (hr : ∀ x, μ (x, K₂.pt) = K₃.pt)
  (ha : ∀ x y, μ (K₁.act x, K₂.act y) = K₃.act (μ (x, y)))

/-- The pairing of equivariant maps. -/
def mapsPair (U : SmFtSite S) : C(R.maps K₁ U × R.maps K₂ U, R.maps K₃ U) where
  toFun q := ⟨⟨fun x ↦ μ (q.1.val x, q.2.val x), by fun_prop⟩, fun h x ↦ by
    refine Eq.trans ?_ (ha _ _)
    exact congrArg μ (Prod.ext (q.1.property h x) (q.2.property h x))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h₁ : Continuous fun p : (R.maps K₁ U × R.maps K₂ U) × (PUnit.{u + 1} × R.T.obj U) ↦
        p.1.1.val p.2 := ((continuous_subtypeVal.comp continuous_fst).comp continuous_fst).eval
          continuous_snd
    have h₂ : Continuous fun p : (R.maps K₁ U × R.maps K₂ U) × (PUnit.{u + 1} × R.T.obj U) ↦
        p.1.2.val p.2 := ((continuous_subtypeVal.comp continuous_snd).comp continuous_fst).eval
          continuous_snd
    exact μ.continuous.comp (h₁.prodMk h₂)

/-- **The pairing of the spaces `Map(T(-), K)`** under an equivariant pairing that is based in each
variable. -/
def spaceSmash : R.space K₁ ⊗ R.space K₂ ⟶ R.space K₃ where
  app V := singSmash (R.mapsPair μ ha V.unop)
    (fun g ↦ Subtype.ext (ContinuousMap.ext fun x ↦ hl (g.val x)))
    (fun f ↦ Subtype.ext (ContinuousMap.ext fun x ↦ hr (f.val x)))
  naturality V V' f := by
    apply PointedSSet.tensor_ext
    intro n x y
    rfl

end Pairing

/-- A map out of the restriction of a smash product. -/
def restrictTensor {A B : MotSpaceOn S} {C D E : MotSpaceFtOn S}
    (a : (MotSpaceOn.restrictFt S).obj A ⟶ C) (b : (MotSpaceOn.restrictFt S).obj B ⟶ D)
    (m : C ⊗ D ⟶ E) : (MotSpaceOn.restrictFt S).obj (A ⊗ B) ⟶ E :=
  (show (MotSpaceOn.restrictFt S).obj (A ⊗ B) ⟶ C ⊗ D from
    { app V := a.app V ⊗ₘ b.app V
      naturality V V' f := by
        refine (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans ?_
        refine Eq.trans ?_ (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm
        exact congrArg₂ _ (a.naturality f) (b.naturality f) }) ≫ m

/-! ### Constant maps -/

/-- The constant maps at the fixed points. -/
def constMaps (K : EqSpace.{u}) (U : SmFtSite S) : C(K.Fix, R.maps K U) where
  toFun k := ⟨ContinuousMap.const _ k.val, fun _ _ ↦ k.property.symm⟩
  continuous_toFun := (ContinuousMap.continuous_const'.comp continuous_subtypeVal).subtype_mk _

/-- A based map to the fixed points gives a map to the constant maps. -/
def constToSpace {X : PointedSSet.{u}} {K : EqSpace.{u}} (j : X ⟶ sing K.Fix K.fixPt) :
    (Functor.const _).obj X ⟶ R.space K where
  app V := j ≫ singMap (TopCat.ofHom (R.constMaps K V.unop)) rfl
  naturality V V' f := by
    ext n x
    rfl

/-! ### The multiplicative group -/

variable {R} in
/-- The graph of a morphism to `𝔾ₘ`. -/
def gmGraph {V : SmFtSite S} (u : (SmFtSite.toSm S).obj V ⟶ gmSm S) :
    V ⟶ (SmFtSite.gmProd S).obj V :=
  SmFtSite.homMk (pullback.lift u.left (𝟙 _)
    ((MorphismProperty.Over.w u).trans (Category.id_comp _).symm))
    ((pullback.lift_snd_assoc _ _ _ _).trans (Category.id_comp _))

/-- The point of `𝔾ₘ` of a morphism `V ⟶ 𝔾ₘ` and a point of `V`. -/
def gmPoint {V : SmFtSite S} (u : (SmFtSite.toSm S).obj V ⟶ gmSm S) : C(R.T.obj V, R.Gm) :=
  ⟨fun x ↦ (R.gmEquiv V (R.T.map (gmGraph u) x)).1, by fun_prop⟩

/-- The graph of a morphism to `𝔾ₘ` is natural in the scheme. -/
lemma gmGraph_natural {V V' : SmFtSite S} (f : V' ⟶ V) (u : (SmFtSite.toSm S).obj V ⟶ gmSm S) :
    gmGraph ((SmFtSite.toSm S).map f ≫ u) ≫ (SmFtSite.gmProd S).map f = f ≫ gmGraph u := by
  refine SmFtSite.hom_ext (pullback.hom_ext ?_ ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (gmMap_fst V'.str V.str f.hom.left
      (MorphismProperty.Over.w f.hom))).trans ?_)
    exact (pullback.lift_fst _ _ _).trans ((congrArg (f.hom.left ≫ ·)
      (pullback.lift_fst _ _ _)).symm.trans (Category.assoc _ _ _).symm)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (gmMap_snd V'.str V.str f.hom.left
      (MorphismProperty.Over.w f.hom))).trans ?_)
    refine (pullback.lift_snd_assoc _ _ _ _).trans ((Category.id_comp _).trans ?_)
    exact ((Category.assoc _ _ _).trans ((congrArg (f.hom.left ≫ ·)
      (pullback.lift_snd _ _ _)).trans (Category.comp_id _))).symm

/-- The point of `𝔾ₘ` of a morphism is natural in the scheme. -/
lemma gmPoint_natural {V V' : SmFtSite S} (f : V' ⟶ V) (u : (SmFtSite.toSm S).obj V ⟶ gmSm S)
    (x : R.T.obj V') :
    R.gmPoint ((SmFtSite.toSm S).map f ≫ u) x = R.gmPoint u (R.T.map f x) := by
  have h₁ := R.gmEquiv_natural f (R.T.map (gmGraph ((SmFtSite.toSm S).map f ≫ u)) x)
  have h₂ : R.T.map ((SmFtSite.gmProd S).map f) (R.T.map (gmGraph ((SmFtSite.toSm S).map f ≫ u)) x)
      = R.T.map (gmGraph u) (R.T.map f x) :=
    (ConcreteCategory.congr_hom (R.T.map_comp _ _) x).symm.trans
      ((congrArg (fun g ↦ R.T.map g x) (gmGraph_natural f u)).trans
        (ConcreteCategory.congr_hom (R.T.map_comp _ _) x))
  rw [h₂] at h₁
  exact (congrArg Prod.fst h₁).symm

/-- The point of `𝔾ₘ` of a morphism is equivariant. -/
lemma gmPoint_act {V : SmFtSite S} (u : (SmFtSite.toSm S).obj V ⟶ gmSm S) (x : R.T.obj V) :
    R.gmPoint u (R.actOn V () x) = R.actGm () (R.gmPoint u x) :=
  (congrArg (fun y ↦ (R.gmEquiv V y).1) (R.map_act (gmGraph u) () x)).trans
    (congrArg Prod.fst (R.gmEquiv_act V () (R.T.map (gmGraph u) x)))

/-- The graph of the constant morphism at `1` is the unit section `V ⟶ 𝔾ₘ × V`. -/
lemma gmGraph_one (V : SmFtSite S) :
    gmGraph (toSmBase _ ≫ gmOne S : (SmFtSite.toSm S).obj V ⟶ gmSm S) =
      (SmFtSite.gmUnit S).app V := rfl

variable {R} in
/-- The point of `𝔾ₘ` of the constant morphism at `1` is the unit of the loop. -/
lemma gmPoint_one {ε : Bool} (l : R.GmLoop ε) {V : SmFtSite S} (x : R.T.obj V) :
    R.gmPoint (toSmBase _ ≫ gmOne S : (SmFtSite.toSm S).obj V ⟶ gmSm S) x = l.one :=
  (congrArg (fun g ↦ (R.gmEquiv V (R.T.map g x)).1) (gmGraph_one V)).trans
    (congrArg Prod.fst (l.gmEquiv_unit V x))

variable {R} in
/-- The map `𝔾ₘ ⟶ Map(T(-), G)` of a based equivariant map from the points of `𝔾ₘ` to `G`: a
morphism `V ⟶ 𝔾ₘ` goes to the map it induces on points. -/
def gmToSpace {ε : Bool} (l : R.GmLoop ε) {G : EqSpace.{u}} (g : C(R.Gm, G.X))
    (h₁ : g l.one = G.pt) (ha : ∀ z, g (R.actGm () z) = G.act (g z)) :
    (MotSpaceOn.restrictFt S).obj (gmSpace S) ⟶ R.space G where
  app V := Under.homMk
    { app n := ↾fun u ↦ ((R.maps G V.unop).toSSetObjEquiv n).symm (ContinuousMap.const _
        ⟨⟨fun x ↦ g (R.gmPoint u x.2), by fun_prop⟩, fun _ x ↦
          (congrArg g (R.gmPoint_act u x.2)).trans (ha _)⟩)
      naturality _ _ _ := by ext; rfl }
    (by
      ext n a
      apply ((R.maps G V.unop).toSSetObjEquiv _).injective
      ext w x
      exact (congrArg g (gmPoint_one l x.2)).trans h₁)
  naturality V V' f := by
    ext n u
    apply ((R.maps G V'.unop).toSSetObjEquiv _).injective
    ext w x
    exact congrArg g (R.gmPoint_natural f.unop u x.2)

end Realization

/-! ### The spheres -/

namespace EqSpace

variable (c : Bool)

/-- A smash map of representation spheres is compatible with the self-maps of `EqSpace.rep`. -/
lemma rep_act_smash {m n m' n' m'' n'' : ℕ}
    {sm : C(RepSphere m n × RepSphere m' n', RepSphere m'' n'')}
    (h : IsSmash C₂ (RepSphere.pt m n) (RepSphere.pt m' n') (RepSphere.pt m'' n'') sm) (x y) :
    sm ((rep c m n).act x, (rep c m' n').act y) = (rep c m'' n'').act (sm (x, y)) := by
  cases c
  · rfl
  · exact h.map_smul (-1) x y

/-- The self-map of the spheres without sign coordinates is the identity. -/
lemma rep_act_zero (m : ℕ) (x : RepSphere m 0) : (rep c m 0).act x = x := by
  cases c
  · rfl
  · exact RepSphere.smul_eq_self (-1) x

/-- The map from `S^m` to the fixed points of `S^{m+0σ}`. -/
def repFix (m : ℕ) : TopCat.of (RepSphere m 0) ⟶ (rep c m 0).Fix :=
  TopCat.ofHom ⟨fun x ↦ ⟨x, rep_act_zero c m x⟩, continuous_id.subtype_mk _⟩

end EqSpace

namespace PtSSet

/-- The vertex of a point. -/
def singVertex (X : TopCat.{u}) (x₀ x : X) : 𝟙_ PointedSSet.{u} ⟶ sing X x₀ :=
  ofVertex (TopCat.toSSetObj₀Equiv.symm x)

/-- **The simplicial sphere `S^d = (Δ[1]/∂Δ[1])^{∧d}` maps to the singular simplicial set of the
sphere `S^d`**: the simplicial circle by TauCeti's cube map `I ⟶ S¹`, the smash powers by the smash
maps of the spheres, the new coordinate last. -/
def sphereTop : (d : ℕ) → (sphere d ⟶ sing (TopCat.of (RepSphere d 0)) (RepSphere.pt d 0))
  | 0 => singVertex _ _ (RepSphere.southPole 0 0)
  | d + 1 => (β_ circle (sphere d)).hom ≫
      (sphereTop d ⊗ₘ circleTop (X := TopCat.of (RepSphere 1 0)) (circleCube.comp
        ⟨fun t _ ↦ t, by fun_prop⟩) (circleCube_boundary _ ⟨0, Or.inl rfl⟩)
          (circleCube_boundary _ ⟨0, Or.inr rfl⟩)) ≫
        singSmash (X := TopCat.of (RepSphere d 0)) (Y := TopCat.of (RepSphere 1 0))
          (Z := TopCat.of (RepSphere (d + 1) 0)) (RepSphere.smash d 0 1 0)
          (RepSphere.isSmash d 0 1 0).apply_left (RepSphere.isSmash d 0 1 0).apply_right

end PtSSet

namespace Realization

open PtSSet EqSpace

variable {S : Scheme.{0}} {R : Realization S Unit} {ε : Bool} (l : R.GmLoop ε) (c : Bool)

/-- The data of a map from the points of `𝔾ₘ` to the circle `S^σ`: based and equivariant, and the
loop in `𝔾ₘ` goes to TauCeti's cube map `I ⟶ S^σ`. -/
structure GmSphere where
  /-- The map. -/
  g : C(R.Gm, RepSphere 0 1)
  g_one : g l.one = RepSphere.pt 0 1
  g_act (z : R.Gm) : g (R.actGm () z) = (rep c 0 1).act (g z)
  g_loop (t : unitInterval) : g (l.e t) = repCube 1 fun _ ↦ t

variable {l c} (G : GmSphere l c)

variable (R c) in
/-- The unit goes to the constant map at the point of `S⁰` that is not the base point. -/
def unitMap (V : (SmFtSite S)ᵒᵖ) : 𝟙_ PointedSSet.{0} ⟶ (R.space (rep c 0 0)).obj V :=
  singVertex (R.maps (rep c 0 0) V.unop) (R.mapsPt (rep c 0 0) V.unop)
    (R.constMaps (rep c 0 0) V.unop ⟨RepSphere.southPole 0 0, rep_act_zero c 0 _⟩)

/-- The map from the unit is natural in the scheme. -/
lemma unitMap_natural {V V' : (SmFtSite S)ᵒᵖ} (f : V ⟶ V') :
    𝟙 _ ≫ unitMap R c V' = unitMap R c V ≫ (R.space (rep c 0 0)).map f := by
  rw [Category.id_comp]
  refine Eq.trans ?_ (ofVertex_comp _ _).symm
  exact congrArg ofVertex (Equiv.injective (TopCat.toSSetObjEquiv _ _) (by ext; rfl))

variable (R c) in
/-- The smash map `Map(T(-), S^{qσ}) ∧ Map(T(-), S^σ) ⟶ Map(T(-), S^{(q+1)σ})`. -/
def gmSmash (q : ℕ) : R.space (rep c 0 q) ⊗ R.space (rep c 0 1) ⟶ R.space (rep c 0 (q + 1)) :=
  R.spaceSmash (K₁ := rep c 0 q) (K₂ := rep c 0 1) (K₃ := rep c 0 (q + 1))
    (RepSphere.smash 0 q 0 1) (RepSphere.isSmash 0 q 0 1).apply_left
    (RepSphere.isSmash 0 q 0 1).apply_right (rep_act_smash c (RepSphere.isSmash 0 q 0 1))

/-- The map `𝔾ₘ^{∧q} ⟶ Map(T(-), S^{qσ})`. -/
def gmPowMap : (q : ℕ) →
    ((MotSpaceOn.restrictFt S).obj (gmSmashPow S q) ⟶ R.space (rep c 0 q))
  | 0 =>
    { app V := unitMap R c V
      naturality _ _ f := unitMap_natural f }
  | q + 1 => restrictTensor (gmPowMap q) (gmToSpace l (G := rep c 0 1) G.g G.g_one G.g_act)
      (gmSmash R c q)

variable (R c) in
/-- The map from the constant simplicial sphere to the constant maps to `S^d`. -/
def constSphereMap (d : ℕ) : (MotSpaceOn.restrictFt S).obj (MotSpaceOn.const S (sphere d)) ⟶
    R.space (rep c d 0) :=
  R.constToSpace (K := rep c d 0) (sphereTop d ≫ singMap (repFix c d) rfl)

variable (R c) in
/-- The smash map `Map(T(-), S^d) ∧ Map(T(-), S^{qσ}) ⟶ Map(T(-), S^{d+qσ})`. -/
def repSmash (d q : ℕ) : R.space (rep c d 0) ⊗ R.space (rep c 0 q) ⟶ R.space (rep c d q) :=
  R.spaceSmash (K₁ := rep c d 0) (K₂ := rep c 0 q) (K₃ := rep c d q) (sphereSmash d q)
    (isSmash_sphereSmash d q).apply_left (isSmash_sphereSmash d q).apply_right
    (rep_act_smash c (isSmash_sphereSmash d q))

/-- **The map `S^{d+q,q} ⟶ Map(T(-), S^{d+qσ})`** from the motivic sphere to the equivariant maps
to the representation sphere. -/
def sphereMap (d q : ℕ) : motSphereFt S d q ⟶ R.space (rep c d q) :=
  restrictTensor (constSphereMap R c d) (gmPowMap G q) (repSmash R c d q)

end Realization

end AtlasOfSpheres

end
