import AtlasOfSpheres.Theory.Simplicial.PointedPaths
import AtlasOfSpheres.ForTauCeti.AlgebraicTopology.KanComplex.PathHomotopy

/-!
# Based maps from the circle are the loops: `π_{n+1}(Map_*(S¹, K)) ≃ π_{n+2}(K)`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For the circle `S¹ = Δ[1]/∂Δ[1]` (`PtSSet.circle`, `PointedCircle.lean`) and a pointed simplicial
set `K`, restriction along the quotient map `Δ[1] ⟶ S¹` is an isomorphism from `Map_*(S¹, K)` to
the fibre of the path fibration `Map_*(Δ[1], K) ⟶ Map_*(∂Δ[1], K)` over the base point
(`PtSSet.loopToFiber_fiberToLoop`, `PtSSet.fiberToLoop_loopToFiber`). With the connecting
isomorphism of the path fibration and the evaluation at the vertex `0` (`PointedPaths.lean`), the
map `PtSSet.loopPi : π_{n+1}(Map_*(S¹, K)) →* π_{n+2}(K)` is bijective for a Kan complex `K`
(`PtSSet.loopPi_circle_bijective`).

The proof stays in simplicial sets: the circle is a pushout of `Δ[1]` along `∂Δ[1] ⟶ Δ[0]`,
the product with a simplicial set `T` preserves it (`CircleAux.isPushout_circle_whiskerRight`), so a
family `T ⟶ Fun(Δ[1], X)` of paths whose ends are one family of points is a family of maps from
the circle (`CircleAux.circleDesc`), and such a family is determined by its restrictions
(`CircleAux.circle_hom_ext`). A family of based paths in the fibre has both ends at the base point
(`PtSSet.loopFiberι_pre`).
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Simplicial TauCeti
open SSet.KanComplex HomotopicalAlgebra

noncomputable section

namespace AtlasOfSpheres
namespace CircleAux

/-! ### Families of maps from the circle `Δ[1]/∂Δ[1]` -/

/-- The map `∂Δ[1] ⟶ Δ[0]`. -/
abbrev boundaryOneToPt : (∂Δ[1] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _

/-- The simplicial circle `Δ[1]/∂Δ[1]`. -/
abbrev circleSSet : SSet.{u} := pushout (SSet.boundary.{u} 1).ι boundaryOneToPt

/-- The quotient map `Δ[1] ⟶ Δ[1]/∂Δ[1]`. -/
abbrev circleMap : (Δ[1] : SSet.{u}) ⟶ circleSSet := pushout.inl _ _

/-- The vertex of the circle. -/
abbrev circlePt : (Δ[0] : SSet.{u}) ⟶ circleSSet := pushout.inr _ _

variable {X T : SSet.{u}}

/-- The square that defines the circle, times `T`. -/
lemma isPushout_circle_whiskerRight (T : SSet.{u}) :
    IsPushout ((SSet.boundary.{u} 1).ι ▷ T) (boundaryOneToPt ▷ T) (circleMap ▷ T)
      (circlePt ▷ T) :=
  (IsPushout.of_hasPushout (SSet.boundary.{u} 1).ι boundaryOneToPt).map (tensorRight T)

/-- A family of maps from the circle is determined by its restriction to the interval and to the
vertex. -/
lemma circle_hom_ext {b b' : T ⟶ (ihom circleSSet).obj X}
    (h : b ≫ (pre circleMap).app X = b' ≫ (pre circleMap).app X)
    (h' : b ≫ (pre circlePt).app X = b' ≫ (pre circlePt).app X) : b = b' := by
  apply uncurry_injective
  apply (isPushout_circle_whiskerRight T).hom_ext
  · rw [← uncurry_comp_pre_app, ← uncurry_comp_pre_app, h]
  · rw [← uncurry_comp_pre_app, ← uncurry_comp_pre_app, h']

variable (a : T ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (c : T ⟶ (ihom (Δ[0] : SSet.{u})).obj X)
  (h : a ≫ (pre (SSet.boundary.{u} 1).ι).app X = c ≫ (pre boundaryOneToPt).app X)

/-- A family of paths whose two ends are the same family of points is a family of maps from the
circle. -/
def circleDesc : T ⟶ (ihom circleSSet).obj X :=
  curry ((isPushout_circle_whiskerRight T).desc (uncurry a) (uncurry c) (by
    rw [← uncurry_comp_pre_app, ← uncurry_comp_pre_app, h]))

lemma circleDesc_pre_circleMap : circleDesc a c h ≫ (pre circleMap).app X = a := by
  apply uncurry_injective
  rw [uncurry_comp_pre_app, circleDesc, uncurry_curry, IsPushout.inl_desc]

lemma circleDesc_pre_circlePt : circleDesc a c h ≫ (pre circlePt).app X = c := by
  apply uncurry_injective
  rw [uncurry_comp_pre_app, circleDesc, uncurry_curry, IsPushout.inr_desc]

lemma pre_boundaryOneToPt_pre (j : Fin 2) :
    (pre boundaryOneToPt).app X ≫ (pre (SSet.boundary.ι j)).app X = 𝟙 _ := by
  rw [← NatTrans.comp_app, ← pre_map,
    SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.boundary.ι j ≫ boundaryOneToPt) (𝟙 _), pre_id]
  rfl

/-- A map with a two-sided inverse is bijective on homotopy groups. -/
lemma π_map_bijective_of_inverse {X Y : SSet.{u}} {n : ℕ} {x : X _⦋0⦌} {y : Y _⦋0⦌} (s : X ⟶ Y)
    (r : Y ⟶ X) (e : s ≫ r = 𝟙 X) (e' : r ≫ s = 𝟙 Y) (hs : s.app _ x = y) :
    Function.Bijective (π.map s hs : π n X x → π n Y y) := by
  have hr : r.app _ y = x := by
    rw [← hs]
    exact congrFun (congrArg (fun f ↦ (f.app (op ⦋0⦌) : _ → _)) e) x
  exact ⟨π_map_injective_of_retract s r e hs, fun b ↦ ⟨π.map r hr b, π_map_retract r s e' hr hs b⟩⟩

end CircleAux

namespace PtSSet
open CircleAux

/-- The base point of `Map_*(X, E)` restricts to the base point of `E` at every vertex of `X`. -/
lemma ihom_hom_ι_pre (X E : PointedSSet.{u}) (f : (Δ[0] : SSet.{u}) ⟶ X.right) :
    ((PointedSSet.ihom X).obj E).hom ≫ (PointedSSet.basedMaps X E).ι ≫ (pre f).app E.right =
      PointedSSet.pointRestriction E Δ[0] := by
  ext n : 1
  apply ConcreteCategory.hom_ext
  intro x
  apply Functor.functorHom_ext fun m g ↦ ?_
  ext z
  exact (PointedSSet.pre_point_app (Under.mk f) E _ g z).trans
    ((PointedSSet.ihom_obj_point_coe_app_apply (X := X) (Y := E) g _).trans
      (PointedSSet.pointRestriction_app_app E Δ[0] x g z).symm)

variable (K : PointedSSet.{u})

/-- Based maps from the circle, as maps. -/
def circleι : ((PointedSSet.ihom circle).obj K).right ⟶ (ihom circleSSet).obj K.right :=
  (PointedSSet.basedMaps circle K).ι

/-- Based paths, as paths. -/
def pathsι : (paths K).right ⟶ (ihom (Δ[1] : SSet.{u})).obj K.right :=
  (PointedSSet.basedMaps interval K).ι

/-- Based maps from `∂Δ[1]`, as maps. -/
def endsι : (ends K).right ⟶ (ihom (∂Δ[1] : SSet.{u})).obj K.right :=
  (PointedSSet.basedMaps boundaryInterval K).ι

instance : Mono (circleι K) := inferInstanceAs (Mono (PointedSSet.basedMaps circle K).ι)
instance : Mono (pathsι K) := inferInstanceAs (Mono (PointedSSet.basedMaps interval K).ι)

lemma pathMap_endsι :
    (pathMap K).right ≫ endsι K = pathsι K ≫ (pre (SSet.boundary.{u} 1).ι).app K.right :=
  PointedSSet.pre_right_comp_ι boundaryIntervalι K

lemma pre_circleQuotient_pathsι :
    ((pre circleQuotient).app K).right ≫ pathsι K = circleι K ≫ (pre circleMap).app K.right :=
  PointedSSet.pre_right_comp_ι circleQuotient K

lemma circleι_pre_circlePt :
    circleι K ≫ (pre circlePt).app K.right = PointedSSet.pointRestriction K _ :=
  PointedSSet.basedMaps_ι_comp_pre circle K

lemma ends_hom_endsι_pre (j : Fin 2) :
    (ends K).hom ≫ endsι K ≫ (pre (SSet.boundary.ι j)).app K.right =
      PointedSSet.pointRestriction K Δ[0] :=
  ihom_hom_ι_pre boundaryInterval K (SSet.boundary.ι j)

/-- The inclusion of the loops of `K` into the paths. -/
def loopFiberι : loopFiber K ⟶ (ihom (Δ[1] : SSet.{u})).obj K.right :=
  (SSet.fiber (pathMap K).right ((ends K).point (op ⦋0⦌))).ι ≫ pathsι K

instance : Mono (loopFiberι K) := by unfold loopFiberι; infer_instance

/-- The loops of `K`, as families of paths: both ends are the base point. -/
lemma loopFiberι_pre :
    loopFiberι K ≫ (pre (SSet.boundary.{u} 1).ι).app K.right =
      PointedSSet.pointRestriction K (loopFiber K) ≫ (pre boundaryOneToPt).app K.right := by
  have h₁ : loopFiberι K ≫ (pre (SSet.boundary.{u} 1).ι).app K.right =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ (ends K).hom ≫ endsι K := by
    rw [loopFiberι, Category.assoc, ← pathMap_endsι, SSet.fiber.ι_comp_assoc,
      PointedSSet.hom_eq_const (ends K)]
    rfl
  rw [h₁]
  apply boundaryOne_hom_ext
  intro j
  rw [Category.assoc, Category.assoc, ends_hom_endsι_pre, Category.assoc,
    pre_boundaryOneToPt_pre, Category.comp_id]
  rfl

/-- The inverse of `loopToFiber` for the circle. -/
def fiberToLoop : loopFiber K ⟶ ((PointedSSet.ihom circle).obj K).right :=
  SSet.Subcomplex.lift (circleDesc _ _ (loopFiberι_pre K))
    ((PointedSSet.range_le_basedMaps_iff circle K _).2 (circleDesc_pre_circlePt _ _ _))

lemma fiberToLoop_circleι :
    fiberToLoop K ≫ circleι K = circleDesc _ _ (loopFiberι_pre K) :=
  SSet.Subcomplex.lift_ι _ _

lemma loopToFiber_loopFiberι :
    loopToFiber K circleQuotient boundaryIntervalι_circleQuotient ≫ loopFiberι K =
      circleι K ≫ (pre circleMap).app K.right := by
  rw [← pre_circleQuotient_pathsι]
  exact SSet.fiber.lift_ι_assoc _ _ _ _ _

/-- **Based maps from the circle `Δ[1]/∂Δ[1]` are the fibre of the path fibration.** -/
lemma loopToFiber_fiberToLoop :
    loopToFiber K circleQuotient boundaryIntervalι_circleQuotient ≫ fiberToLoop K = 𝟙 _ := by
  rw [← cancel_mono (circleι K), Category.assoc, fiberToLoop_circleι, Category.id_comp]
  apply circle_hom_ext
  · rw [Category.assoc, circleDesc_pre_circleMap, loopToFiber_loopFiberι]
  · rw [Category.assoc, circleDesc_pre_circlePt, circleι_pre_circlePt]
    rfl

lemma fiberToLoop_loopToFiber :
    fiberToLoop K ≫ loopToFiber K circleQuotient boundaryIntervalι_circleQuotient = 𝟙 _ := by
  rw [← cancel_mono (loopFiberι K), Category.assoc, loopToFiber_loopFiberι,
    reassoc_of% (fiberToLoop_circleι K), circleDesc_pre_circleMap, Category.id_comp]

variable [SSet.KanComplex K.right]

/-- **`π_{n+1}(Map_*(S¹, K)) ≃ π_{n+2}(K)`** for the circle `S¹ = Δ[1]/∂Δ[1]` and a Kan complex
`K`: the map `loopPi` is bijective. -/
theorem loopPi_circle_bijective (n : ℕ) :
    Function.Bijective (loopPi K circleQuotient boundaryIntervalι_circleQuotient n) :=
  (π_map_bijective_of_inverse (evZeroAt K).right (toEnds.app K).right
      (congrArg (fun f ↦ (f.app K).right) evZero_toEnds)
      (congrArg (fun f ↦ (f.app K).right) toEnds_evZero)
      (PointedSSet.app_point (evZeroAt K) _)).comp
    ((δIso K n).symm.bijective.comp
      (π_map_bijective_of_inverse _ (fiberToLoop K) (loopToFiber_fiberToLoop K)
        (fiberToLoop_loopToFiber K) (loopToFiber_app_point K _ _)))

end PtSSet
end AtlasOfSpheres
