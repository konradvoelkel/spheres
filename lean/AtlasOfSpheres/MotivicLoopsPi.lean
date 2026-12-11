import AtlasOfSpheres.MotivicSuspension
import AtlasOfSpheres.PointedLoops

/-!
# The homotopy groups of `Ω^{2,1} Z`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For a fibrant pointed space `Z` (`MotSpaceFtOn.IsFibrant`: the underlying presheaf is motivically
fibrant, so the values are Kan complexes), a map of presheaves of groups

`π_{n+1}(Ω^{2,1} Z) ⟶ ker (π_{n+2} Z(𝔾ₘ × -) ⟶ π_{n+2} Z)`

(`MotSpaceFtOn.loopsP1PiMap`), the second half of the suspension map of the stable homotopy
sheaves; the first half is `π_{n+1}` of `R E ⟶ Ω^{2,1} R E'` (`MotivicSuspension.lean`).

* `MotSpaceFtOn.piGrp Z n`: the presheaf `V ↦ π_{n+1}(Z(V))`, and `MotSpaceFtOn.piGrpMap` for a
  map of fibrant pointed spaces.
* `MotSpaceFtOn.loopsPiMap W n : π_{n+1}(Map_*(S¹, W)) ⟶ π_{n+2}(W)`: objectwise
  `PtSSet.loopPi` (`PointedPaths.lean`: the inverse of the connecting isomorphism of the path
  fibration), natural in the scheme.
* `MotSpaceFtOn.gmFiberPiMap Z m`: `π_{m+1}` of the homotopy fibre of `Z(𝔾ₘ × -) ⟶ Z` maps into
  the kernel of `π_{m+1} Z(𝔾ₘ × V) ⟶ π_{m+1} Z(V)` (`gmLoops`), because the composite to
  `Map_*(∂Δ[1], Z(V))` factors through the based paths, which have trivial homotopy groups.

All three are isomorphisms (instances of `IsIso`). For the first, `Map_*(S¹, K)` is the fibre of
the path fibration (`PointedLoops.lean`). For the second
(`MotSpaceFtOn.gmFiberPiMap_app_bijective`), the homotopy fibre `F(V)` is the base change of the
path fibration of `Z(V)` along `Z(𝔾ₘ × V) ⟶ Z(V) ≅ Map_*(∂Δ[1], Z(V))`
(`MotSpaceFtOn.isPullback_gmHomotopyFiber_app`), the based paths have trivial homotopy groups,
and the restriction has the section that the projection `𝔾ₘ × V ⟶ V` gives; the long exact
sequences of the two fibrations then give that a class dying under the restriction comes from
`F(V)` and that `π_{m+1}(F(V)) ⟶ π_{m+1}(Z(𝔾ₘ × V))` is injective
(`KanAux.exists_π_map_eq_of_isPullback`, `KanAux.π_map_injective_of_isPullback`,
`KanFibration.lean`).
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti
open SSet.KanComplex

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-- Two sections compose to a section. -/
lemma comp_comp_eq_id_of_sections {C : Type*} [Category C] {A B D : C} (e : D ⟶ A) (s : A ⟶ B)
    (r : B ⟶ A) (t : A ⟶ D) (hsr : s ≫ r = 𝟙 A) (het : e ≫ t = 𝟙 D) :
    (e ≫ s) ≫ (r ≫ t) = 𝟙 D := by
  rw [Category.assoc, reassoc_of% hsr, het]

namespace MotSpaceFtOn
open SPsh PtSSet

/-- A pointed space is fibrant when its underlying presheaf is motivically fibrant. -/
class IsFibrant (Z : MotSpaceFtOn S) : Prop where
  out : IsMotivicFibrant ((forget S).obj Z)

instance (Z : MotSpaceFtOn S) [Z.IsFibrant] (V : (SmFtSite S)ᵒᵖ) :
    SSet.KanComplex (((forget S).obj Z).obj V) :=
  (IsFibrant.out (Z := Z)).kanComplex V.unop

instance (Z : MotSpaceFtOn S) [Z.IsFibrant] (V : (SmFtSite S)ᵒᵖ) :
    SSet.KanComplex (Z.obj V).right :=
  (IsFibrant.out (Z := Z)).kanComplex V.unop

instance (X : MotSpaceFtOn S) : X.fibrantReplacement.IsFibrant :=
  ⟨isMotivicFibrant_fibrantReplacement X⟩

instance (Z : MotSpaceFtOn S) [Z.IsFibrant] : (gmHomotopyFiber Z).IsFibrant :=
  ⟨isMotivicFibrant_gmHomotopyFiber Z IsFibrant.out⟩

instance (K : PointedSSet.{u}) (Z : MotSpaceFtOn S) [Z.IsFibrant] :
    ((mapsFrom K).obj Z).IsFibrant :=
  ⟨isMotivicFibrant_mapsFrom K Z IsFibrant.out⟩

instance (Z : MotSpaceFtOn S) [Z.IsFibrant] : ((gmShift S).obj Z).IsFibrant :=
  ⟨IsMotivicFibrant.gmShift IsFibrant.out⟩

instance (Z : MotSpaceFtOn S) [Z.IsFibrant] : ((loops S).obj Z).IsFibrant :=
  inferInstanceAs ((mapsFrom PtSSet.circle).obj Z).IsFibrant

instance (Z : MotSpaceFtOn S) [Z.IsFibrant] : (loopsP1 Z).IsFibrant :=
  inferInstanceAs ((loops S).obj (gmHomotopyFiber Z)).IsFibrant

/-- The presheaf of groups `V ↦ π_{n+1}(Z(V))` of a fibrant pointed space. -/
def piGrp (Z : MotSpaceFtOn S) [Z.IsFibrant] (n : ℕ) : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u} :=
  SPsh.piGrp ((forget S).obj Z) Z.basePoint n

/-- The map of the homotopy groups of a map of fibrant pointed spaces. -/
def piGrpMap {Z W : MotSpaceFtOn S} [Z.IsFibrant] [W.IsFibrant] (φ : Z ⟶ W) (n : ℕ) :
    piGrp Z n ⟶ piGrp W n where
  app V := GrpCat.ofHom (π.mapHom (φ.app V).right (PointedSSet.app_point (φ.app V) _))
  naturality V V' g := by
    ext a
    exact KanAux.π_map_map_eq _ _ _ _ (congrArg (fun m ↦ m.right) (φ.naturality g)) _ _ _ _ a

/-- `π_{n+1}(Map_*(S¹, W(V))) ⟶ π_{n+2}(W(V))`, natural in `V`. -/
def loopsPiMap (W : MotSpaceFtOn S) [W.IsFibrant] (n : ℕ) :
    piGrp ((loops S).obj W) n ⟶ piGrp W (n + 1) where
  app V := GrpCat.ofHom (loopPi (W.obj V) circleQuotient boundaryIntervalι_circleQuotient n)
  naturality V V' g := by
    ext a
    exact loopPi_natural (W.map g) circleQuotient boundaryIntervalι_circleQuotient n a

/-- The first projection of the homotopy fibre: the path. -/
def gmHomotopyFiberPath (Z : MotSpaceFtOn S) :
    gmHomotopyFiber Z ⟶ (mapsFrom interval).obj Z :=
  pullback.fst _ _

lemma gmHomotopyFiber_condition (Z : MotSpaceFtOn S) (V : (SmFtSite S)ᵒᵖ) :
    (((gmHomotopyFiberπ Z).app V).right ≫ (Z.map ((SmFtSite.gmUnit S).app V.unop).op).right) ≫
        (toEnds.app (Z.obj V)).right =
      ((gmHomotopyFiberPath Z).app V).right ≫ (pathMap (Z.obj V)).right :=
  ((Category.assoc _ _ _).trans (congrArg (fun t ↦ (t.app V).right)
    (pullback.condition (f := (mapsFromPre boundaryIntervalι).app Z)
      (g := gmRestrict Z ≫ toMapsFromBoundary Z)))).symm

/-- A class of the homotopy fibre of `Z(𝔾ₘ × -) ⟶ Z` restricts to the trivial class of `Z`. -/
lemma map_gmUnit_map_gmHomotopyFiberπ (Z : MotSpaceFtOn S) [Z.IsFibrant] (m : ℕ)
    (V : (SmFtSite S)ᵒᵖ)
    (a : π (m + 1) ((gmHomotopyFiber Z).obj V).right (((gmHomotopyFiber Z).obj V).point _)) :
    π.map (Z.map ((SmFtSite.gmUnit S).app V.unop).op).right
        (PointedSSet.app_point (Z.map ((SmFtSite.gmUnit S).app V.unop).op) _)
        (π.map ((gmHomotopyFiberπ Z).app V).right
          (PointedSSet.app_point ((gmHomotopyFiberπ Z).app V) _) a) = 1 := by
  have h0 := π.map_map ((gmHomotopyFiberπ Z).app V).right
    (PointedSSet.app_point ((gmHomotopyFiberπ Z).app V) _)
    (Z.map ((SmFtSite.gmUnit S).app V.unop).op).right
    (PointedSSet.app_point (Z.map ((SmFtSite.gmUnit S).app V.unop).op) _) a
  have h1 := (congrArg (π.map (toEnds.app (Z.obj V)).right
      (PointedSSet.app_point (toEnds.app (Z.obj V)) _)) h0).trans
    ((KanAux.π_map_map_eq _ _ ((gmHomotopyFiberPath Z).app V).right
      (pathMap (Z.obj V)).right (gmHomotopyFiber_condition Z V) _ _
      (PointedSSet.app_point ((gmHomotopyFiberPath Z).app V) _)
      (pathMap_app_point (Z.obj V)) a).trans
      ((congrArg (π.map (pathMap (Z.obj V)).right (pathMap_app_point (Z.obj V)))
        (Subsingleton.elim _ 1)).trans (π.map_one _ _)))
  exact (KanAux.π_map_retract (toEnds.app (Z.obj V)).right (evZeroAt (Z.obj V)).right
    (congrArg (fun t ↦ (t.app (Z.obj V)).right) toEnds_evZero)
    (PointedSSet.app_point (toEnds.app (Z.obj V)) _)
    (PointedSSet.app_point (evZeroAt (Z.obj V)) _) _).symm.trans
    ((congrArg (π.map (evZeroAt (Z.obj V)).right
      (PointedSSet.app_point (evZeroAt (Z.obj V)) _)) h1).trans (π.map_one _ _))

/-- `π_{m+1}` of the homotopy fibre of `Z(𝔾ₘ × -) ⟶ Z` maps to the `𝔾ₘ`-loops of `π_{m+1}(Z)`,
the kernel of the restriction along the unit section. -/
def gmFiberPiMap (Z : MotSpaceFtOn S) [Z.IsFibrant] (m : ℕ) :
    piGrp (gmHomotopyFiber Z) m ⟶ gmLoops (piGrp Z m) where
  app V := GrpCat.ofHom
    ((π.mapHom ((gmHomotopyFiberπ Z).app V).right
      (PointedSSet.app_point ((gmHomotopyFiberπ Z).app V) _)).codRestrict _
      fun a ↦ MonoidHom.mem_ker.2 (map_gmUnit_map_gmHomotopyFiberπ Z m V a))
  naturality V V' g := by
    ext a
    exact Subtype.ext (KanAux.π_map_map_eq _ _ _ _
      (congrArg (fun t ↦ t.right) ((gmHomotopyFiberπ Z).naturality g)) _ _ _ _ a)

/-- `π_{n+1}(Ω^{2,1} Z) ⟶ ker (π_{n+2} Z(𝔾ₘ × -) ⟶ π_{n+2} Z)`, natural in the scheme. -/
def loopsP1PiMap (Z : MotSpaceFtOn S) [Z.IsFibrant] (n : ℕ) :
    piGrp (loopsP1 Z) n ⟶ gmLoops (piGrp Z (n + 1)) :=
  loopsPiMap (gmHomotopyFiber Z) n ≫ gmFiberPiMap Z (n + 1)

section FiberIso

open KanAux HomotopicalAlgebra SSet.modelCategoryQuillen

variable (Z : MotSpaceFtOn S) (V : (SmFtSite S)ᵒᵖ)

/-- The values of the homotopy fibre of `Z(𝔾ₘ × -) ⟶ Z`: the pullback of the path fibration of
`Z(V)` along `Z(𝔾ₘ × V) ⟶ Z(V) ⟶ Map_*(∂Δ[1], Z(V))`. -/
lemma isPullback_gmHomotopyFiber_app :
    IsPullback ((gmHomotopyFiberPath Z).app V).right ((gmHomotopyFiberπ Z).app V).right
      (pathMap (Z.obj V)).right
      ((Z.map ((SmFtSite.gmUnit S).app V.unop).op).right ≫ (toEnds.app (Z.obj V)).right) :=
  (IsPullback.of_hasPullback ((mapsFromPre boundaryIntervalι).app Z)
    (gmRestrict Z ≫ toMapsFromBoundary Z)).map ((evaluation _ _).obj V ⋙ Under.forget _)

/-- The projection `𝔾ₘ × V ⟶ V` gives a section of the restriction `Z(𝔾ₘ × V) ⟶ Z(V)`. -/
lemma map_gmProj_map_gmUnit :
    Z.map ((SmFtSite.gmProj S).app V.unop).op ≫ Z.map ((SmFtSite.gmUnit S).app V.unop).op =
      𝟙 _ :=
  (Z.map_comp _ _).symm.trans ((congrArg (fun f ↦ Z.map f)
    (congrArg Quiver.Hom.op (SmFtSite.gmUnit_gmProj V.unop))).trans (Z.map_id _))

variable [Z.IsFibrant]

/-- **The homotopy groups of the homotopy fibre of `Z(𝔾ₘ × V) ⟶ Z(V)` are the kernel of the
restriction**: the restriction has a section, so its long exact sequence splits. -/
theorem gmFiberPiMap_app_bijective (m : ℕ) :
    Function.Bijective ((gmFiberPiMap Z m).app V).hom := by
  let t : ((gmHomotopyFiber Z).obj V).right ⟶ (paths (Z.obj V)).right :=
    ((gmHomotopyFiberPath Z).app V).right
  let q : ((gmHomotopyFiber Z).obj V).right ⟶ (((gmShift S).obj Z).obj V).right :=
    ((gmHomotopyFiberπ Z).app V).right
  let r : (((gmShift S).obj Z).obj V).right ⟶ (Z.obj V).right :=
    (Z.map ((SmFtSite.gmUnit S).app V.unop).op).right
  let s : (Z.obj V).right ⟶ (((gmShift S).obj Z).obj V).right :=
    (Z.map ((SmFtSite.gmProj S).app V.unop).op).right
  let E : (Z.obj V).right ⟶ (ends (Z.obj V)).right := (toEnds.app (Z.obj V)).right
  let ev : (ends (Z.obj V)).right ⟶ (Z.obj V).right := (evZeroAt (Z.obj V)).right
  have sq : IsPullback t q (pathMap (Z.obj V)).right (r ≫ E) :=
    isPullback_gmHomotopyFiber_app Z V
  have : Fibration q := by
    rw [fibration_iff]
    exact MorphismProperty.of_isPullback sq ((fibration_iff _).1 inferInstance)
  have ht : t.app _ (((gmHomotopyFiber Z).obj V).point (op ⦋0⦌)) =
      (paths (Z.obj V)).point (op ⦋0⦌) :=
    PointedSSet.app_point ((gmHomotopyFiberPath Z).app V) (op ⦋0⦌)
  have hq : q.app _ (((gmHomotopyFiber Z).obj V).point (op ⦋0⦌)) =
      (((gmShift S).obj Z).obj V).point (op ⦋0⦌) :=
    PointedSSet.app_point ((gmHomotopyFiberπ Z).app V) (op ⦋0⦌)
  have hp := pathMap_app_point (Z.obj V)
  have hr : r.app _ ((((gmShift S).obj Z).obj V).point (op ⦋0⦌)) = (Z.obj V).point (op ⦋0⦌) :=
    PointedSSet.app_point (Z.map ((SmFtSite.gmUnit S).app V.unop).op) (op ⦋0⦌)
  have hs : s.app _ ((Z.obj V).point (op ⦋0⦌)) = (((gmShift S).obj Z).obj V).point (op ⦋0⦌) :=
    PointedSSet.app_point (Z.map ((SmFtSite.gmProj S).app V.unop).op) (op ⦋0⦌)
  have hE : E.app _ ((Z.obj V).point (op ⦋0⦌)) = (ends (Z.obj V)).point (op ⦋0⦌) :=
    PointedSSet.app_point (toEnds.app (Z.obj V)) (op ⦋0⦌)
  have hev : ev.app _ ((ends (Z.obj V)).point (op ⦋0⦌)) = (Z.obj V).point (op ⦋0⦌) :=
    PointedSSet.app_point (evZeroAt (Z.obj V)) (op ⦋0⦌)
  have hρ : (r ≫ E).app _ ((((gmShift S).obj Z).obj V).point (op ⦋0⦌)) =
      (ends (Z.obj V)).point (op ⦋0⦌) := (congrArg (E.app _) hr).trans hE
  have hσ : (ev ≫ s).app _ ((ends (Z.obj V)).point (op ⦋0⦌)) =
      (((gmShift S).obj Z).obj V).point (op ⦋0⦌) := (congrArg (s.app _) hev).trans hs
  have hsec : (ev ≫ s) ≫ (r ≫ E) = 𝟙 _ := comp_comp_eq_id_of_sections ev s r E
    (congrArg (fun f ↦ f.right) (map_gmProj_map_gmUnit Z V))
    (congrArg (fun f ↦ (f.app (Z.obj V)).right) evZero_toEnds)
  constructor
  · intro a a' h
    exact π_map_injective_of_isPullback sq ht hq hp hρ m
      (fun b ↦ ⟨π.map _ hσ b, π_map_retract _ _ hsec hσ hρ b⟩) (congrArg Subtype.val h)
  · rintro ⟨x, hx⟩
    have hx' : π.map r hr x = 1 := MonoidHom.mem_ker.1 hx
    obtain ⟨a, ha⟩ := exists_π_map_eq_of_isPullback sq ht hq hp hρ m x
      ((π.map_map r hr E hE x).symm.trans ((congrArg (π.map E hE) hx').trans (π.map_one E hE)))
    exact ⟨a, Subtype.ext ha⟩

/-- `π_{m+1}` of the homotopy fibre of `Z(𝔾ₘ × -) ⟶ Z` is the `𝔾ₘ`-loops of `π_{m+1}(Z)`. -/
instance (m : ℕ) : IsIso (gmFiberPiMap Z m) := by
  have (V : (SmFtSite S)ᵒᵖ) : IsIso ((gmFiberPiMap Z m).app V) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (gmFiberPiMap_app_bijective Z V m)
  exact NatIso.isIso_of_isIso_app _

/-! ### The loops compute the next homotopy group -/

/-- `π_{n+1}(Map_*(S¹, W)) ≅ π_{n+2}(W)` for a fibrant pointed space `W`. -/
instance (W : MotSpaceFtOn S) [W.IsFibrant] (n : ℕ) : IsIso (loopsPiMap W n) := by
  have (V : (SmFtSite S)ᵒᵖ) : IsIso ((loopsPiMap W n).app V) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (loopPi_circle_bijective (W.obj V) n)
  exact NatIso.isIso_of_isIso_app _

/-- **`π_{n+1}(Ω^{2,1} Z) ≅ ker (π_{n+2} Z(𝔾ₘ × -) ⟶ π_{n+2} Z)`** for a fibrant pointed space
`Z`. -/
instance (n : ℕ) : IsIso (loopsP1PiMap Z n) := by
  have h₁ : IsIso (loopsPiMap (gmHomotopyFiber Z) n) := inferInstance
  have h₂ : IsIso (gmFiberPiMap Z (n + 1)) := inferInstance
  exact IsIso.comp_isIso' h₁ h₂

end FiberIso

end MotSpaceFtOn
end AtlasOfSpheres
