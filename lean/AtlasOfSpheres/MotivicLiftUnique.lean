import AtlasOfSpheres.MotivicSuspensionMap
import AtlasOfSpheres.PathHomotopy

/-!
# The suspension map does not depend on the chosen extension

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The suspension map `π_{a,b}(E) ⟶ π_{a+2,b+1}(E')` of `MotivicSuspensionMap.lean` uses an
extension `R E ⟶ Ω^{2,1} R E'` of a map `E ⟶ Ω^{2,1} R E'` to the fibrant replacement
(`MotSpaceFtOn.suspensionLift`, a choice). Here: any two extensions give the same map on the
presheaves of homotopy groups.

* `SPsh.exists_path_of_comp_eq`: two maps `g, g' : B ⟶ Y` to a motivically fibrant presheaf that
  agree along a map `i : A ⟶ B` with the left lifting property against the `J`-fibrations are the
  ends of a map `B ⟶ Y ^ Δ[1]` that is the constant path on `A`. It is a lift of `i` against the
  path object `Y ^ Δ[1] ⟶ Y ^ ∂Δ[1]`, which has the right lifting property against `J` by the
  cotensor theorem (`MotivicCotensor.lean`).
* `MotSpaceFtOn.piGrpMap_eq_of_toFibrantReplacement_comp_eq`: two maps `R X ⟶ W` to a fibrant
  pointed space that agree on `X` induce the same map `π_{n+1}(R X) ⟶ π_{n+1}(W)` of presheaves of
  groups: the base point of `R X` comes from `X`, so the path is constant there, and homotopic
  maps of Kan complexes agree on homotopy groups (`KanAux.π_map_eq_of_path`, `PathHomotopy.lean`).
* `MotSpaceFtOn.suspensionPiMap_eq_of_lift`, `MotSpaceFtOn.motivicSuspension_eq_of_lift`: the
  suspension map is computed by any extension.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed AlgebraicGeometry Opposite Simplicial
  TauCeti
open SSet.KanComplex

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

namespace SPsh

open KanAux

/-- Two maps to a motivically fibrant presheaf that agree along a map with the left lifting
property against the `J`-fibrations are joined by a path, constant along that map: a map to the
path object `Y ^ Δ[1]` with the two maps as its ends. -/
theorem exists_path_of_comp_eq {A B Y : SPsh S} (hY : IsMotivicFibrant Y) (i : A ⟶ B)
    (hi : (motivicJ S).rlp.llp i) (g g' : B ⟶ Y) (h : i ≫ g = i ≫ g') :
    ∃ H : B ⟶ ((cotensor S).obj (op (Δ[1] : SSet.{u}))).obj Y,
      (∀ V, H.app V ≫ (pre (SSet.stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (Y.obj V) =
        g.app V ≫ toPoints (Y.obj V)) ∧
      (∀ V, H.app V ≫ (pre (SSet.stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (Y.obj V) =
        g'.app V ≫ toPoints (Y.obj V)) ∧
      ∀ V, i.app V ≫ H.app V = i.app V ≫ g.app V ≫ toPoints (Y.obj V) ≫ constPath (Y.obj V) := by
  let ends : B ⟶ ((cotensor S).obj (op (∂Δ[1] : SSet.{u}))).obj Y :=
    { app V := boundaryOnePair (g.app V ≫ toPoints (Y.obj V)) (g'.app V ≫ toPoints (Y.obj V))
      naturality V W f := boundaryOnePair_natural (B.map f) (Y.map f) _ _ _ _
        (comp_toPoints_natural _ _ _ _ (g.naturality f))
        (comp_toPoints_natural _ _ _ _ (g'.naturality f)) }
  let top : A ⟶ ((cotensor S).obj (op (Δ[1] : SSet.{u}))).obj Y :=
    { app V := (i ≫ g).app V ≫ toPoints (Y.obj V) ≫ constPath (Y.obj V)
      naturality V W f := comp_toPoints_constPath_natural (A.map f) (Y.map f) _ _
        ((i ≫ g).naturality f) }
  have hres := hY.rlp_cotensor_map (SSet.boundary.{u} 1).ι
  have := hi _ hres
  have sq : CommSq top i (((cotensor S).map (SSet.boundary.{u} 1).ι.op).app Y) ends := ⟨by
    ext V : 2
    exact ((congrArg (· ≫ (pre (SSet.boundary.{u} 1).ι).app (Y.obj V))
      (Category.assoc _ _ _).symm).trans
      (comp_constPath_pre_boundary (i.app V) (g.app V ≫ toPoints (Y.obj V))
        (g'.app V ≫ toPoints (Y.obj V)) ((i ≫ g).app V ≫ toPoints (Y.obj V))
        (Category.assoc _ _ _).symm
        ((Category.assoc _ _ _).symm.trans
          (congrArg (fun t ↦ t.app V ≫ toPoints (Y.obj V)) h.symm))))⟩
  have hl (j : Fin 2) (V : (SmFtSite S)ᵒᵖ) :
      sq.lift.app V ≫ (pre (SSet.stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (Y.obj V) =
        ![g.app V ≫ toPoints (Y.obj V), g'.app V ≫ toPoints (Y.obj V)] j :=
    comp_pre_δ_of_comp_pre_boundary _ _ _ (congrArg (fun t ↦ t.app V) sq.fac_right) j
  exact ⟨sq.lift, hl 0, hl 1, fun V ↦
    (congrArg (fun t ↦ t.app V) sq.fac_left).trans (Category.assoc _ _ _)⟩

end SPsh
namespace MotSpaceFtOn

open SPsh PtSSet KanAux

/-- **Extensions to the fibrant replacement agree on homotopy groups**: two maps from the fibrant
replacement of `X` to a fibrant pointed space that agree on `X` induce the same map of the
presheaves of homotopy groups. They are joined by a path that is constant on `X`, so at the base
point. -/
theorem piGrpMap_eq_of_toFibrantReplacement_comp_eq {X W : MotSpaceFtOn S} [W.IsFibrant]
    (l l' : X.fibrantReplacement ⟶ W)
    (h : X.toFibrantReplacement ≫ l = X.toFibrantReplacement ≫ l') (n : ℕ) :
    piGrpMap l n = piGrpMap l' n := by
  obtain ⟨H, h₀, h₁, hA⟩ := SPsh.exists_path_of_comp_eq (IsFibrant.out (Z := W))
    ((SPsh.toFibrantReplacement S).app ((forget S).obj X)) (SPsh.toFibrantReplacement_mem _)
    ((forget S).map l) ((forget S).map l') (congrArg (fun t ↦ (forget S).map t) h)
  ext V a
  have ht : (((SPsh.toFibrantReplacement S).app ((forget S).obj X)).app V).app _
      ((X.obj V).point (op ⦋0⦌)) = (X.fibrantReplacement.obj V).point (op ⦋0⦌) :=
    PointedSSet.app_point (X.toFibrantReplacement.app V) _
  have e := congrFun (congrArg (fun f ↦ (f.app (op ⦋0⦌) : _ → _)) (hA V))
    ((X.obj V).point (op ⦋0⦌))
  exact π_map_eq_of_path (l.app V).right (l'.app V).right (H.app V) (h₀ V) (h₁ V) _ _
    ((congrArg ((H.app V).app _) ht.symm).trans (e.trans
      (congrArg (fun y ↦ (constPath _).app _ ((toPoints _).app _ y))
        ((congrArg ((l.app V).right.app _) ht).trans (PointedSSet.app_point (l.app V) _))))) a

/-- The first step of the suspension map does not depend on the extension `R E ⟶ Ω^{2,1} R E'` of
the adjoint of `σ`. -/
theorem suspensionPiMap_eq_of_lift {E E' : MotSpaceFtOn S} (σ : (circle S ⊗ E) ⊗ gm S ⟶ E')
    (l : E.fibrantReplacement ⟶ loopsP1 E'.fibrantReplacement)
    (hl : E.toFibrantReplacement ≫ l = loopsP1Adjoint (σ ≫ E'.toFibrantReplacement)) (n : ℕ) :
    suspensionPiMap σ n = piGrpMap l n ≫ loopsP1PiMap E'.fibrantReplacement n :=
  congrArg (· ≫ loopsP1PiMap E'.fibrantReplacement n)
    (piGrpMap_eq_of_toFibrantReplacement_comp_eq (suspensionLift σ) l
      ((toFibrantReplacement_suspensionLift σ).trans hl.symm) n)

/-- **The suspension map does not depend on the chosen extension**: `motivicSuspension σ n w` is
computed by any extension `l : R E ⟶ Ω^{2,1} R E'` of the adjoint of `σ` followed by `E' ⟶ R E'`. -/
theorem motivicSuspension_eq_of_lift {E E' : MotSpaceFtOn S} (σ : (circle S ⊗ E) ⊗ gm S ⟶ E')
    (l : E.fibrantReplacement ⟶ loopsP1 E'.fibrantReplacement)
    (hl : E.toFibrantReplacement ≫ l = loopsP1Adjoint (σ ≫ E'.toFibrantReplacement)) (n w : ℕ) :
    motivicSuspension σ n w = eqToHom (motivicPiPresheaf_eq E n w) ≫
      gmLoopsIterMap w (piGrpMap l n ≫ loopsP1PiMap E'.fibrantReplacement n) ≫
        eqToHom (motivicPiPresheaf_eq E' (n + 1) (w + 1)).symm :=
  congrArg (fun φ ↦ eqToHom (motivicPiPresheaf_eq E n w) ≫ gmLoopsIterMap w φ ≫
    eqToHom (motivicPiPresheaf_eq E' (n + 1) (w + 1)).symm) (suspensionPiMap_eq_of_lift σ l hl n)

end MotSpaceFtOn
end AtlasOfSpheres
