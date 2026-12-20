import AtlasOfSpheres.Theory.Stable.C2.C2Fibrant
import Mathlib.Algebra.Category.Grp.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup

/-!
# The homotopy groups of the fixed points of a `C₂`-space

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

## Main definitions and results

* `C2Space.fixedOrbit`: the orbit `C₂/C₂`; the value of a `C₂`-space there is its space of fixed
  points.
* `C2Space.piFixed n`: `X ↦ π_{n+1}((R X)^{C₂})`, the simplicial homotopy group of the fixed
  points of the fibrant replacement (`C2Fibrant.lean`), at the image of the base point; a functor
  to groups. It is `π^{C₂}_{n+1,0}(X)`, the bidegree of trivial representation spheres; all
  bidegrees are in `C2HomotopyData.lean`.

## Generality

Any pointed `C₂`-space; the orbit could be any orbit, `C₂/C₂` is the one the homotopy groups of
the atlas are read at.

## References

None read for this file: the homotopy groups are the simplicial ones of TauCeti, read at the
fixed points.
-/

open CategoryTheory Limits TauCeti Opposite Simplicial

noncomputable section

namespace AtlasOfSpheres

namespace C2Space

/-- The orbit `C₂/C₂`, at which a `C₂`-space has its fixed points. -/
abbrev fixedOrbit : C2Orbit := Action.OrbitCategory.mk ⊤

/-- The map of `π` along equal maps, with the base-point proof carried along. -/
private lemma π_map_congr {n : ℕ} {X Y : SSet.{0}} {x : X _⦋0⦌} {y : Y _⦋0⦌} {f g : X ⟶ Y}
    (h : f = g) (hf : f.app _ x = y) (a : SSet.KanComplex.π n X x) :
    SSet.KanComplex.π.map f hf a = SSet.KanComplex.π.map g (h ▸ hf) a := by
  subst h
  rfl

/-- **`π^{C₂}_{n+1,0}(X)`**: the homotopy group `π_{n+1}` of the fixed points of the fibrant
replacement, at the base point, as a functor of the pointed `C₂`-space. -/
def piFixed (n : ℕ) : C2Space ⥤ GrpCat.{0} where
  obj X := GrpCat.of (SSet.KanComplex.π (n + 1)
    ((fibrantReplacement.obj X).obj (op fixedOrbit)).right (PointedSSet.point _ (op ⦋0⦌)))
  map φ := GrpCat.ofHom (SSet.KanComplex.π.mapHom ((fibrantReplacement.map φ).app _).right
    (PointedSSet.app_point _ _))
  map_id X := by
    ext a
    exact (π_map_congr (congrArg (fun t : fibrantReplacement.obj X ⟶ fibrantReplacement.obj X ↦
      CommaMorphism.right (t.app (op fixedOrbit))) (fibrantReplacement.map_id X)) _ a).trans
      (SSet.KanComplex.π.map_id a)
  map_comp {X _ Z} φ ψ := by
    ext a
    exact (π_map_congr (congrArg (fun t : fibrantReplacement.obj X ⟶ fibrantReplacement.obj Z ↦
      CommaMorphism.right (t.app (op fixedOrbit))) (fibrantReplacement.map_comp φ ψ)) _ a).trans
      (SSet.KanComplex.π.map_map _ (PointedSSet.app_point _ _) _ (PointedSSet.app_point _ _)
        a).symm

end C2Space

end AtlasOfSpheres
