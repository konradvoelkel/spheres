import AtlasOfSpheres.Theory.Realization.RealizationMaps
import AtlasOfSpheres.Theory.Motivic.MotivicDiscreteLoops

/-!
# Complex realization out of the motivic homotopy sheaves of sets

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`complexUnstable` (`RealizationMaps.lean`) starts at the abelian sheaf `π_{a,b}`, `a ≥ b + 2`. This
file defines complex realization `π_{a,b}(S^{p,q})(ℂ) → π_a(S^p)` on the sheaf of sets, for every
`a ≥ b`, a function:

* for `a ≥ b + 1` the sections over `Spec ℂ` of the sheaf of sets are those of the presheaf, the
  underlying set of the group behind `motivicPiGrp` (`MotSpaceFtOn.motivicPiPresheafForgetIso`),
  and the map is `complexPiHom` on it;
* for `a = b` they are the connected components of the `b`-fold derived `𝔾ₘ`-loops of the fibrant
  replacement over `Spec ℂ`. The map of the sphere to `Map(T(-), S^{p})` carries the derived
  `𝔾ₘ`-loops to the loops (`Realization.fibreToLoops`, `b` times: `gmLoopSpaceToSpace`); evaluated
  at the point of `Spec ℂ`, a component is a path component of the `b`-fold loops of the sphere,
  read on the cube `I^b` as a class of `π_b(S^p)` (`cubeValZero`, the degree-`0` case of
  `cubeVal`).

## Main definitions

* `TopCat.toSSetPiZero`: `π_0` of the singular simplicial set of a space to its path components,
  as `π_0` in mathlib's sense (`HomotopyGroup (Fin 0)`).
* `Realization.gmLoopSpaceToSpace`: the derived `𝔾ₘ`-loops of `Map(T(-), K)` to `Map(T(-), Ω^w K)`.
* `Realization.spherePiZero`, `cubeValZero`, `complexPiZero`: degree `0`.
* `complexUnstableSet p q a b`: the atlas map `complex_unstable` out of the sheaf of sets.

## What is and is not proved

Definitions only. The identifications are those of `RealizationMaps.lean` (the reversal of the cube
plays no role in degree `0`, where the simplicial cube is a point). Not formalized: that for
`a ≥ b + 2` this is `complexUnstable` on the underlying sets of the abelianization (both are
`complexPiHom`, but the sheaf of sets is compared with the abelian sheaf only through the
abelianization), and that the degree-`0` piece agrees with the realization of the simplicial
suspension.

## Generality

The `π_0` comparison is for any space. `gmLoopSpaceToSpace` and `spherePiZero` are for any
realization functor `R`; the atlas map fixes `ℂ/ℂ`.

## References

None read for this file: the construction is ours.
-/

universe u

open CategoryTheory Opposite TauCeti AlgebraicGeometry
open scoped unitInterval

noncomputable section

namespace AtlasOfSpheres

/-! ### `π_0` of a singular simplicial set -/

namespace TopCat

/-- The connected components of the singular simplicial set of a space go to its path components:
an edge is a map of the topological `1`-simplex, which is path connected. -/
def toSSetπ₀ToZerothHomotopy (X : _root_.TopCat.{u}) :
    SSet.π₀ (_root_.TopCat.toSSet.obj X) → ZerothHomotopy X :=
  SSet.π₀.lift (fun x ↦ ZerothHomotopy.mk (_root_.TopCat.toSSetObj₀Equiv x)) fun x₀ x₁ e ↦ by
    rcases e with ⟨g, rfl, rfl⟩
    exact Quotient.sound (Joined.map
      (x := Convexity.StdSimplex.map (SimplexCategory.δ (1 : Fin 2)) default)
      (y := Convexity.StdSimplex.map (SimplexCategory.δ (0 : Fin 2)) default)
      (PathConnectedSpace.joined _ _) (X.toSSetObjEquiv _ g).continuous)

/-- **`π_0` of the singular simplicial set of a space is `π_0` of the space**: a vertex goes to its
path component, as a class of maps of the cube `I^0`. -/
def toSSetPiZero (X : _root_.TopCat.{u}) (x : X)
    (y : (_root_.TopCat.toSSet.obj X).obj (op (SimplexCategory.mk 0))) :
    SSet.KanComplex.π 0 (_root_.TopCat.toSSet.obj X) y → HomotopyGroup (Fin 0) X x :=
  (homotopyGroupEquivZerothHomotopyOfIsEmpty (Fin 0) x).symm ∘ toSSetπ₀ToZerothHomotopy X ∘
    SSet.KanComplex.π.zeroEquiv _ y

end TopCat

/-! ### The derived `𝔾ₘ`-loops under a realization functor -/

namespace Realization

open MotSpaceFtOn EqSpace

variable {S : Scheme.{u}} {R : Realization S Unit} {ε : Bool} (l : R.GmLoop ε)

/-- **The `w`-fold derived `𝔾ₘ`-loops of `Map(T(-), K)` go to `Map(T(-), Ω^w K)`**: `fibreToLoops`,
`w` times. -/
def gmLoopSpaceToSpace : (w : ℕ) → (K : EqSpace.{u}) →
    (gmLoopSpace w (R.space K) ⟶ R.space ((EqSpace.loopsIter ε w) K))
  | 0, _ => 𝟙 _
  | w + 1, K => gmLoopSpaceMap w (fibreToLoops l K) ≫ gmLoopSpaceToSpace w (K.loops ε)

/-- **The presheaf behind `π_{w,w}(X)` goes to `π_0` of the fixed points of `Ω^w K`**, for a map
`X ⟶ Map(T(-), K)`, by evaluation at a fixed point of `T(U)`. -/
def piZeroAt {X : MotSpaceFtOn S} {K : EqSpace.{u}} (f : X ⟶ R.space K) (w : ℕ) {U : SmFtSite S}
    (x : R.T.obj U) (hx : R.actOn U () x = x) :
    (motivicPiSetPresheaf X 0 w).obj (op U) →
      HomotopyGroup (Fin 0) ((EqSpace.loopsIter ε w) K).Fix ((EqSpace.loopsIter ε w) K).fixPt :=
  TopCat.toSSetPiZero _ _ _ ∘
    SSet.KanComplex.π.map (_root_.TopCat.toSSet.map (R.evalFix _ x hx)) rfl ∘
      (piSetMap (gmLoopSpaceMap w (fibrantReplacementLift X (R.space K) IsFibrant.out f) ≫
        gmLoopSpaceToSpace l w K) 0).app (op U)

end Realization

namespace Realization

open MotSpaceFtOn EqSpace

variable {S : Scheme.{0}} {R : Realization S Unit} {ε c : Bool} {l : R.GmLoop ε} (G : GmSphere l c)
  {U : SmFtSite S} (x : R.T.obj U) (hx : R.actOn U () x = x)

/-- `spherePi` in degree `0`: the presheaf behind `π_{w,w}(S^{d+q,q})`, at a fixed point, to `π_0`
of the fixed points of the `w`-fold loops of `S^{d+qσ}`. -/
def spherePiZero (d q w : ℕ) : (motivicPiSetPresheaf (motSphereFt S d q) 0 w).obj (op U) →
    HomotopyGroup (Fin 0) ((EqSpace.loopsIter ε w) (rep c d q)).Fix ((EqSpace.loopsIter ε w) (rep c d q)).fixPt :=
  piZeroAt l (sphereMap G d q) w x hx

end Realization

open EqSpace RepSphere Realization MotSpaceFtOn

/-- `cubeVal` in degree `0`: a path component of the fixed points of the `w`-fold loops of
`S^{d+qσ}`, read on the cube `I^w`, as a class of `π_a(S^{d+q})`. -/
def cubeValZero (ε c : Bool) {d q w a k : ℕ} (cb : Fin 0 ⊕ Fin w ≃ Fin a)
    (β : Fin q ⊕ Fin d ≃ Fin k) :
    HomotopyGroup (Fin 0) ((EqSpace.loopsIter ε w) (rep c d q)).Fix ((EqSpace.loopsIter ε w) (rep c d q)).fixPt →
      SpherePi k a :=
  HomotopyGroup.homeomorphEquivOfEq (repToSphere β) (repToSphere_pt β) ∘
    HomotopyGroup.congrEquiv cb ∘
      extProd (fixEval ε c d q w) (fun p ↦ sphereEval_pt_left ε w (rep c d q) p.val)
        (m₀ := ((EqSpace.loopsIter ε w) (rep c d q)).fixPt)
        (fun y ↦ sphereEval_pt_right ε w (rep c d q) y) (repCube w) (repCube_boundary w)

/-- **Complex realization in degree `0`** on the presheaves over `ℂ`: a class of
`π_{w,w}(S^{d+q,q})(ℂ)` goes to the class in `π_w(S^{d+q})` of its map on complex points. -/
def complexPiZero (d q w : ℕ) {k : ℕ} (hk : q + d = k) :
    (motivicPiSetPresheaf (motSphereFt (Spec (.of ℂ)) d q) 0 w).obj (op (ftBase (.of ℂ))) →
      SpherePi k w :=
  cubeValZero false false (blockIndex (Nat.zero_add w)) (blockIndex hk) ∘
    spherePiZero complexGmSphere (basePt (.refl ℂ ℂ)) (basePt_fixed _) d q w

/-- Complex realization on the presheaves of sets over `ℂ`, in every degree `m`:
`complexPiZero` for `m = 0`, `complexPiHom` on the underlying set of the group for `m ≥ 1`. -/
def complexPiSet (d q : ℕ) : (m w : ℕ) → {a k : ℕ} → (m + w = a) → (q + d = k) → [NeZero a] →
    (motivicPiSetPresheaf (motSphereFt (Spec (.of ℂ)) d q) m w).obj (op (ftBase (.of ℂ))) →
      SpherePi k a
  | 0, w, a, _, ha, hk, _ => fun z ↦
      haveI : NeZero w := ⟨by have : a ≠ 0 := NeZero.ne a; omega⟩
      spherePiCast (i := w) (j := a) rfl (by omega) (complexPiZero d q w hk z)
  | n + 1, w, a, _, ha, hk, _ => fun z ↦
      spherePiCast (i := a - 1 + 1) rfl (by omega)
        (complexPiHom d q n w (by omega) hk
          (((MotSpaceFtOn.motivicPiPresheafForgetIso _ n w).inv.app (op (ftBase (.of ℂ)))) z))

/-- The sections over `Spec R` of the sheaf of sets of a presheaf `P` are `P(Spec R)`. -/
def setSheafifySectionsIso (R : CommRingCat.{u}) [HenselianLocalRing R]
    (P : (SmFtSite (Spec R))ᵒᵖ ⥤ Type u) :
    (baseSections R (Type u)).obj (setSheafify P) ≅ P.obj (op (ftBase R)) :=
  (affSheafifySectionsIso R (A := Type u)).app ((AffSmSite.toSmFt (Spec R)).op ⋙ P)

/-- **Complex realization** `π_{a,b}(S^{p,q})(ℂ) → π_a(S^p)` out of the sheaf of sets, the atlas map
`complex_unstable`, for every `a ≥ b` and `q ≤ p`, a function: the sections over `Spec ℂ` are those
of the presheaf, and on them `complexPiSet` with `d = p - q`, `m = a - b`, `w = b`. -/
def complexUnstableSet (p q a b : ℕ) (hq : q ≤ p) (hb : b ≤ a) [NeZero a] :
    (baseSections (.of ℂ) (Type 0)).obj
      (motivicPiSet (motSphereFt (Spec (.of ℂ)) (p - q) q) (a - b) b) → SpherePi p a :=
  complexPiSet (p - q) q (a - b) b (by omega) (by omega) ∘
    (setSheafifySectionsIso (.of ℂ) _).hom

end AtlasOfSpheres
