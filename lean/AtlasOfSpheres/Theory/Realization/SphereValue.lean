import AtlasOfSpheres.Theory.Realization.StableEval

/-!
# The class of a motivic sphere on the points, as a class of a sphere

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The one map behind the realization maps of the atlas into the homotopy groups of spheres, unstable
and stable.

## Main definitions

* `sphereVal G x hx d q n w cb β : π_{n+1+w,w}(S^{d+q,q})(U) →* π_{i+1}(S^k)`: a class goes to the
  class of its map on the points (`Realization.spherePi`), read on the cube `I^{n+1} × I^w` and in
  the sphere `S^{d+q}` (`cubeVal`). The orders `cb` of the `n + 1` simplicial and the `w` loop
  coordinates of the cube and `β` of the `q` sign and the `d` trivial coordinates of the sphere are
  parameters.
* `blockIndex`: the order "first group, then second group". The unstable maps use it for the cube
  (simplicial coordinates, then loop coordinates) and for the sphere (sign coordinates, then
  trivial coordinates), and the stable maps start their sequence with it.

## Main results

* `sphereVal_circleSuspension`: **the simplicial suspension goes to the suspension of the
  spheres**, when the new coordinates of the cube and of the sphere are placed last.
* `sphereVal_gmSuspension`: **the `𝔾ₘ`-suspension goes to the suspension of the spheres**, when
  the new coordinates are placed last.
* `sphereVal_suspension`: the `ℙ¹`-suspension goes to the twofold suspension.
* `repToSphere_blockIndex`: in the block order the homeomorphism `S^{d+qσ} ≅ S^{d+q}` is
  `RepSphere.underlyingHomeomorph`, the one that the forgetful map of the `C₂`-equivariant atlas
  uses (`c2Underlying`).

No sign appears in the three suspension theorems. Not proved, here or elsewhere in the library:
how `sphereVal` changes with the orders. (A permutation of the cube should act on the class by its
sign; a permutation of the coordinates of the target sphere is a map of degree its sign, which
acts by that sign only after stabilization.) So for the block orders, which the unstable maps use,
the compatibility of `sphereVal` with the two suspensions is not proved.

## References

No source was read for this file: it fixes conventions of this library.

## Generality

`blockIndex` and `repToSphere_blockIndex` are statements about index types and about spheres. The
rest holds for any realization functor with a map of the points of `𝔾ₘ` to the circle `S^σ`
(`Realization.GmSphere`); the atlas uses complex points over `ℂ` and over `ℝ`.
-/

open CategoryTheory Opposite TauCeti AlgebraicGeometry

noncomputable section

namespace AtlasOfSpheres

/-! ### The block order -/

/-- The block order of two groups of coordinates: those of the first group, then those of the
second. -/
def blockIndex {m n k : ℕ} (h : m + n = k) : Fin m ⊕ Fin n ≃ Fin k :=
  finSumFinEquiv.trans (finCongr h)

/-- The block order on the first group. -/
lemma blockIndex_inl {m n k : ℕ} (h : m + n = k) (j : Fin m) :
    blockIndex h (.inl j) = Fin.cast h (Fin.castAdd n j) := rfl

/-- The block order on the second group. -/
lemma blockIndex_inr {m n k : ℕ} (h : m + n = k) (j : Fin n) :
    blockIndex h (.inr j) = Fin.cast h (Fin.natAdd m j) := rfl

/-- **With its coordinates in the block order, the representation sphere `S^{d+qσ}` is its
underlying sphere**: the sign coordinates first, then the trivial ones, the distinguished
coordinate last. -/
lemma repToSphere_blockIndex {d q k : ℕ} (h : q + d = k) (x : RepSphere d q) :
    repToSphere (blockIndex h) x = sphereCongr h (RepSphere.underlyingHomeomorph d q x) := by
  subst h
  refine Subtype.ext (PiLp.ext fun i ↦ ?_)
  obtain ⟨u, rfl⟩ := (finSumFinEquiv (m := q) (n := d + 1)).surjective i
  refine Eq.trans ?_ (underlyingHomeomorph_apply x u).symm
  rcases u with j | j
  · exact (PSph.toSphere_castSucc (blockIndex rfl) (RepSphere.toPSph d q x) (.inl j)).trans
      (RepSphere.toPSph_apply x _)
  · refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · exact (PSph.toSphere_last (blockIndex rfl) (RepSphere.toPSph d q x)).trans
        (RepSphere.toPSph_apply x _)
    · exact (PSph.toSphere_castSucc (blockIndex rfl) (RepSphere.toPSph d q x) (.inr j)).trans
        (RepSphere.toPSph_apply x _)

/-! ### The value of a class -/

open Realization EqSpace MotSpaceFtOn

variable {S : Scheme.{0}} {R : Realization S Unit} {ε c : Bool} {l : R.GmLoop ε} (G : GmSphere l c)
  {U : SmFtSite S} (x : R.T.obj U) (hx : R.actOn U () x = x)

/-- **The map of the homotopy presheaf of a motivic sphere, at a fixed point, to the homotopy group
of the sphere**, for an order `cb` of the coordinates of the cube and an order `β` of the
coordinates of the sphere: the class of a map `S^{n+1+w,w} → S^{d+q,q}` goes to the class of the
map `I^{n+1} × I^w → S^{d+qσ} ≅ S^{d+q}` that it induces on the points. -/
def sphereVal (d q n w : ℕ) {i k : ℕ} (cb : Fin (n + 1) ⊕ Fin w ≃ Fin (i + 1))
    (β : Fin q ⊕ Fin d ≃ Fin k) :
    (motivicPiPresheaf (motSphereFt S d q) n w).obj (op U) →* SpherePi k (i + 1) :=
  (cubeVal ε c cb β).comp (spherePi G x hx d q n w)

/-- **The simplicial suspension goes to the suspension of the spheres**, with the new simplicial
coordinate of the cube and the new trivial coordinate of the sphere last. -/
theorem sphereVal_circleSuspension (d q n w : ℕ) {i k : ℕ} [NeZero k]
    (cb : Fin (n + 1) ⊕ Fin w ≃ Fin (i + 1)) (β : Fin q ⊕ Fin d ≃ Fin k)
    (a : (motivicPiPresheaf (motSphereFt S d q) n w).obj (op U)) :
    sphereVal G x hx (d + 1) q (n + 1) w (stepIndex 0 1 cb) (stepIndex 1 0 β)
        (((circleSuspension (sphereCircleMap S d q) n w).app (op U)).hom a) =
      sphereSuspensionHom k i (sphereVal G x hx d q n w cb β a) :=
  (congrArg _ (spherePi_circleSuspension G x hx d q n w a)).trans (cubeVal_circle ε c cb β _)

/-- **The `𝔾ₘ`-suspension goes to the suspension of the spheres**, with the new loop coordinate of
the cube and the new sign coordinate of the sphere last. -/
theorem sphereVal_gmSuspension (d q n w : ℕ) {i k : ℕ} [NeZero k]
    (cb : Fin (n + 1) ⊕ Fin w ≃ Fin (i + 1)) (β : Fin q ⊕ Fin d ≃ Fin k)
    (a : (motivicPiPresheaf (motSphereFt S d q) n w).obj (op U)) :
    sphereVal G x hx d (q + 1) n (w + 1) (stepIndex 1 0 cb) (stepIndex 0 1 β)
        (((gmSuspension (sphereGmMap S d q) n w).app (op U)).hom a) =
      sphereSuspensionHom k i (sphereVal G x hx d q n w cb β a) :=
  (congrArg _ (spherePi_gmSuspension G x hx d q n w a)).trans (cubeVal_sign ε c G cb β _)

/-- **The `ℙ¹`-suspension goes to the twofold suspension**, with the new coordinates last: it is
the simplicial suspension followed by the `𝔾ₘ`-suspension. -/
theorem sphereVal_suspension (d q n w : ℕ) {i k : ℕ} [NeZero k]
    (cb : Fin (n + 1) ⊕ Fin w ≃ Fin (i + 1)) (β : Fin q ⊕ Fin d ≃ Fin k)
    (a : (motivicPiPresheaf (motSphereFt S d q) n w).obj (op U)) :
    sphereVal G x hx (d + 1) (q + 1) (n + 1) (w + 1) (stepIndex 1 0 (stepIndex 0 1 cb))
        (stepIndex 0 1 (stepIndex 1 0 β))
        (((motivicSuspension (sphereStructureMap S d q) n w).app (op U)).hom a) =
      sphereSuspensionHom (k + 1) (i + 1)
        (sphereSuspensionHom k i (sphereVal G x hx d q n w cb β a)) := by
  have h := congrArg (fun φ ↦ (φ.app (op U)).hom a) (motivicSuspension_sphereStructureMap
    (S := S) d q n w)
  refine (congrArg (sphereVal G x hx (d + 1) (q + 1) (n + 1) (w + 1) _ _) h).trans ?_
  refine (sphereVal_gmSuspension G x hx (d + 1) q (n + 1) w _ _ _).trans ?_
  exact congrArg (sphereSuspensionHom (k + 1) (i + 1))
    (sphereVal_circleSuspension G x hx d q n w cb β a)

end AtlasOfSpheres

end
