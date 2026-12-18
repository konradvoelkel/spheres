import AtlasOfSpheres.Theory.Realization.ComplexRealization
import AtlasOfSpheres.Theory.Realization.SphereValue
import AtlasOfSpheres.Theory.Motivic.BaseSections
import AtlasOfSpheres.Theory.Equivariant.EquivariantStable

/-!
# Complex, real and `C₂`-equivariant realization on homotopy groups of motivic spheres

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

## Main definitions

* `complexUnstable`: the atlas map `complex_unstable`, `π_{a,b}(S^{p,q})(ℂ) ⟶ π_a(S^p)`.
* `realUnstable`, `realUnstableGrp`: the atlas map `real_unstable`,
  `π_{a,b}(S^{p,q})(ℝ) ⟶ π_{a-b}(S^{p-q})`, on the abelian sheaves and on the sheaves of groups.
* `complexPiHom`, `c2PiHom`, `realPiHom`: the same maps on the homotopy presheaves, in the indices
  `d = p - q`, `n = a - b - 1`, `w = b` of the definitions.

## The route

The sphere `S^{d+q,q}` maps to the presheaf `Map(T(-), S^{d+qσ})` of (equivariant) maps on complex
points (`Realization.sphereMap`, `SphereRealization.lean`). This presheaf is motivically fibrant, so
the map extends to the fibrant replacement and acts on the homotopy presheaves (`Realization.piMap`,
`RealizationPi.lean`), where `𝔾ₘ`-loops go to loops. Evaluation at the point of the base gives a
class of `π_{n+1}` of the fixed points of the `w`-fold loops of `S^{d+qσ}`
(`Realization.spherePi`, `SphereSuspension.lean`). The sections over a field of the homotopy sheaf
are those of the presheaf (`BaseSections.lean`).

## One orientation (Konrad's decision of 2026-12-18)

A realization map identifies the realization of a motivic sphere with a sphere, on the source and
on the target. The unstable maps of this file and the stable maps (`StableRealization.lean`,
`StableC2Realization.lean`) use the same identifications since 2026-12-18. The steps, with what each
map used before and uses now:

1. *A simplicial class of `π_{n+1}`, on the cube `I^{n+1}`.*
   Before, unstable: by TauCeti's quotient map `q : I^{n+1} → Δ^{n+1}`; this reverses products, and
   the maps were homomorphisms by the commutativity of the target.
   Before, stable: by `q ∘ ρ`, with `ρ t = (1 - tₙ, …, 1 - t₀)` the reversal of the cube; a
   homomorphism in every degree.
   Now, both: by `q ∘ ρ` (`TopCat.toSSetPiMulEquivHomotopyGroupReverse`, in
   `Realization.piGrpToFix`).
2. *The `w`-fold loops, on the cube `I^w`.* Before and now, both: by TauCeti's cube map
   `I^w → S^w = S^{wσ}` (`repCube`, in `cubeVal`).
3. *The order of the coordinates of the cube `I^{n+1} × I^w`.* Before and now, unstable: the
   simplicial coordinates, then the loop coordinates (`blockIndex`). Stable: this order at the first
   term of the sequence, and each `ℙ¹`-suspension adds its two coordinates at the end (`cubeOrder`).
4. *The homeomorphism `S^{d+qσ} ≅ S^{d+q}`.* Before and now, unstable: the sign coordinates, then
   the trivial ones; it was written `c2UnderlyingHomeomorph` and is now
   `repToSphere (blockIndex _)`, the same homeomorphism (`repToSphere_blockIndex`). Stable: this
   order at the first term, new coordinates at the end (`sphereOrder`).
5. *`C₂`: the fixed points of the loops as based equivariant maps.* Before and now, both: the
   exponential law `toBased`.

So the two differed in the first step only, by the homeomorphism `ρ` of the cube. On a commutative
group `π_{n+1}` the map induced by `ρ` is the sign `(-1)^{(n+1)(n+2)/2}`; this sign stood between
the unstable and the stable maps, and it is gone from the definitions. It is not proved in Lean and
no proof uses it.

The reason for `q ∘ ρ`: the simplicial suspension is then the product with the circle in the last
coordinate of the cube, the convention of TauCeti's suspension homomorphism of the spheres
(`Realization.spherePi_circleSuspension`). The realization maps commute with the two motivic
suspensions without a sign when the new coordinates are placed last (`sphereVal_circleSuspension`,
`sphereVal_gmSuspension`), and the stable map on the first term of its sequence is the unstable map
followed by the stabilization (`stableTerm_zero`, `complexStable_ι_zero`).

What changed for a reader of the atlas: `complex_unstable` and `real_unstable` changed by the sign
`(-1)^{i(i+1)/2}`, `i = a - b`. Injectivity, surjectivity and bijectivity, the only values the atlas
records for these maps, do not see it.

## Not formalized

The realization as a functor on the homotopy category of motivic spaces, and that these maps are
the ones it induces; that they are natural in the sphere. The compatibility with the suspensions is
proved for the orders with the new coordinates last, not for the block orders of the unstable maps
(the two differ by a permutation of the coordinates, see `SphereValue.lean`). Real realization is
defined by the fixed points of the complex one, not by the real points directly.

## Generality

`abSectionsHom` and `grpSectionsHom` are statements about presheaves of groups over a Henselian
local ring. `basePt` is defined for every field `k` with a complete, locally compact extension `K`.
The maps on homotopy presheaves are instances of `sphereVal` and `Realization.spherePi`, which are
defined for every realization functor; this file fixes `ℂ/ℂ` and `ℂ/ℝ`.
-/

open CategoryTheory Opposite TauCeti TauCeti.SchemePointTopology AlgebraicGeometry unitInterval


noncomputable section

namespace AtlasOfSpheres

/-! ### Groups -/

section Groups

/-- A homomorphism from the group `P(Spec R)` to a commutative group extends to the sections over
`Spec R` of the abelian sheaf of `P`. -/
def abSectionsHom (R : CommRingCat.{0}) [HenselianLocalRing R]
    (P : (SmFtSite (Spec R))ᵒᵖ ⥤ GrpCat.{0}) {H : Type} [Group H] (h : ∀ a b : H, a * b = b * a)
    (f : P.obj (op (ftBase R)) →* H) :
    (baseSections R AddCommGrpCat.{0}).obj (abSheafify P) →+ Additive H :=
  letI : CommGroup H := { (inferInstance : Group H) with mul_comm := h }
  (MonoidHom.toAdditive (Group.Abelianization.lift f)).comp
    ((abSheafifySectionsIso R).hom.app P).hom

/-- A homomorphism from the group `P(Spec R)` is a homomorphism from the sections over `Spec R` of
the sheaf of `P`. -/
def grpSectionsHom (R : CommRingCat.{0}) [HenselianLocalRing R]
    (P : (SmFtSite (Spec R))ᵒᵖ ⥤ GrpCat.{0}) {H : Type} [Group H]
    (f : P.obj (op (ftBase R)) →* H) :
    (baseSections R AddGrpCat.{0}).obj (grpSheafify P) →+ Additive H :=
  (MonoidHom.toAdditive f).comp (grpSheafifySectionsIso R P).hom.hom

end Groups

/-! ### The point of the base -/

section Base

variable {k K : Type} [Field k] [NontriviallyNormedField K] [Algebra k K]
  [CompleteSpace K] [LocallyCompactSpace K] [SecondCountableTopology K] [NormedAlgebra ℝ K]
  (c : Conj k K)

/-- The point of `Spec k`. -/
def basePt : (pointsRealization c).T.obj (ftBase (.of k)) :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap k K)), Category.comp_id _⟩

lemma basePt_fixed : (pointsRealization c).actOn (ftBase (.of k)) () (basePt c) = basePt c :=
  Subtype.ext ((Category.comp_id _).symm.trans
    ((conjPt c (basePt c)).property.trans (Category.comp_id _).symm |>.trans (by rfl)))

end Base

/-! ### The maps on homotopy groups -/

open Realization EqSpace

/-- **Complex realization** on the homotopy presheaves over `ℂ`: a class of
`π_{n+1+w,w}(S^{d+q,q})(ℂ)` goes to the class in `π_{n+1+w}(S^{d+q})` of its map on complex points,
read on the cube `I^{n+1} × I^w` along TauCeti's cube map `I^w ⟶ S^w`, the `w` loops in
`𝔾ₘ(ℂ) = ℂˣ` running around the circle. The coordinates of the cube and of the sphere are in the
block order. -/
def complexPiHom (d q n w : ℕ) {i k : ℕ} (hi : n + 1 + w = i + 1) (hk : q + d = k) :
    (motivicPiPresheaf (motSphereFt (Spec (.of ℂ)) d q) n w).obj (op (ftBase (.of ℂ))) →*
      SpherePi k (i + 1) :=
  sphereVal complexGmSphere (basePt (.refl ℂ ℂ)) (basePt_fixed _) d q n w (blockIndex hi)
    (blockIndex hk)

/-- **`C₂`-equivariant realization** on the homotopy presheaves over `ℝ`: a class of
`π_{n+1+w,w}(S^{d+q,q})(ℝ)` goes to the class of its map on complex points, with complex conjugation
as the action of `C₂`. -/
def c2PiHom (d q n w : ℕ) :
    (motivicPiPresheaf (motSphereFt (Spec (.of ℝ)) d q) n w).obj (op (ftBase (.of ℝ))) →*
      EquivariantHomotopyGroup C₂ (RepSphere 0 w) (RepSphere.pt 0 w) (RepSphere d q)
        (RepSphere.pt d q) (Fin (n + 1)) RepSphere.pt_mem_fixedPoints :=
  (HomotopyGroup.mapHom (toBased w d q) (toBased_pt w d q)).comp
    (spherePi c2GmSphere (basePt .complex) (basePt_fixed _) d q n w)

/-! ### The atlas maps -/

/-- The homotopy groups of spheres are commutative: in degree at least `2` always, in degree `1` by
`π₁(S¹) ≅ ℤ` and `π₁(Sⁿ) = 0` for `n ≥ 2`. (The sphere `S⁰` is left out in degree `1`.) -/
lemma spherePi_comm {m i : ℕ} [NeZero i] (h : 2 ≤ i ∨ 1 ≤ m) (x y : SpherePi m i) :
    x * y = y * x := by
  by_cases hi : 2 ≤ i
  · have : Nontrivial (Fin i) := Fin.nontrivial_iff_two_le.2 hi
    exact mul_comm x y
  · obtain rfl : i = 1 := by have := NeZero.ne i; omega
    obtain rfl | hm : m = 1 ∨ 1 < m := by omega
    · obtain ⟨e⟩ := spherePi_one_one
      refine Additive.ofMul.injective (e.injective ?_)
      exact (e.map_add (.ofMul x) (.ofMul y)).trans
        ((add_comm _ _).trans (e.map_add (.ofMul y) (.ofMul x)).symm)
    · obtain ⟨e⟩ := spherePi_unit_of_lt hm
      exact Additive.ofMul.injective (e.injective rfl)

/-- The homotopy groups of spheres along equalities of the dimension and of the degree. -/
def spherePiCast {m m' i j : ℕ} [NeZero i] [NeZero j] (hm : m = m') (h : i = j) :
    SpherePi m i →* SpherePi m' j := by
  subst hm h; exact MonoidHom.id _

/-- **Complex realization** `π_{a,b}(S^{p,q})(ℂ) ⟶ π_a(S^p)`, the atlas map `complex_unstable`, for
`a ≥ b + 2` (the abelian level) and `q ≤ p`. A class is represented by a map of motivic spaces; it
goes to the map it induces on complex points, where the simplicial circle goes to the circle by
TauCeti's cube map and `𝔾ₘ(ℂ) = ℂˣ` to the circle by `z ↦ z/|z|`. It is `complexPiHom` for
`d = p - q`, `n = a - b - 1`, `w = b`. -/
def complexUnstable (p q a b : ℕ) (hq : q ≤ p) (hb : b + 2 ≤ a) [NeZero a] :
    (baseSections (.of ℂ) AddCommGrpCat.{0}).obj
      (motivicPiAb (motSphereFt (Spec (.of ℂ)) (p - q) q) (a - b - 1) b) →+
        Additive (SpherePi p a) :=
  abSectionsHom (.of ℂ) _ (spherePi_comm (Or.inl (by omega)))
    ((spherePiCast (i := a - 1 + 1) rfl (by omega)).comp
      (complexPiHom (p - q) q (a - b - 1) b (by omega) (by omega)))

/-- The passage to the fixed points after `C₂`-equivariant realization: a class of
`π_{n+1+w,w}(S^{d+q,q})(ℝ)` goes to the class in `π_{n+1}(S^d)` of its map on real points, the
fixed points of complex conjugation on the complex points, at the point `-1` of `𝔾ₘ(ℝ)` in each of
the `w` factors. -/
def realPiHom (d q n w : ℕ) :
    (motivicPiPresheaf (motSphereFt (Spec (.of ℝ)) d q) n w).obj (op (ftBase (.of ℝ))) →*
      SpherePi d (n + 1) :=
  ((HomotopyGroup.homeomorphMulEquivOfEq (RepSphere.fixedPointsHomeomorph d q)
      RepSphere.fixedPointsHomeomorph_pt).toMonoidHom.comp
    (HomotopyGroup.mapHom (BasedEquivariantMaps.evalFixed (RepSphere.southPole 0 w)
      RepSphere.southPole_mem_fixedPoints) rfl)).comp (c2PiHom d q n w)

/-- **Real realization** `π_{a,b}(S^{p,q})(ℝ) ⟶ π_{a-b}(S^{p-q})`, the atlas map `real_unstable`,
for `a ≥ b + 2` (the abelian level). It is defined as `C₂`-equivariant realization followed by the
passage to the fixed points: the real points are the fixed points of complex conjugation on the
complex points. -/
def realUnstable (p q a b m i : ℕ) (hm : p - q = m) (hi : a - b = i) (hb : b + 2 ≤ a) [NeZero i] :
    (baseSections (.of ℝ) AddCommGrpCat.{0}).obj
      (motivicPiAb (motSphereFt (Spec (.of ℝ)) (p - q) q) (a - b - 1) b) →+
        Additive (SpherePi m i) :=
  abSectionsHom (.of ℝ) _ (spherePi_comm (Or.inl (by omega)))
    ((spherePiCast (i := a - b - 1 + 1) hm (by omega)).comp (realPiHom (p - q) q (a - b - 1) b))

/-- **Real realization** `π_{a,b}(S^{p,q})(ℝ) ⟶ π_{a-b}(S^{p-q})` on the sheaves of groups, for
`a ≥ b + 1` and `q + 1 ≤ p`. A homomorphism in degree `a - b = 1` too, with no appeal to the
commutativity of the target; so the definition does not use `q + 1 ≤ p`, which is the range in which
the atlas states the map. -/
def realUnstableGrp (p q a b m i : ℕ) (hm : p - q = m) (hi : a - b = i) (hb : b + 1 ≤ a)
    (_hq : q + 1 ≤ p) [NeZero i] :
    (baseSections (.of ℝ) AddGrpCat.{0}).obj
      (motivicPiGrp (motSphereFt (Spec (.of ℝ)) (p - q) q) (a - b - 1) b) →+
        Additive (SpherePi m i) :=
  grpSectionsHom (.of ℝ) _
    ((spherePiCast (i := a - b - 1 + 1) hm (by omega)).comp (realPiHom (p - q) q (a - b - 1) b))

end AtlasOfSpheres

end
