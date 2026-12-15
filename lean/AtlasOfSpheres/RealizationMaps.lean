import AtlasOfSpheres.ComplexRealization
import AtlasOfSpheres.BaseSections
import AtlasOfSpheres.EquivariantStable

/-!
# Complex, real and `C₂`-equivariant realization on homotopy groups of motivic spheres

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The atlas maps `complex_unstable` (`complexUnstable`) and `real_unstable` (`realUnstable`,
`realUnstableGrp`). The route: the sphere `S^{d+q,q}` maps to the presheaf
`Map(T(-), S^{d+qσ})` of (equivariant) maps on complex points (`Realization.sphereMap`,
`SphereRealization.lean`). This presheaf is motivically fibrant, so the map extends to the fibrant
replacement and acts on the homotopy presheaves (`Realization.piMap`, `RealizationPi.lean`), where
`𝔾ₘ`-loops go to loops. The sections over a field of the homotopy sheaf are those of the presheaf
(`BaseSections.lean`).

Not formalized: the realization as a functor on the homotopy category of motivic spaces, and that
these maps are the ones it induces; that they are natural in the sphere and commute with
suspensions. The simplicial loop coordinates come in TauCeti's order, so an identification with a
map of the literature may hold only up to a sign that depends on the degrees. Real realization is
defined by the fixed points of the complex one, not by the real points directly.
-/

open CategoryTheory Opposite TauCeti TauCeti.SchemePointTopology AlgebraicGeometry unitInterval

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

/-! ### Groups -/

section Groups

/-- A homomorphism to the opposite of a commutative group, as a homomorphism to the group. -/
def unopHom {G H : Type*} [Group G] [Group H] (h : ∀ a b : H, a * b = b * a) (f : G →* Hᵐᵒᵖ) :
    G →* H where
  toFun g := (f g).unop
  map_one' := by rw [map_one]; rfl
  map_mul' a b := by rw [map_mul, MulOpposite.unop_mul, h]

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

/-- The map of the homotopy presheaves of a motivic sphere over the base to the homotopy groups of
the fixed points of the iterated loops of a representation sphere. -/
def sphereFixHom {k K : Type} [Field k] [NontriviallyNormedField K] [Algebra k K]
    [CompleteSpace K] [LocallyCompactSpace K] [SecondCountableTopology K] [NormedAlgebra ℝ K]
    {c : Conj k K} {ε : Bool} {l : (pointsRealization c).GmLoop ε} {e : Bool} (G : GmSphere l e)
    (d q n w : ℕ) :
    (motivicPiPresheaf (motSphereFt (Spec (.of k)) d q) n w).obj (op (ftBase (.of k))) →*
      (HomotopyGroup (Fin (n + 1)) ((loops ε)^[w] (rep e d q)).Fix
        ((loops ε)^[w] (rep e d q)).fixPt)ᵐᵒᵖ :=
  ((pointsRealization c).piGrpToFix _ (basePt c) (basePt_fixed c) n).comp
    ((piMap l (sphereMap G d q) n w).app (op (ftBase (.of k)))).hom

/-- **Complex realization** on the homotopy presheaves over `ℂ`: a class of
`π_{n+1+w,w}(S^{d+q,q})(ℂ)` goes to the class in `π_{n+1+w}(S^{d+q})` of its map on complex points,
read on the cube `I^{n+1} × I^w` along TauCeti's cube map `I^w ⟶ S^w`, the `w` loops in
`𝔾ₘ(ℂ) = ℂˣ` running around the circle. -/
def complexPiHom (d q n w : ℕ) :
    (motivicPiPresheaf (motSphereFt (Spec (.of ℂ)) d q) n w).obj (op (ftBase (.of ℂ))) →*
      (HomotopyGroup (Fin (n + 1) ⊕ Fin w) (RepSphere d q) (RepSphere.pt d q))ᵐᵒᵖ :=
  (MonoidHom.op ((extProdHom (sphereEval false w (rep false d q))
    (sphereEval_pt_left false w (rep false d q)) (sphereEval_pt_right false w (rep false d q))
    (repCube w) (repCube_boundary w)).comp
    (HomotopyGroup.mapHom ⟨Subtype.val, continuous_subtypeVal⟩ rfl))).comp
    (sphereFixHom complexGmSphere d q n w)

/-- **`C₂`-equivariant realization** on the homotopy presheaves over `ℝ`: a class of
`π_{n+1+w,w}(S^{d+q,q})(ℝ)` goes to the class of its map on complex points, with complex conjugation
as the action of `C₂`. -/
def c2PiHom (d q n w : ℕ) :
    (motivicPiPresheaf (motSphereFt (Spec (.of ℝ)) d q) n w).obj (op (ftBase (.of ℝ))) →*
      (EquivariantHomotopyGroup C₂ (RepSphere 0 w) (RepSphere.pt 0 w) (RepSphere d q)
        (RepSphere.pt d q) (Fin (n + 1)) RepSphere.pt_mem_fixedPoints)ᵐᵒᵖ :=
  (MonoidHom.op (HomotopyGroup.mapHom (toBased w d q) (toBased_pt w d q))).comp
    (sphereFixHom c2GmSphere d q n w)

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

/-- The directions of the cube `I^{n+1} × I^b` are the directions of `I^a` for `n + 1 + b = a`. -/
def cubeIndex {n b a : ℕ} (h : n + 1 + b = a) : Fin (n + 1) ⊕ Fin b ≃ Fin a :=
  finSumFinEquiv.trans (finCongr h)

/-- **Complex realization** `π_{a,b}(S^{p,q})(ℂ) ⟶ π_a(S^p)`, the atlas map `complex_unstable`, for
`a ≥ b + 2` (the abelian level) and `q ≤ p`. A class is represented by a map of motivic spaces; it
goes to the map it induces on complex points, where the simplicial circle goes to the circle by
TauCeti's cube map and `𝔾ₘ(ℂ) = ℂˣ` to the circle by `z ↦ z/|z|`. -/
def complexUnstable (p q a b : ℕ) (hq : q ≤ p) (hb : b + 2 ≤ a) [NeZero a] :
    (baseSections (.of ℂ) AddCommGrpCat.{0}).obj
      (motivicPiAb (motSphereFt (Spec (.of ℂ)) (p - q) q) (a - b - 1) b) →+
        Additive (SpherePi p a) :=
  abSectionsHom (.of ℂ) _ (spherePi_comm (Or.inl (by omega)))
    (unopHom (spherePi_comm (Or.inl (by omega)))
      ((MonoidHom.op ((HomotopyGroup.homeomorphMulEquivOfEq (c2UnderlyingHomeomorph p q hq)
        (c2UnderlyingHomeomorph_pt p q hq)).toMonoidHom.comp
          (HomotopyGroup.congrMulEquiv (cubeIndex (by omega))).toMonoidHom)).comp
            (complexPiHom (p - q) q (a - b - 1) b)))

/-- The passage to the fixed points after `C₂`-equivariant realization: a class of
`π_{n+1+w,w}(S^{d+q,q})(ℝ)` goes to the class in `π_{n+1}(S^d)` of its map on real points, the
fixed points of complex conjugation on the complex points, at the point `-1` of `𝔾ₘ(ℝ)` in each of
the `w` factors. -/
def realPiHom (d q n w : ℕ) :
    (motivicPiPresheaf (motSphereFt (Spec (.of ℝ)) d q) n w).obj (op (ftBase (.of ℝ))) →*
      (SpherePi d (n + 1))ᵐᵒᵖ :=
  (MonoidHom.op ((HomotopyGroup.homeomorphMulEquivOfEq (RepSphere.fixedPointsHomeomorph d q)
      RepSphere.fixedPointsHomeomorph_pt).toMonoidHom.comp
    (HomotopyGroup.mapHom (BasedEquivariantMaps.evalFixed (RepSphere.southPole 0 w)
      RepSphere.southPole_mem_fixedPoints) rfl))).comp (c2PiHom d q n w)

/-- The homotopy groups of spheres along equalities of the dimension and of the degree. -/
def spherePiCast {m m' i j : ℕ} [NeZero i] [NeZero j] (hm : m = m') (h : i = j) :
    SpherePi m i →* SpherePi m' j := by
  subst hm h; exact MonoidHom.id _

/-- **Real realization** `π_{a,b}(S^{p,q})(ℝ) ⟶ π_{a-b}(S^{p-q})`, the atlas map `real_unstable`,
for `a ≥ b + 2` (the abelian level). It is defined as `C₂`-equivariant realization followed by the
passage to the fixed points: the real points are the fixed points of complex conjugation on the
complex points. -/
def realUnstable (p q a b m i : ℕ) (hm : p - q = m) (hi : a - b = i) (hb : b + 2 ≤ a) [NeZero i] :
    (baseSections (.of ℝ) AddCommGrpCat.{0}).obj
      (motivicPiAb (motSphereFt (Spec (.of ℝ)) (p - q) q) (a - b - 1) b) →+
        Additive (SpherePi m i) :=
  abSectionsHom (.of ℝ) _ (spherePi_comm (Or.inl (by omega)))
    (unopHom (spherePi_comm (Or.inl (by omega)))
      ((MonoidHom.op (spherePiCast (i := a - b - 1 + 1) hm (by omega))).comp
        (realPiHom (p - q) q (a - b - 1) b)))

/-- **Real realization** `π_{a,b}(S^{p,q})(ℝ) ⟶ π_{a-b}(S^{p-q})` on the sheaves of groups, for
`a ≥ b + 1` and `q + 1 ≤ p`. -/
def realUnstableGrp (p q a b m i : ℕ) (hm : p - q = m) (hi : a - b = i) (hb : b + 1 ≤ a)
    (hq : q + 1 ≤ p) [NeZero i] :
    (baseSections (.of ℝ) AddGrpCat.{0}).obj
      (motivicPiGrp (motSphereFt (Spec (.of ℝ)) (p - q) q) (a - b - 1) b) →+
        Additive (SpherePi m i) :=
  grpSectionsHom (.of ℝ) _
    (unopHom (spherePi_comm (Or.inr (by omega)))
      ((MonoidHom.op (spherePiCast (i := a - b - 1 + 1) hm (by omega))).comp
        (realPiHom (p - q) q (a - b - 1) b)))

end AtlasOfSpheres

end
