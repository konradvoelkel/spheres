import AtlasOfSpheres.Theory.Motivic.MotivicSuspensionSetZero

/-!
# The stabilization out of the motivic homotopy sheaves of sets

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`motivicStabilization` (`MotivicStabilization.lean`) starts at the sheaf of groups
`π_{n+1+b,b}(S^{d+q,q})`, so it misses the degree `a - b = 0`, where the sheaf `π_{b,b}` is only a
sheaf of sets. This file defines the stabilization `π_{n+b,b}(S^{d+q,q}) ⟶ π_{s,w}(𝟙)` on the sheaves
of sets for every `n ≥ 0`, into the underlying sheaf of sets of the stable homotopy sheaf:

* for `n = 0`: the simplicial suspension `π_{0+b,b}(S^{d+q,q}) ⟶ π_{1+b,b}(S^{d+1+q,q})` on the sets
  (`sphereCircleSuspensionSetZero`, `MotivicSuspensionSetZero.lean`), then as for `n = 1`;
* for `n ≥ 1`: the sheaf of sets `π_{n+b,b}` is the sheaf of the underlying sets of the presheaf of
  groups behind `motivicPiGrp` (`MotSpaceFtOn.motivicPiPresheafForgetIso`), each group maps to its
  abelianization, and sheafification commutes with the underlying sets
  (`abSheafifyToSetIso`, as `grpSheafifyToSetIso`); then `motivicStabilization` on the underlying
  sets.

## Main definitions

* `abSheafToSet`: the underlying sheaf of sets of a sheaf of abelian groups.
* `motivicPiSetToAb X n w : π_{n+1+w,w}(X) ⟶ π_{n+1+w,w}(X)^{ab}`, on the sheaves of sets.
* `motivicStabilizationSet S d q n b s w : π_{n+b,b}(S^{d+q,q}) ⟶ π_{s,w}(𝟙)` for `s - w = n - d`
  and `w = b - q`, and `motivicStabilizationSetSections` on the sections over the base.

## What is and is not proved

Definitions only. For `n ≥ 1` the map is the group stabilization on the underlying sets by
construction. What `motivicStabilization` leaves open (independence of the term it goes through and
of the order of the suspensions) is inherited; that the degree `0` piece agrees with the suspension
of the groups one degree up is not formalized.

## Generality

Any base scheme `S`, the spheres `S^{d+q,q}`.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

variable (S) in
/-- The underlying sheaf of sets of a sheaf of abelian groups. -/
def abSheafToSet : AbSheafOn S ⥤ Sheaf (smNisnevichTopology S) (Type u) :=
  sheafCompose (smNisnevichTopology S) (forget AddCommGrpCat.{u})

/-- **Sheafification commutes with the underlying sets**, for presheaves of abelian groups. -/
def abSheafifyToSetIso (Q : (SmFtSite S)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (abSheafToSet S).obj ((nisSheafify S AddCommGrpCat.{u}).obj Q) ≅
      setSheafify (Q ⋙ forget AddCommGrpCat.{u}) :=
  let J := AffSmSite.nisnevichTopology S
  let E₁ := (AffSmSite.toSm S).sheafPushforwardContinuous AddCommGrpCat.{u} J
    (smNisnevichTopology S)
  let E₂ := (AffSmSite.toSm S).sheafPushforwardContinuous (Type u) J (smNisnevichTopology S)
  let Q' := (AffSmSite.toSmFt S).op ⋙ Q
  let G := (presheafToSheaf J AddCommGrpCat.{u}).obj Q'
  let i₁ : (abSheafToSet S).obj (E₁.inv.obj G) ≅
      E₂.inv.obj (E₂.obj ((abSheafToSet S).obj (E₁.inv.obj G))) :=
    E₂.asEquivalence.unitIso.app _
  let i₂ : E₂.obj ((abSheafToSet S).obj (E₁.inv.obj G)) ≅
      (sheafCompose J (forget AddCommGrpCat.{u})).obj G :=
    show (sheafCompose J (forget AddCommGrpCat.{u})).obj (E₁.obj (E₁.inv.obj G)) ≅
        (sheafCompose J (forget AddCommGrpCat.{u})).obj G from
      (sheafCompose J (forget AddCommGrpCat.{u})).mapIso (E₁.asEquivalence.counitIso.app G)
  let i₃ : (sheafCompose J (forget AddCommGrpCat.{u})).obj G ≅
      (presheafToSheaf J (Type u)).obj (Q' ⋙ forget AddCommGrpCat.{u}) :=
    ((sheafComposeNatIso J (forget AddCommGrpCat.{u})
      (sheafificationAdjunction J _) (sheafificationAdjunction J _)).app Q').symm
  i₁ ≪≫ E₂.inv.mapIso (i₂ ≪≫ i₃)

/-- Each group to its abelianization, on the underlying sets of a presheaf of groups. -/
def abelianizeForget (P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) :
    P ⋙ forget GrpCat.{u} ⟶
      (P ⋙ GrpCat.abelianize ⋙ CommGrpCat.toAddCommGrp) ⋙ forget AddCommGrpCat.{u} where
  app V := TypeCat.ofHom fun g ↦ Additive.ofMul (Group.Abelianization.of g)
  naturality _ _ f := by
    ext g
    rfl

/-- The underlying sheaf of sets of a presheaf of groups to the underlying sheaf of sets of the sheaf
of its abelianizations. -/
def setSheafifyToAb (P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) :
    setSheafify (P ⋙ forget GrpCat.{u}) ⟶ (abSheafToSet S).obj (abSheafify P) :=
  (nisSheafify S (Type u)).map (abelianizeForget P) ≫ (abSheafifyToSetIso _).inv

namespace MotSpaceFtOn

/-- `π_{n+1+w,w}(X)` to its abelianization, on the sheaves of sets. -/
def motivicPiSetToAb (X : MotSpaceFtOn S) (n w : ℕ) :
    motivicPiSet X (n + 1) w ⟶ (abSheafToSet S).obj (motivicPiAb X n w) :=
  (nisSheafify S (Type u)).map (motivicPiPresheafForgetIso X n w).inv ≫
    setSheafifyToAb (motivicPiPresheaf X n w)

end MotSpaceFtOn

open MotSpaceFtOn

variable (S) in
/-- **The stabilization on the sheaves of sets** `π_{n+b,b}(S^{d+q,q}) ⟶ π_{s,w}(𝟙)`, for every
`n ≥ 0`, `s - w = n - d` and `w = b - q`, into the underlying sheaf of sets. For `n = 0` the
simplicial suspension on the sets first; then `motivicStabilization` on the underlying sets. -/
def motivicStabilizationSet (d q : ℕ) : ∀ (n b : ℕ) (s w : ℤ) (_ : (n : ℤ) - d = s - w)
    (_ : (b : ℤ) - q = w),
    motivicPiSet (motSphereFt S d q) n b ⟶ (abSheafToSet S).obj (motivicStablePi S s w)
  | 0, b, s, w, hs, hw =>
      sphereCircleSuspensionSetZero S d q b ≫ motivicPiSetToAb _ 0 b ≫
        (abSheafToSet S).map
          (motivicStabilization S (d + 1) q 0 b s w (by push_cast at hs ⊢; omega) hw)
  | n + 1, b, s, w, hs, hw =>
      motivicPiSetToAb _ n b ≫
        (abSheafToSet S).map
          (motivicStabilization S d q n b s w (by push_cast at hs ⊢; omega) hw)

variable (S) in
/-- The stabilization on the sheaves of sets, on the sections over the base `S`. -/
def motivicStabilizationSetSections (d q n b : ℕ) (s w : ℤ) (hs : (n : ℤ) - d = s - w)
    (hw : (b : ℤ) - q = w) :
    (motivicPiSet (motSphereFt S d q) n b).obj.obj (op (smBase S)) →
      (motivicStablePi S s w).obj.obj (op (smBase S)) :=
  (motivicStabilizationSet S d q n b s w hs hw).hom.app (op (smBase S))

end AtlasOfSpheres
