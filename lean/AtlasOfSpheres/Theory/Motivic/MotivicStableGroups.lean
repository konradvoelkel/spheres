import AtlasOfSpheres.Theory.Motivic.MotivicGroups
import Mathlib.Algebra.Category.Grp.FilteredColimits

/-!
# The stable split groups `SL` and `Sp`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three. For the maps `stab_msl` and
`stab_msp` of the atlases of the split groups (SPEC §13.54).

* `slStableFunctor`, `spStableFunctor`: the functors
  $`R \mapsto \operatorname{SL}(R) = \bigcup_n \operatorname{SL}_n(R)` and
  $`R \mapsto \operatorname{Sp}(R) = \bigcup_n \operatorname{Sp}_{2n}(R)` from commutative rings to
  groups, the colimits along $`A \mapsto 1 \oplus A` (`slStep`, `spStep`).
* `slToStable`, `spToStable`: the inclusions, on the pointed motivic spaces; they are compatible
  with the steps (`slStep_slToStable`, `spStep_spToStable`).

## What is not proved

* That the inclusion $`A \mapsto 1 \oplus A` induces the same map as $`A \mapsto A \oplus 1` on the
  homotopy sheaves. The two differ by a conjugation.
* Any homotopy sheaf of the stable groups, and the stable range.

*Generality.* `grpSpaceMap` is stated for every transformation of group-valued functors on rings.
No source was read for this file.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti Matrix

noncomputable section

namespace AtlasOfSpheres

/-! ## The stable groups -/

section Reindex

variable {l m : Type} [DecidableEq l] [Fintype l] [DecidableEq m] [Fintype m]

/-- Renaming the rows and columns, on $`\operatorname{SL}`. -/
def slReindex (e : l ≃ m) : slFunctor.{u} l ⟶ slFunctor.{u} m where
  app R := GrpCat.ofHom (SpecialLinearGroup.reindex R e).toMonoidHom
  naturality _ _ _ := rfl

/-- $`\operatorname{SL}_l \to \operatorname{SL}_{1+l}`, $`A \mapsto 1 \oplus A`. -/
def slStabHom (l : Type) [DecidableEq l] [Fintype l] :
    slFunctor.{u} l ⟶ slFunctor.{u} (Unit ⊕ l) where
  app R := GrpCat.ofHom (slStab (l := l) (R := R))
  naturality _ _ f := by
    ext A
    exact slStab_map f.hom A

omit [Fintype l] [Fintype m] in
/-- The standard form in renamed coordinates. -/
lemma J_submatrix_sumCongr (R : Type u) [CommRing R] (e : l ≃ m) :
    (J l R).submatrix (e.sumCongr e).symm (e.sumCongr e).symm = J m R := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [J, Matrix.one_apply]

/-- Renaming the hyperbolic pairs of coordinates, on $`\operatorname{Sp}(R)`. -/
def spReindexHom (R : Type u) [CommRing R] (e : l ≃ m) :
    symplecticGroup l R →* symplecticGroup m R where
  toFun A := ⟨A.1.submatrix (e.sumCongr e).symm (e.sumCongr e).symm, by
    rw [SymplecticGroup.mem_iff, ← J_submatrix_sumCongr R e, transpose_submatrix,
      submatrix_mul_equiv, submatrix_mul_equiv, SymplecticGroup.mem_iff.1 A.2]⟩
  map_one' := Subtype.ext (submatrix_one_equiv _)
  map_mul' A B := Subtype.ext (submatrix_mul_equiv _ _ _ _ _).symm

/-- Renaming the hyperbolic pairs of coordinates, on $`\operatorname{Sp}`. -/
def spReindex (e : l ≃ m) : spFunctor.{u} l ⟶ spFunctor.{u} m where
  app R := GrpCat.ofHom (spReindexHom R e)
  naturality _ _ _ := rfl

/-- $`\operatorname{Sp}_{2l} \to \operatorname{Sp}_{2+2l}`: the identity on the new hyperbolic
plane. -/
def spStabHom (l : Type) [DecidableEq l] [Fintype l] :
    spFunctor.{u} l ⟶ spFunctor.{u} (Unit ⊕ l) where
  app R := GrpCat.ofHom (spStab (l := l) (R := R))
  naturality _ _ f := by
    ext A
    exact spStab_map f.hom A

end Reindex

/-- The new coordinate is the first one. -/
def unitSumFin (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) :=
  (Equiv.sumComm _ _).trans ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm)

/-- The inclusion $`\operatorname{SL}_n \to \operatorname{SL}_{n+1}`, $`A \mapsto 1 \oplus A`. -/
def slStep (n : ℕ) : slFunctor.{u} (Fin n) ⟶ slFunctor.{u} (Fin (n + 1)) :=
  slStabHom (Fin n) ≫ slReindex (unitSumFin n)

/-- The inclusion $`\operatorname{Sp}_{2n} \to \operatorname{Sp}_{2n+2}`. -/
def spStep (n : ℕ) : spFunctor.{u} (Fin n) ⟶ spFunctor.{u} (Fin (n + 1)) :=
  spStabHom (Fin n) ≫ spReindex (unitSumFin n)

/-- *The stable special linear group*
$`R \mapsto \operatorname{SL}(R) = \bigcup_n \operatorname{SL}_n(R)`. -/
def slStableFunctor : CommRingCat.{u} ⥤ GrpCat.{u} :=
  colimit (Functor.ofSequence slStep.{u})

/-- *The stable symplectic group*
$`R \mapsto \operatorname{Sp}(R) = \bigcup_n \operatorname{Sp}_{2n}(R)`. -/
def spStableFunctor : CommRingCat.{u} ⥤ GrpCat.{u} :=
  colimit (Functor.ofSequence spStep.{u})

/-- A map of group-valued functors on rings, on the pointed motivic spaces. -/
def grpSpaceMap (S : Scheme.{u}) {G H : CommRingCat.{u} ⥤ GrpCat.{u}} (f : G ⟶ H) :
    grpSpace S G ⟶ grpSpace S H :=
  (ringSpace S).map (Functor.whiskerRight f grpToPointed)

/-- The inclusion $`\operatorname{SL}_n \to \operatorname{SL}` of pointed motivic spaces. -/
def slToStable (S : Scheme.{u}) (n : ℕ) :
    grpSpace S (slFunctor (Fin n)) ⟶ grpSpace S slStableFunctor :=
  grpSpaceMap S (colimit.ι (Functor.ofSequence slStep.{u}) n)

/-- The inclusion $`\operatorname{Sp}_{2n} \to \operatorname{Sp}` of pointed motivic spaces. -/
def spToStable (S : Scheme.{u}) (n : ℕ) :
    grpSpace S (spFunctor (Fin n)) ⟶ grpSpace S spStableFunctor :=
  grpSpaceMap S (colimit.ι (Functor.ofSequence spStep.{u}) n)

/-- The inclusions into $`\operatorname{SL}` are compatible with
$`\operatorname{SL}_n \to \operatorname{SL}_{n+1}`. -/
lemma slStep_slToStable (S : Scheme.{u}) (n : ℕ) :
    grpSpaceMap S (slStep n) ≫ slToStable S (n + 1) = slToStable S n := by
  have h := colimit.w (Functor.ofSequence slStep.{u}) (homOfLE (Nat.le_succ n))
  rw [Functor.ofSequence_map_homOfLE_succ] at h
  exact ((ringSpace S).map_comp _ _).symm.trans
    (congrArg (fun f ↦ (ringSpace S).map (Functor.whiskerRight f grpToPointed)) h)

/-- The inclusions into $`\operatorname{Sp}` are compatible with
$`\operatorname{Sp}_{2n} \to \operatorname{Sp}_{2n+2}`. -/
lemma spStep_spToStable (S : Scheme.{u}) (n : ℕ) :
    grpSpaceMap S (spStep n) ≫ spToStable S (n + 1) = spToStable S n := by
  have h := colimit.w (Functor.ofSequence spStep.{u}) (homOfLE (Nat.le_succ n))
  rw [Functor.ofSequence_map_homOfLE_succ] at h
  exact ((ringSpace S).map_comp _ _).symm.trans
    (congrArg (fun f ↦ (ringSpace S).map (Functor.whiskerRight f grpToPointed)) h)

end AtlasOfSpheres
