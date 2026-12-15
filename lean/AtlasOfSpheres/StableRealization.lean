import AtlasOfSpheres.RealizationMaps
import AtlasOfSpheres.StableEval

/-!
# Stable complex realization

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The atlas map `complex_stable` (`complexStable`): the homomorphism `π_{s,w}(𝟙)(ℂ) ⟶ π^s_s` from the
sections over `ℂ` of the stable homotopy sheaf (`motivicStablePi`, the colimit of the sheaves
`π_{s+2M,w+M}(S^{2M,M})` along the `ℙ¹`-suspension) to the classical stable stem.

* A class of `π_{s+2M,w+M}(S^{2M,M})(ℂ)` goes to the class in `π_{s+2M}(S^{2M})` of its map on
  complex points (`sphereVal`), as for the unstable map `complexUnstable`, and then to the stable
  stem.
* **The `ℙ¹`-suspension goes to the twofold suspension** (`sphereVal_suspension`): the simplicial
  suspension and the `𝔾ₘ`-suspension are smash products with a circle on complex points
  (`SphereSuspension.lean`), and these are TauCeti's suspension when the new coordinates of the cube
  and of the sphere come last (`StableEval.lean`, `SmashSuspension.lean`). So the order of the
  coordinates is chosen along the sequence (`cubeOrder`, `sphereOrder`).
* The sections over `ℂ` commute with the colimit of sheaves, and those of the sheaf of a presheaf
  are its value (`BaseSections.lean`), so compatible homomorphisms on the presheaves are a
  homomorphism on the sections of the colimit (`colimSectionsHom`, `colimSectionsHom_ι`).

Because of the order of the coordinates, the map on a term agrees with `complexUnstable` followed by
the stabilization only up to a sign that depends on the degrees; that comparison is not formalized.
Not formalized either: the realization as a functor on `SH(ℂ)`, and that this map is the one it
induces.
-/

open CategoryTheory Limits Opposite TauCeti TauCeti.SchemePointTopology AlgebraicGeometry
open scoped unitInterval

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

/-! ### Homomorphisms from the sections of a colimit of sheaves -/

section Sections

variable (R : CommRingCat.{0}) [HenselianLocalRing R] {A : Type} [AddCommGroup A]
  {P Q : (SmFtSite (Spec R))ᵒᵖ ⥤ GrpCat.{0}}

/-- `abSectionsHom` with values in an additive commutative group. -/
def abSectionsLift (P : (SmFtSite (Spec R))ᵒᵖ ⥤ GrpCat.{0})
    (f : P.obj (op (ftBase R)) →* Multiplicative A) :
    (baseSections R AddCommGrpCat.{0}).obj ((abSheafifyFunctor (Spec R)).obj P) ⟶
      AddCommGrpCat.of A :=
  (abSheafifySectionsIso R).hom.app P ≫
    AddCommGrpCat.ofHom (MonoidHom.toAdditiveLeft (Group.Abelianization.lift f))

lemma abSectionsLift_natural (θ : P ⟶ Q) (f : P.obj (op (ftBase R)) →* Multiplicative A)
    (g : Q.obj (op (ftBase R)) →* Multiplicative A)
    (h : ∀ a, g ((θ.app (op (ftBase R))).hom a) = f a) :
    (baseSections R AddCommGrpCat.{0}).map ((abSheafifyFunctor (Spec R)).map θ) ≫
      abSectionsLift R Q g = abSectionsLift R P f := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((abSheafifySectionsIso R).hom.naturality θ)).trans ((Category.assoc _ _ _).trans ?_))
  refine congrArg ((abSheafifySectionsIso R).hom.app P ≫ ·) ?_
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  exact h a

/-- **Compatible homomorphisms on the presheaves of a sequence are a homomorphism from the sections
over the base of the colimit of their sheaves.** -/
def colimSectionsHom (F : ℕ ⥤ (SmFtSite (Spec R))ᵒᵖ ⥤ GrpCat.{0})
    (f : ∀ n, (F.obj n).obj (op (ftBase R)) →* Multiplicative A)
    (h : ∀ n a, f (n + 1) (((F.map (homOfLE (n.le_add_right 1))).app (op (ftBase R))).hom a) =
      f n a) :
    (baseSections R AddCommGrpCat.{0}).obj (colimit (F ⋙ abSheafifyFunctor (Spec R))) →+ A :=
  ((preservesColimitIso (baseSections R AddCommGrpCat.{0}) (F ⋙ abSheafifyFunctor (Spec R))).hom ≫
    colimit.desc ((F ⋙ abSheafifyFunctor (Spec R)) ⋙ baseSections R AddCommGrpCat.{0})
      { pt := AddCommGrpCat.of A
        ι := NatTrans.ofSequence (G := (Functor.const ℕ).obj (AddCommGrpCat.of A))
          (fun n ↦ abSectionsLift R (F.obj n) (f n)) fun n ↦
            (abSectionsLift_natural R _ (f n) (f (n + 1)) (h n)).trans
              (Category.comp_id _).symm }).hom

/-- The homomorphism on the sections of a term of the sequence. -/
lemma colimSectionsHom_ι (F : ℕ ⥤ (SmFtSite (Spec R))ᵒᵖ ⥤ GrpCat.{0})
    (f : ∀ n, (F.obj n).obj (op (ftBase R)) →* Multiplicative A)
    (h : ∀ n a, f (n + 1) (((F.map (homOfLE (n.le_add_right 1))).app (op (ftBase R))).hom a) =
      f n a) (n : ℕ) (x) :
    colimSectionsHom R F f h (((baseSections R AddCommGrpCat.{0}).map
      (colimit.ι (F ⋙ abSheafifyFunctor (Spec R)) n)).hom x) =
        (abSectionsLift R (F.obj n) (f n)).hom x := by
  have e := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ colimit.desc
    ((F ⋙ abSheafifyFunctor (Spec R)) ⋙ baseSections R AddCommGrpCat.{0}) _)
      (ι_preservesColimitIso_hom (baseSections R AddCommGrpCat.{0})
        (F ⋙ abSheafifyFunctor (Spec R)) n)).trans (colimit.ι_desc
      { pt := AddCommGrpCat.of A
        ι := NatTrans.ofSequence (G := (Functor.const ℕ).obj (AddCommGrpCat.of A))
          (fun n ↦ abSectionsLift R (F.obj n) (f n)) fun n ↦
            (abSectionsLift_natural R _ (f n) (f (n + 1)) (h n)).trans
              (Category.comp_id _).symm } n))
  exact ConcreteCategory.congr_hom e x

end Sections

/-! ### The terms -/

open Realization EqSpace MotSpaceFtOn

section Terms

variable {S : Scheme.{0}} {R : Realization S Unit} {ε c : Bool} {l : R.GmLoop ε} (G : GmSphere l c)
  {U : SmFtSite S} (x : R.T.obj U) (hx : R.actOn U () x = x)

/-- The map of the homotopy presheaf of a motivic sphere, at a fixed point, to the homotopy group of
the sphere, for an order of the coordinates of the cube and of the sphere. -/
def sphereVal (d q n w : ℕ) {i k : ℕ} (cb : Fin (n + 1) ⊕ Fin w ≃ Fin (i + 1))
    (β : Fin q ⊕ Fin d ≃ Fin k) :
    (motivicPiPresheaf (motSphereFt S d q) n w).obj (op U) →* SpherePi k (i + 1) :=
  (cubeVal ε c cb β).comp (spherePi G x hx d q n w)

/-- **The `ℙ¹`-suspension goes to the twofold suspension**, with the new coordinates last. -/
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
  refine (congrArg (fun b ↦ cubeVal ε c _ _ (spherePi G x hx (d + 1) (q + 1) (n + 1) (w + 1) b))
    h).trans ?_
  refine (congrArg _ (spherePi_gmSuspension G x hx (d + 1) q (n + 1) w _)).trans ?_
  refine (cubeVal_sign ε c G (stepIndex 0 1 cb) (stepIndex 1 0 β) _).trans ?_
  refine congrArg (sphereSuspensionHom (k + 1) (i + 1)) ?_
  refine (congrArg _ (spherePi_circleSuspension G x hx d q n w a)).trans ?_
  exact cubeVal_circle ε c cb β _

/-- The order of the coordinates of the cube in the terms of the sequence. -/
def cubeOrder (m w : ℕ) : (n : ℕ) → Fin (m + n + 1) ⊕ Fin (w + n) ≃ Fin (m + w + 2 * n + 1)
  | 0 => finSumFinEquiv.trans (finCongr (by omega))
  | n + 1 => stepIndex 1 0 (stepIndex 0 1 (cubeOrder m w n))

/-- The order of the coordinates of the sphere in the terms of the sequence. -/
def sphereOrder (N : ℕ) : (n : ℕ) → Fin (N + n) ⊕ Fin (N + n) ≃ Fin (2 * N + 2 * n)
  | 0 => finSumFinEquiv.trans (finCongr (by omega))
  | n + 1 => stepIndex 0 1 (stepIndex 1 0 (sphereOrder N n))

lemma stabClassical_suspension {k i : ℕ} [NeZero k] (hk : 2 ≤ k) (hi : 1 ≤ i) (s : ℤ)
    (hs : s = (i : ℤ) + 1 - k) (y : SpherePi k (i + 1)) :
    stabClassical (k + 1) (i + 2) s (Additive.ofMul (sphereSuspensionHom k i y)) =
      stabClassical k (i + 1) s (Additive.ofMul y) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  exact stabClassical_sphereSuspensionHom' k m hk s (by omega) y

/-- The term of the sequence to the stable stem. -/
def stableTerm (N m w : ℕ) (s : ℤ) (n : ℕ) :
    ((stablePiSequence S N m w).obj n).obj (op U) →* Multiplicative (StableStem s) :=
  (AddMonoidHom.toMultiplicativeRight (stabClassical (2 * N + 2 * n) (m + w + 2 * n + 1) s)).comp
    (sphereVal G x hx (N + n) (N + n) (m + n) (w + n) (cubeOrder m w n) (sphereOrder N n))

lemma stableTerm_step (N m w : ℕ) (s : ℤ) (n : ℕ) (hN : 1 ≤ N + n) (hm : 1 ≤ m)
    (hs : s = ((m + w + 1 : ℕ) : ℤ) - (2 * N : ℕ))
    (a : ((stablePiSequence S N m w).obj n).obj (op U)) :
    stableTerm G x hx N m w s (n + 1)
      ((((stablePiSequence S N m w).map (homOfLE (n.le_add_right 1))).app (op U)).hom a) =
        stableTerm G x hx N m w s n a := by
  have e : (stablePiSequence S N m w).map (homOfLE (n.le_add_right 1)) =
    motivicSuspension (sphereStructureMap S (N + n) (N + n)) (m + n) (w + n) :=
      Functor.ofSequence_map_homOfLE_succ _ n
  rw [e]
  have : NeZero (2 * N + 2 * n) := ⟨by omega⟩
  have h := sphereVal_suspension G x hx (N + n) (N + n) (m + n) (w + n) (cubeOrder m w n)
    (sphereOrder N n) a
  refine (congrArg (fun y : SpherePi (2 * N + 2 * n + 1 + 1) (m + w + 2 * n + 1 + 1 + 1) ↦
    stabClassical (2 * N + 2 * n + 1 + 1) (m + w + 2 * n + 1 + 1 + 1) s (Additive.ofMul y))
    h).trans ?_
  refine (stabClassical_suspension (by omega) (by omega) s (by omega) _).trans ?_
  exact stabClassical_suspension (by omega) (by omega) s (by omega) _

/-- The term of the sequence to the stable stem, through the next term, where the sphere has
dimension at least `2`. -/
def stableLeg (N m w : ℕ) (s : ℤ) (n : ℕ) :
    ((stablePiSequence S N m w).obj n).obj (op U) →* Multiplicative (StableStem s) :=
  (stableTerm G x hx N m w s (n + 1)).comp
    (((stablePiSequence S N m w).map (homOfLE (n.le_add_right 1))).app (op U)).hom

lemma stableLeg_step (N m w : ℕ) (s : ℤ) (n : ℕ) (hm : 1 ≤ m)
    (hs : s = ((m + w + 1 : ℕ) : ℤ) - (2 * N : ℕ))
    (a : ((stablePiSequence S N m w).obj n).obj (op U)) :
    stableLeg G x hx N m w s (n + 1)
      ((((stablePiSequence S N m w).map (homOfLE (n.le_add_right 1))).app (op U)).hom a) =
        stableLeg G x hx N m w s n a := by
  refine (MonoidHom.comp_apply _ _ _).trans (Eq.trans ?_ (MonoidHom.comp_apply _ _ _).symm)
  exact stableTerm_step G x hx N m w s (n + 1) (by omega) hm hs
    ((((stablePiSequence S N m w).map (homOfLE (n.le_add_right 1))).app (op U)).hom a)

lemma stableLeg_eq (N m w : ℕ) (s : ℤ) (n : ℕ) (hN : 1 ≤ N + n) (hm : 1 ≤ m)
    (hs : s = ((m + w + 1 : ℕ) : ℤ) - (2 * N : ℕ)) :
    stableLeg (U := U) G x hx N m w s n = stableTerm G x hx N m w s n :=
  MonoidHom.ext (stableTerm_step G x hx N m w s n hN hm hs)

end Terms

lemma stablePi_stem (s w : ℤ) : s = ((stablePiDegree s w + stablePiWeight s w + 1 : ℕ) : ℤ) -
    (2 * stablePiStart s w : ℕ) := by
  have := stablePiDegree_eq s w
  omega

/-- **Stable complex realization** `π_{s,w}(𝟙)(ℂ) ⟶ π^s_s`, the atlas map `complex_stable`. -/
def complexStable (s w : ℤ) :
    (baseSections (.of ℂ) AddCommGrpCat.{0}).obj (motivicStablePi (Spec (.of ℂ)) s w) →+
      StableStem s :=
  colimSectionsHom (.of ℂ) _ (stableLeg complexGmSphere (basePt (.refl ℂ ℂ)) (basePt_fixed _)
    (stablePiStart s w) (stablePiDegree s w) (stablePiWeight s w) s)
    fun n ↦ stableLeg_step _ _ _ _ _ _ _ n (one_le_stablePiDegree s w) (stablePi_stem s w)

/-- On a term of the sequence with a sphere of positive dimension, stable complex realization is the
map on complex points followed by the stabilization. -/
theorem complexStable_ι (s w : ℤ) (n : ℕ) (hn : 1 ≤ stablePiStart s w + n) (x) :
    complexStable s w (((baseSections (.of ℂ) AddCommGrpCat.{0}).map
      (motivicStablePi.ι (Spec (.of ℂ)) s w n)).hom x) =
        (abSectionsLift (.of ℂ) _ (stableTerm complexGmSphere (basePt (.refl ℂ ℂ)) (basePt_fixed _)
          (stablePiStart s w) (stablePiDegree s w) (stablePiWeight s w) s n)).hom x := by
  have h := stableLeg_eq complexGmSphere (basePt (.refl ℂ ℂ)) (basePt_fixed _) (stablePiStart s w)
    (stablePiDegree s w) (stablePiWeight s w) s n hn (one_le_stablePiDegree s w) (stablePi_stem s w)
  refine Eq.trans ?_ (congrArg (fun f ↦ (abSectionsLift (A := StableStem s) (.of ℂ) _ f).hom x) h)
  exact colimSectionsHom_ι (A := StableStem s) (.of ℂ) _ _ (fun n ↦ stableLeg_step _ _ _ _ _ _ _ n
    (one_le_stablePiDegree s w) (stablePi_stem s w)) n x

end AtlasOfSpheres

end
