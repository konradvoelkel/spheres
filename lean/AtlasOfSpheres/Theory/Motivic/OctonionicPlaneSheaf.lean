import AtlasOfSpheres.Theory.Motivic.GmSheaf
import AtlasOfSpheres.Theory.Motivic.OctonionicPlaneQuotient

/-!
# The split octonionic plane is the Nisnevich sheaf quotient of `F₄` by the stabilizer of a point

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.
## Main definitions and results

* `ftNisnevichTopology S`: the Nisnevich topology on `SmFtSite S`; its covering sieves are those
  with `NisCover` (`mem_ftNisnevichTopology_iff`).
* `isSheaf_op2Pts`: the points of the plane are a Nisnevich sheaf of sets.
* The orbit map `orbitPts S` from the presheaf of cosets is locally injective and locally
  surjective, and *the plane is the sheaf quotient*: every map from the cosets to a Nisnevich sheaf
  factors uniquely through it (`existsUnique_orbitPts`).

`OctonionicPlaneQuotient.lean` shows that Zariski covers are enough for the surjectivity.

## Generality

Every scheme `S`.

## References

None was read for this file.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti
open TauCeti.AlgebraicGeometry.Scheme
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh

noncomputable section

namespace AtlasOfSpheres

variable (S : Scheme.{u})

/-! ## The Nisnevich topology on the schemes of finite type -/

/-- Every smooth `S`-scheme is covered by quasi-compact separated ones. -/
instance : (SmFtSite.toSm S).IsCoverDense (smNisnevichTopology S) where
  is_cover X := by
    obtain ⟨ι, U, f, hf, -⟩ := AffSmSite.exists_cover X
    refine GrothendieckTopology.superset_covering _ ?_ hf
    rintro _ _ ⟨_, a, _, ⟨i⟩, rfl⟩
    exact (Sieve.coverByImage (SmFtSite.toSm S) X).downward_closed
      (Presieve.in_coverByImage (SmFtSite.toSm S) (Y := (AffSmSite.toSmFt S).obj (U i)) (f i)) a

/-- The Nisnevich topology on the smooth, quasi-compact, separated `S`-schemes, induced from
`Sm/S`. -/
def ftNisnevichTopology : GrothendieckTopology (SmFtSite S) :=
  (SmFtSite.toSm S).inducedTopology (smNisnevichTopology S)

variable {S} in
lemma mem_ftNisnevichTopology_iff {V : SmFtSite S} (T : Sieve V) :
    T ∈ ftNisnevichTopology S V ↔ NisCover T := by
  rw [ftNisnevichTopology, Functor.mem_inducedTopology_iff_of_isCoverDense]
  rfl

/-! ## Functions form a sheaf -/

/-- The presheaf of functions on schemes. -/
def funSch : Scheme.{u}ᵒᵖ ⥤ Type u := Scheme.Γ ⋙ CategoryTheory.forget CommRingCat.{u}

lemma isSheaf_funSch : Presieve.IsSheaf nisnevichTopology funSch.{u} := by
  have : funSch.{u}.IsRepresentable := Functor.RepresentableBy.isRepresentable
    (Y := Spec (CommRingCat.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ))))
    { homEquiv := (AffineSpace.toSpecMvPolyIntEquiv PUnit).trans (Equiv.funUnique _ _)
      homEquiv_comp := fun f g ↦ by
        change (f ≫ g).appTop _ = f.appTop (g.appTop _)
        rw [Scheme.Hom.comp_appTop]
        rfl }
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

/-- The presheaf of functions on the site. -/
def funFt : (SmFtSite S)ᵒᵖ ⥤ Type u where
  obj V := Fun V.unop
  map g := TypeCat.ofHom (pull g.unop)
  map_id _ := typ_ext pull_id
  map_comp g h := typ_ext (pull_comp h.unop g.unop)

theorem isSheaf_funFt : Presheaf.IsSheaf (ftNisnevichTopology S) (funFt S) := by
  have h₁ : Presheaf.IsSheaf (nisnevichTopology.over S) ((Over.forget S).op ⋙ funSch) :=
    Functor.op_comp_isSheaf (Over.forget S) (nisnevichTopology.over S) nisnevichTopology
      ⟨funSch, (isSheaf_iff_isSheaf_of_type _ _).2 isSheaf_funSch⟩
  have h₂ := Functor.op_comp_isSheaf (MorphismProperty.Over.forget smoothMorphisms ⊤ S)
    (smNisnevichTopology S) (nisnevichTopology.over S) ⟨_, h₁⟩
  exact Functor.op_comp_isSheaf (SmFtSite.toSm S) ((SmFtSite.toSm S).inducedTopology _)
    (smNisnevichTopology S) ⟨_, h₂⟩

namespace OP2

/-! ## The plane is a sheaf -/

/-- The presheaf of sets of the points of the plane. -/
def op2Pts : Pts S := pointsPre (op2Condition S) ⋙ CategoryTheory.forget Pointed.{u}

theorem isSheaf_op2Pts : Presheaf.IsSheaf (ftNisnevichTopology S) (op2Pts S) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro V T hT
  have hF := (isSheaf_iff_isSheaf_of_type _ _).1 (isSheaf_funFt S) T hT
  -- elements of the Albert algebra that agree on the covering are equal
  have sep {A B : AlbertAlgebra (Fun V)}
      (h : ∀ ⦃W⦄ (g : W ⟶ V), T g → OP2.map (pull g) A = OP2.map (pull g) B) : A = B := by
    refine (crdEquiv (Fun V)).injective (funext fun i ↦ ?_)
    refine hF.isSeparatedFor.ext fun W g hg ↦ ?_
    change pull g _ = pull g _
    rw [← crdEquiv_map, ← crdEquiv_map, h g hg]
  intro x hx
  let y (i) : Presieve.FamilyOfElements (funFt S) T.arrows := fun W g hg ↦
    crdEquiv (Fun W) (x g hg).1 i
  have hy (i) : (y i).Compatible := by
    intro W₁ W₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e
    change pull g₁ (crdEquiv _ (x f₁ h₁).1 i) = pull g₂ (crdEquiv _ (x f₂ h₂).1 i)
    rw [← crdEquiv_map, ← crdEquiv_map]
    exact congrArg (fun A : AlbertAlgebra (Fun Z) ↦ crdEquiv _ A i)
      (congrArg Subtype.val (hx g₁ g₂ h₁ h₂ e))
  choose c hc using fun i ↦ (hF (y i) (hy i)).exists
  let A : AlbertAlgebra (Fun V) := (crdEquiv (Fun V)).symm c
  have cA : crdEquiv (Fun V) A = c := (crdEquiv (Fun V)).apply_symm_apply c
  have hA ⦃W⦄ (g : W ⟶ V) (hg : T g) : OP2.map (pull g) A = (x g hg).1 := by
    refine (crdEquiv (Fun W)).injective (funext fun i ↦ ?_)
    rw [crdEquiv_map, cA]
    exact hc i g hg
  have hr : IsRankOne A := by
    refine (isRankOne_iff_sharp A).2 ⟨?_, sep fun W g hg ↦ ?_⟩
    · refine hF.isSeparatedFor.ext fun W g hg ↦ ?_
      change pull g (A.diag 0 + A.diag 1 + A.diag 2) = pull g 1
      have h := (x g hg).2.trace
      rw [← hA g hg] at h
      rw [map_add, map_add, map_one]
      exact h
    · rw [map_sharp, hA g hg, ((isRankOne_iff_sharp _).1 (x g hg).2).2]
      exact (map_zero (mapL (pull g))).symm
  refine ⟨⟨A, hr⟩, fun W g hg ↦ Subtype.ext (hA g hg), fun B hB ↦ Subtype.ext (sep fun W g hg ↦ ?_)⟩
  exact (congrArg Subtype.val (hB g hg)).trans (hA g hg).symm

/-- The presheaf of sets of the cosets of the stabilizer. -/
def f4QuotPts : Pts S := f4Quot S ⋙ CategoryTheory.forget Pointed.{u}

/-- The orbit map on the presheaves of sets. -/
def orbitPts : f4QuotPts S ⟶ op2Pts S :=
  Functor.whiskerRight (orbitMap S) (CategoryTheory.forget Pointed.{u})

instance : Presheaf.IsLocallyInjective (ftNisnevichTopology S) (orbitPts S) where
  equalizerSieve_mem {V} x y h := by
    obtain ⟨T, hT, k⟩ := (isLocBij_orbitMap S).inj V.unop x y h
    exact GrothendieckTopology.superset_covering _ (fun W g hg ↦ k g hg)
      ((mem_ftNisnevichTopology_iff T).2 hT)

instance : Presheaf.IsLocallySurjective (ftNisnevichTopology S) (orbitPts S) where
  imageSieve_mem {V} y := by
    obtain ⟨T, hT, k⟩ := (isLocBij_orbitMap S).surj V y
    exact GrothendieckTopology.superset_covering _ (fun W g hg ↦ k g hg)
      ((mem_ftNisnevichTopology_iff T).2 hT)

/-- *The plane is the quotient sheaf*: it is a Nisnevich sheaf (`isSheaf_op2Pts`), and every map
from the presheaf of cosets to a Nisnevich sheaf `G` factors uniquely through the orbit map. -/
theorem existsUnique_orbitPts {G : Pts S} (hG : Presheaf.IsSheaf (ftNisnevichTopology S) G)
    (f : f4QuotPts S ⟶ G) : ∃! h : op2Pts S ⟶ G, orbitPts S ≫ h = f := by
  have : (ftNisnevichTopology S).WEqualsLocallyBijective (Type u) :=
    .ofEssentiallySmall.{u} _
  exact ((ftNisnevichTopology S).W_of_isLocallyBijective (orbitPts S) G hG).existsUnique f

end OP2

end AtlasOfSpheres

end
