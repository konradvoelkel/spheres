import AtlasOfSpheres.Theory.Motivic.MotivicStable
import TauCeti.AlgebraicGeometry.Sites.Nisnevich.Henselian
import Mathlib.CategoryTheory.Sites.LocalSite

/-!
# The sections over the base of a Nisnevich sheafification

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For a field `k` (more generally a henselian local ring), every Nisnevich covering of `Spec k` has a
section, so the smooth `k`-schemes with the Nisnevich topology are a local site in mathlib's sense
(`GrothendieckTopology.IsLocalSite`). Consequences used for the realization maps of the atlas:

* `abSheafifySectionsIso`: the sections over `Spec k` of the sheaf `abSheafify P` are the
  abelianization of `P(Spec k)`, naturally in `P`.
* `grpSheafifySectionsIso`: the sections over `Spec k` of `grpSheafify P` are `P(Spec k)`.
* `baseSections` preserves colimits: the sections over `Spec k` of a colimit of sheaves are the
  colimit of the sections.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry.Scheme


noncomputable section

namespace AtlasOfSpheres

section Covering

variable {R : CommRingCat.{u}} [HenselianLocalRing R]

/-- A Nisnevich covering of the spectrum of a henselian local ring has a section. -/
theorem exists_section_of_isNisnevichCovering {ι : Type*} {U : ι → Scheme.{u}}
    {f : ∀ i, U i ⟶ Spec R} (hf : IsNisnevichCovering f) :
    ∃ i, ∃ g : Spec R ⟶ U i, g ≫ f i = 𝟙 _ := by
  obtain ⟨i, x, hx, hi⟩ := hf.exists_isIso (IsLocalRing.closedPoint R)
  have : IsIso ((f i).residueFieldMap x) := hi
  have : Etale (f i) := hf.etale i
  let φ := ((Spec R).presheaf.stalkCongr (.of_eq hx)).hom ≫ (stalkClosedPointIso R).hom
  have hφ : Spec.map φ ≫ (Spec R).fromSpecStalk (f i x) = 𝟙 _ := by
    have h : Spec.map ((Spec R).presheaf.stalkCongr (.of_eq hx)).hom ≫
        (Spec R).fromSpecStalk (f i x) = (Spec R).fromSpecStalk (IsLocalRing.closedPoint R) :=
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk (specializes_of_eq hx.symm)
    rw [Spec.map_comp_assoc, h, ← Spec_stalkClosedPointIso, ← Spec.map_comp, Iso.inv_hom_id,
      Spec.map_id]
  obtain ⟨g, hg⟩ := (f i).exists_lift_of_isIso_residueFieldMap x φ
  exact ⟨i, g, hg.trans hφ⟩

-- Without this option `rw [Sieve.overEquiv_iff]` below finds no instance of the pattern: the
-- sieve `Sieve.overEquiv` of the forgetful functor's object is matched only by unfolding a type.
set_option backward.isDefEq.respectTransparency.types false in
/-- The only Nisnevich covering sieve of `Spec R` in `Sm/R` is the maximal one. -/
theorem eq_top_of_mem_smNisnevichTopology {T : Sieve (smBase (Spec R))}
    (hT : T ∈ smNisnevichTopology (Spec R) (smBase (Spec R))) : T = ⊤ := by
  rw [smNisnevichTopology, Functor.mem_restrictedTopology_iff,
    GrothendieckTopology.mem_over_iff, mem_nisnevichTopology_iff] at hT
  obtain ⟨P, hP, hPT⟩ := hT
  obtain ⟨ι, U, g, rfl⟩ := P.exists_eq_ofArrows
  rw [ofArrows_mem_nisnevichPrecoverage_iff] at hP
  change ∀ i, U i ⟶ Spec R at g
  obtain ⟨i, s, hs⟩ := exists_section_of_isNisnevichCovering hP
  have := hPT _ _ (Presieve.ofArrows.mk i)
  rw [Sieve.overEquiv_iff] at this
  obtain ⟨Z, h, l, hh, fac⟩ := this
  have fac' : g i = l.left ≫ h.left := congrArg (·.left) fac
  let l' : smBase (Spec R) ⟶ Z := MorphismProperty.Over.homMk (s ≫ l.left) (by
    have h1 : l.left ≫ Z.hom = g i ≫ 𝟙 _ := Over.w l
    have : (s ≫ l.left) ≫ Z.hom = 𝟙 _ := by
      rw [Category.assoc, h1, Category.comp_id, hs]
    exact this)
  refine Sieve.id_mem_iff_eq_top.mp ?_
  have e : 𝟙 _ = l' ≫ h := by
    ext
    change 𝟙 (Spec R) = (s ≫ l.left) ≫ h.left
    rw [Category.assoc, ← fac']
    exact hs.symm
  rw [e]
  exact T.downward_closed hh l'

end Covering

variable {S : Scheme.{u}}

variable (S) in
/-- `S` is the terminal object of `Sm/S`. -/
def isTerminalSmBase : IsTerminal (smBase S) :=
  IsTerminal.ofUniqueHom (fun U ↦ MorphismProperty.Over.homMk U.hom (Category.comp_id _))
    fun U m ↦ MorphismProperty.Over.Hom.ext
      ((Category.comp_id _).symm.trans (MorphismProperty.Over.w m))

/-- `Spec R`, as an affine smooth scheme over itself. -/
def affBase (R : CommRingCat.{u}) : AffSmSite (Spec R) :=
  Scheme.affineOverMk (𝟙 (Spec R)) (inferInstanceAs (Smooth (𝟙 (Spec R))))

/-- `Spec R`, as a smooth scheme of finite type over itself. -/
def ftBase (R : CommRingCat.{u}) : SmFtSite (Spec R) :=
  (AffSmSite.toSmFt (Spec R)).obj (affBase R)

/-- The terminal object of the affine smooth schemes. -/
def isTerminalAffBase (R : CommRingCat.{u}) : IsTerminal (affBase R) :=
  IsTerminal.isTerminalOfObj (AffSmSite.toSm (Spec R)) _ (isTerminalSmBase (Spec R))

section Local

variable {C : Type*} [Category C] {J : GrothendieckTopology C}

/-- A terminal object whose only covering sieve is the maximal one makes a site local. -/
theorem isLocalSite_of_isTerminal {T : C} (hT : IsTerminal T) (h : ∀ P ∈ J T, P = ⊤) :
    J.IsLocalSite where
  __ : HasTerminal C := hT.hasTerminal
  eq_top_of_mem P hP := by
    have := hT.hasTerminal
    let e := hT.uniqueUpToIso terminalIsTerminal
    have hm := (P.mem_iff_pullback_eq_top e.hom).mpr (h _ (J.pullback_stable e.hom hP))
    exact Sieve.id_mem_iff_eq_top.mp (by simpa using P.downward_closed hm e.inv)

end Local

section

variable (R : CommRingCat.{u}) [HenselianLocalRing R]

instance isLocalSite_smNisnevichTopology : (smNisnevichTopology (Spec R)).IsLocalSite :=
  isLocalSite_of_isTerminal (isTerminalSmBase _) fun _ ↦ eq_top_of_mem_smNisnevichTopology

instance isLocalSite_affNisnevichTopology : (AffSmSite.nisnevichTopology (Spec R)).IsLocalSite :=
  isLocalSite_of_isTerminal (isTerminalAffBase R) fun P hP ↦ by
    rw [← Functor.IsDenseSubsite.functorPushforward_mem_iff
      (K := smNisnevichTopology (Spec R)) (G := AffSmSite.toSm (Spec R))] at hP
    have h : P.functorPushforward (AffSmSite.toSm (Spec R)) = ⊤ :=
      eq_top_of_mem_smNisnevichTopology (R := R) hP
    refine Sieve.id_mem_iff_eq_top.mp ?_
    have h1 : P.functorPushforward (AffSmSite.toSm (Spec R)) (𝟙 _) := by rw [h]; trivial
    rw [← CategoryTheory.Functor.map_id] at h1
    exact (Sieve.mem_functorPushforward_iff_of_full_of_faithful _ _ _).1 h1

end

/-! ### Sections over the base -/

section Local

variable {C : Type*} [Category.{u} C] {J : GrothendieckTopology C} {A : Type*} [Category.{u} A]

/-- On a local site, sheafification does not change the value at a terminal object. -/
theorem isIso_toSheafify_app [J.IsLocalSite] [HasWeakSheafify J A] [HasColimitsOfSize.{u, u} A]
    [HasProducts.{u} A] (P : Cᵒᵖ ⥤ A) {T : C} (hT : IsTerminal T) :
    IsIso ((toSheafify J P).app (op T)) := by
  have h : IsIso ((toSheafify J P).app (op (⊤_ C))) := by
    have e := GrothendieckTopology.IsLocalSite.pointPresheafFiberIso_naturality.{u} J
      (toSheafify J P)
    rw [← Iso.inv_comp_eq] at e
    rw [← e]
    infer_instance
  exact (NatTrans.isIso_app_iff_of_iso _ (hT.uniqueUpToIso terminalIsTerminal).op).1 h

end Local

section Sections

variable (R : CommRingCat.{u}) [HenselianLocalRing R]
variable {A : Type*} [Category.{u} A]

variable (A) in
/-- The sections over the base `Spec R`, as a functor on sheaves. -/
def baseSections : Sheaf (smNisnevichTopology (Spec R)) A ⥤ A :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op (smBase (Spec R)))

variable {FA : A → A → Type*} {CD : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CD X) (CD Y)] [ConcreteCategory.{u} A FA]
  [PreservesLimits (CategoryTheory.forget A)] [HasColimits A] [HasLimits A]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]

/-- The sections over the base of a colimit of sheaves are the colimit of the sections: the functor
has a right adjoint, the sheaves `U ↦ ∏_{U(R)} M`. -/
instance : (baseSections R A).IsLeftAdjoint :=
  Functor.isLeftAdjoint_of_iso
    (Sheaf.ΓNatIsoSheafSections (smNisnevichTopology (Spec R)) A (isTerminalSmBase (Spec R)))

/-- The sections over `Spec R` of the sheaf on `Sm/R` of a presheaf `Q` on the affine smooth
schemes are `Q(Spec R)`, naturally in `Q`. -/
def affSheafifySectionsIso :
    presheafToSheaf (AffSmSite.nisnevichTopology (Spec R)) A ⋙
      ((AffSmSite.toSm (Spec R)).sheafPushforwardContinuous A
        (AffSmSite.nisnevichTopology (Spec R)) (smNisnevichTopology (Spec R))).inv ⋙
        baseSections R A ≅ (evaluation _ _).obj (op (affBase R)) :=
  (Functor.isoWhiskerLeft (presheafToSheaf (AffSmSite.nisnevichTopology (Spec R)) A)
    (Functor.isoWhiskerRight ((AffSmSite.toSm (Spec R)).sheafPushforwardContinuous A
        (AffSmSite.nisnevichTopology (Spec R))
        (smNisnevichTopology (Spec R))).asEquivalence.counitIso
      (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op (affBase R))))) ≪≫
  (NatIso.ofComponents (fun Q ↦
    have := isIso_toSheafify_app (J := AffSmSite.nisnevichTopology (Spec R)) Q
      (isTerminalAffBase R)
    asIso ((toSheafify (AffSmSite.nisnevichTopology (Spec R)) Q).app (op (affBase R))))
    fun f ↦ NatTrans.congr_app (toSheafify_naturality (AffSmSite.nisnevichTopology (Spec R)) f)
      _).symm

/-- **The sections over `Spec R` of `abSheafify P` are the abelianization of `P(Spec R)`**,
naturally in `P`. -/
def abSheafifySectionsIso : abSheafifyFunctor (Spec R) ⋙ baseSections R AddCommGrpCat.{u} ≅
    (evaluation _ _).obj (op (ftBase R)) ⋙ GrpCat.abelianize ⋙ CommGrpCat.toAddCommGrp :=
  Functor.isoWhiskerLeft ((Functor.whiskeringLeft _ _ _).obj (AffSmSite.toSmFt (Spec R)).op ⋙
    (Functor.whiskeringRight _ _ _).obj (GrpCat.abelianize ⋙ CommGrpCat.toAddCommGrp))
    (affSheafifySectionsIso R (A := AddCommGrpCat.{u}))

/-- **The sections over `Spec R` of `grpSheafify P` are `P(Spec R)`.** -/
def grpSheafifySectionsIso (P : (SmFtSite (Spec R))ᵒᵖ ⥤ GrpCat.{u}) :
    (baseSections R AddGrpCat.{u}).obj (grpSheafify P) ≅
      GrpCat.toAddGrp.obj (P.obj (op (ftBase R))) :=
  (affSheafifySectionsIso R (A := AddGrpCat.{u})).app
    ((AffSmSite.toSmFt (Spec R)).op ⋙ P ⋙ GrpCat.toAddGrp)

end Sections

end AtlasOfSpheres
