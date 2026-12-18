import AtlasOfSpheres.Theory.MilnorWitt.MilnorKM
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable

/-!
# The comparison from the sheaf of symbols to `KM`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The sheaf of symbols `KMSymbols k n` (`MilnorSymbols.lean`) is the Nisnevich sheafification of
`U ↦ K^M_n(Γ(U))` on the smooth `k`-schemes with all morphisms; `KM k n` (`MilnorKM.lean`) is
Morel's unramified sheaf on the smooth `k`-schemes with the flat morphisms. This file restricts
the first to the flat morphisms and maps it to the second.

* `extension`: for a locally injective and locally surjective map `f : P ⟶ Q` of presheaves of
  abelian groups on any site and a sheaf `H`, every map `P ⟶ H` factors through `f` by exactly
  one map `Q ⟶ H` (`comp_extension`, `extension_unique`). Mathlib has this through its class
  `WEqualsLocallyBijective`, which needs sheafification on the site; the flat site here is large
  and has none, so it is proved directly.
* On the Nisnevich site of smooth schemes a presheaf maps locally bijectively to its
  sheafification (the instance `WEqualsLocallyBijective`, through the dense subsite of the
  affine smooth schemes, as mathlib does for the small étale site).
* `flatToSm S`, the functor from the flat morphisms to all morphisms, is cocontinuous: a
  Nisnevich covering sieve contains a Nisnevich covering family, whose members are étale.
* `AbSheaf.restrictFlat k : AbSheaf k ⥤ FlatAbSheaf k`, the restriction of a sheaf to the flat
  morphisms (`isSheaf_flatToSm_op_comp`).
* `kmSymbolsToKM k n : (AbSheaf.restrictFlat k).obj (KMSymbols k n) ⟶ KM k n`, **the
  comparison**: the only map of sheaves that sends the class of a symbol of global units to its
  unramified class (`symbolsToRestricted_comp_kmSymbolsToKM`, `kmSymbolsToKM_unique`).
* `SymbolsLocallyBijective k n`, the statement of the Gersten theorem in the form needed (a
  `Prop`; not proved, not assumed), and `isIso_kmSymbolsToKM_iff`: the comparison is an
  isomorphism exactly when it holds.

Not formalized: `SymbolsLocallyBijective` over an infinite field (Kerz 2009); its failure over
`𝔽₂`.
-/

universe u v w

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti
open TauCeti.AlgebraicGeometry.Scheme


noncomputable section

namespace AtlasOfSpheres

/-! ### Extension along a locally bijective map -/

section Extension

variable {C : Type w} [Category.{v} C] (J : GrothendieckTopology C)
  {P Q H : Cᵒᵖ ⥤ AddCommGrpCat.{u}}

/-- The underlying presheaf of sets of a sheaf of abelian groups is a sheaf. -/
theorem isSheaf_forget_of_isSheaf (hH : Presheaf.IsSheaf J H) :
    Presieve.IsSheaf J (H ⋙ forget AddCommGrpCat.{u}) :=
  Presieve.isSheaf_iso _ (Functor.isoWhiskerLeft H AddCommGrpCat.coyonedaObjIsoForget) (hH _)

variable (f : P ⟶ Q) (hH : Presheaf.IsSheaf J H) (ψ : P ⟶ H)

include hH in
/-- A map to a sheaf takes the same value on two sections with the same image under a locally
injective map. -/
theorem app_eq_of_app_eq [Presheaf.IsLocallyInjective J f] {Y : Cᵒᵖ} (a b : P.obj Y)
    (h : f.app Y a = f.app Y b) : ψ.app Y a = ψ.app Y b := by
  have hs := isSheaf_forget_of_isSheaf J hH
  refine (hs _ (Presheaf.equalizerSieve_mem J f a b h)).isSeparatedFor.ext fun Z g hg ↦ ?_
  change H.map g.op (ψ.app Y a) = H.map g.op (ψ.app Y b)
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  exact congrArg _ hg

include hH in
/-- **Extension on sections.** For a locally bijective `f : P ⟶ Q`, a map `ψ` from `P` to a sheaf
`H` and a section `s` of `Q`, there is exactly one section `t` of `H` with `t|_Y = ψ(a)` whenever
`s|_Y = f(a)`. -/
theorem existsUnique_section [Presheaf.IsLocallyInjective J f] [Presheaf.IsLocallySurjective J f]
    {X : C} (s : Q.obj (op X)) :
    ∃! t : H.obj (op X), ∀ ⦃Y : C⦄ (g : Y ⟶ X) (a : P.obj (op Y)),
      f.app _ a = Q.map g.op s → H.map g.op t = ψ.app _ a := by
  have hs := isSheaf_forget_of_isSheaf J hH
  have hSF := hs _ (Presheaf.imageSieve_mem J f s)
  let x : Presieve.FamilyOfElements (H ⋙ forget AddCommGrpCat.{u})
      (Presheaf.imageSieve f s).arrows := fun Y g hg ↦ ψ.app _ hg.choose
  have hx : x.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro Y Z g h hg
    change ψ.app _ _ = H.map h.op (ψ.app _ hg.choose)
    rw [← NatTrans.naturality_apply]
    refine app_eq_of_app_eq J f hH ψ _ _ ?_
    rw [NatTrans.naturality_apply, hg.choose_spec,
      ((Presheaf.imageSieve f s).downward_closed hg h).choose_spec, op_comp, Q.map_comp,
      ConcreteCategory.comp_apply]
  refine ⟨hSF.amalgamate x hx, fun Y g a ha ↦ ?_, fun t' ht' ↦ ?_⟩
  · have hg : (Presheaf.imageSieve f s).arrows g := ⟨a, ha⟩
    refine (hSF.valid_glue hx g hg).trans ?_
    exact app_eq_of_app_eq J f hH ψ _ _ (hg.choose_spec.trans ha.symm)
  · refine hSF.isSeparatedFor.ext fun Y g hg ↦ ?_
    refine (ht' g hg.choose hg.choose_spec).trans (hSF.valid_glue hx g hg).symm

variable [Presheaf.IsLocallyInjective J f] [Presheaf.IsLocallySurjective J f]

/-- The extension on sections. -/
def sectionExtension {X : C} (s : Q.obj (op X)) : H.obj (op X) :=
  (existsUnique_section J f hH ψ s).exists.choose

theorem map_sectionExtension {X Y : C} (s : Q.obj (op X)) (g : Y ⟶ X) (a : P.obj (op Y))
    (ha : f.app _ a = Q.map g.op s) : H.map g.op (sectionExtension J f hH ψ s) = ψ.app _ a :=
  (existsUnique_section J f hH ψ s).exists.choose_spec g a ha

/-- A section of `H` that agrees with `ψ` on a covering sieve of lifts of `s` is the extension. -/
theorem eq_sectionExtension {X : C} (s : Q.obj (op X)) (t : H.obj (op X)) (T : Sieve X)
    (hT : T ∈ J X) (h : ∀ ⦃Y : C⦄ (g : Y ⟶ X), T g → ∃ a : P.obj (op Y),
      f.app _ a = Q.map g.op s ∧ H.map g.op t = ψ.app _ a) :
    t = sectionExtension J f hH ψ s := by
  refine ((isSheaf_forget_of_isSheaf J hH) _ hT).isSeparatedFor.ext fun Y g hg ↦ ?_
  obtain ⟨a, ha, hta⟩ := h g hg
  exact hta.trans (map_sectionExtension J f hH ψ s g a ha).symm

/-- **The extension of a map to a sheaf along a locally bijective map.** -/
def extension : Q ⟶ H where
  app X := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun s ↦ sectionExtension J f hH ψ s)
    fun s s' ↦ by
      refine (eq_sectionExtension J f hH ψ (s + s') _
        (Presheaf.imageSieve f s ⊓ Presheaf.imageSieve f s')
        (J.intersection_covering (Presheaf.imageSieve_mem J f s)
          (Presheaf.imageSieve_mem J f s')) ?_).symm
      rintro Y g ⟨⟨a, ha⟩, a', ha'⟩
      refine ⟨a + a', ?_, ?_⟩
      · rw [map_add, map_add, ha, ha']
      · rw [map_add, map_add, map_sectionExtension J f hH ψ s g a ha,
          map_sectionExtension J f hH ψ s' g a' ha'])
  naturality X Y h := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun s ↦ ?_)
    change sectionExtension J f hH ψ (Q.map h s) = H.map h (sectionExtension J f hH ψ s)
    refine (eq_sectionExtension J f hH ψ _ _ ((Presheaf.imageSieve f s).pullback h.unop)
      (J.pullback_stable _ (Presheaf.imageSieve_mem J f s)) ?_).symm
    rintro Z g ⟨a, ha⟩
    refine ⟨a, ?_, ?_⟩
    · rw [ha, op_comp, Q.map_comp, ConcreteCategory.comp_apply]
      rfl
    · rw [← map_sectionExtension J f hH ψ s (g ≫ h.unop) a ha, op_comp, H.map_comp,
        ConcreteCategory.comp_apply]
      rfl

@[reassoc (attr := simp)]
theorem comp_extension : f ≫ extension J f hH ψ = ψ := by
  ext X a
  have := map_sectionExtension J f hH ψ (f.app X a) (𝟙 X.unop) a (by simp)
  rw [op_id, H.map_id] at this
  exact this

/-- The extension is the only map through which `ψ` factors. -/
theorem extension_unique (φ : Q ⟶ H) (hφ : f ≫ φ = ψ) : φ = extension J f hH ψ := by
  ext X s
  refine eq_sectionExtension J f hH ψ s _ _ (Presheaf.imageSieve_mem J f s) ?_
  rintro Y g ⟨a, ha⟩
  refine ⟨a, ha, ?_⟩
  rw [← NatTrans.naturality_apply, ← ha, ← hφ]
  rfl

end Extension

/-! ### Sheafification on the smooth site is locally bijective -/

section LocallyBijective

variable {S : Scheme.{u}} {A : Type*} [Category.{u} A]
  {FA : A → A → Type*} {CD : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CD X) (CD Y)] [ConcreteCategory.{u} A FA]
  [PreservesLimits (CategoryTheory.forget A)] [HasColimits A] [HasLimits A]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]

instance : (AffSmSite.nisnevichTopology S).WEqualsLocallyBijective A :=
  .ofEssentiallySmall.{u} (AffSmSite.nisnevichTopology S)

/-- On the Nisnevich site of smooth schemes the local isomorphisms are the locally bijective
maps; in particular a presheaf maps locally bijectively to its sheafification. -/
instance : (smNisnevichTopology S).WEqualsLocallyBijective A :=
  .transport _ _ _
    (Functor.IsDenseSubsite.coverPreserving (AffSmSite.nisnevichTopology S) _ (AffSmSite.toSm S))

end LocallyBijective

/-! ### From the flat morphisms to all morphisms -/

section FlatToSm

variable {S : Scheme.{u}}

variable (S) in
/-- The functor from the smooth `S`-schemes with flat morphisms to the smooth `S`-schemes with
all morphisms: the identity on objects. -/
def flatToSm : SmFlat S ⥤ SmSite S where
  obj X := MorphismProperty.Over.mk ⊤ X.hom X.prop
  map f := MorphismProperty.Over.homMk f.left (MorphismProperty.Over.w f)

set_option backward.isDefEq.respectTransparency.types false in
/-- A covering sieve contains a Nisnevich covering family of flat morphisms. -/
theorem exists_covering_family {X : SmSite S} {T : Sieve X}
    (hT : T ∈ smNisnevichTopology S X) :
    ∃ (ι : Type (u + 1)) (V : ι → SmFlat S)
      (π : ∀ i, (flatToSm _).obj (V i) ⟶ X),
      (∀ i, T (π i)) ∧ IsNisnevichCovering fun i ↦ (π i).left := by
  rw [smNisnevichTopology, Functor.mem_restrictedTopology_iff,
    GrothendieckTopology.mem_over_iff, mem_nisnevichTopology_iff] at hT
  obtain ⟨R, hR, hRT⟩ := hT
  obtain ⟨ι, U, g, rfl⟩ := R.exists_eq_ofArrows
  rw [ofArrows_mem_nisnevichPrecoverage_iff] at hR
  change ∀ i, U i ⟶ X.left at g
  have hE : ∀ i, Etale (g i) := hR.etale
  have hX : Smooth X.hom := X.prop
  let V (i : ι) : SmFlat S :=
    MorphismProperty.Over.mk @Flat (g i ≫ X.hom) (inferInstanceAs (Smooth (g i ≫ X.hom)))
  let π (i : ι) : (flatToSm _).obj (V i) ⟶ X := MorphismProperty.Over.homMk (g i) rfl
  refine ⟨ι, V, π, fun i ↦ ?_, hR⟩
  have h := hRT _ _ (Presieve.ofArrows.mk i)
  rw [Sieve.overEquiv_iff] at h
  obtain ⟨Z, h, l, hh, fac⟩ := h
  let l' : (flatToSm _).obj (V i) ⟶ Z := MorphismProperty.Over.homMk l.left (Over.w l)
  have e : π i = l' ≫ h := by
    ext
    exact congrArg (·.left) fac
  rw [e]
  exact T.downward_closed hh l'

/-- **Cover lifting**: a Nisnevich covering sieve of smooth schemes contains a Nisnevich covering
family, whose members are étale, hence flat. -/
instance : (flatToSm S).IsCocontinuous (smFlatNisnevichTopology S) (smNisnevichTopology S) where
  cover_lift {X T} hT := by
    obtain ⟨ι, V, π, hπ, hcov⟩ := exists_covering_family hT
    have (i : ι) : Etale (π i).left := hcov.etale i
    let π' (i : ι) : V i ⟶ X := MorphismProperty.Over.homMk (π i).left
      (MorphismProperty.Over.w (π i)) (inferInstanceAs (Flat (π i).left))
    refine (smFlatNisnevichCoverage S).mem_toGrothendieck_sieves_of_superset
      (R := Presieve.ofArrows V π') ?_ ⟨ι, V, π', rfl, hcov⟩
    rintro _ _ ⟨i⟩
    exact hπ i

/-- The fibre product of the flat site is a pullback of smooth schemes with all morphisms: a
morphism into two members of a Nisnevich covering that agree on the base factors through it. -/
theorem exists_lift_flatToSm_pullbackObj {A B X : SmFlat S} (f : A ⟶ X) (g : B ⟶ X)
    [Etale f.left] {Z : SmSite S} (a : Z ⟶ (flatToSm S).obj A) (b : Z ⟶ (flatToSm S).obj B)
    (h : a ≫ (flatToSm S).map f = b ≫ (flatToSm S).map g) :
    ∃ l : Z ⟶ (flatToSm S).obj (SmFlat.pullbackObj f g),
      l ≫ (flatToSm S).map (SmFlat.pullbackFst f g) = a ∧
        l ≫ (flatToSm S).map (SmFlat.pullbackSnd f g) = b := by
  have h' : a.left ≫ f.left = b.left ≫ g.left := congrArg (·.left) h
  refine ⟨MorphismProperty.Over.homMk (pullback.lift a.left b.left h') ?_, ?_, ?_⟩
  · change pullback.lift a.left b.left h' ≫ pullback.snd f.left g.left ≫ B.hom = Z.hom
    exact (pullback.lift_snd_assoc a.left b.left h' B.hom).trans (MorphismProperty.Over.w b)
  · ext
    exact pullback.lift_fst _ _ _
  · ext
    exact pullback.lift_snd _ _ _

/-- **The restriction of a Nisnevich sheaf on smooth schemes to the flat morphisms is a
sheaf.** -/
theorem isSheaf_flatToSm_op_comp (G : AbSheafOn S) :
    Presheaf.IsSheaf (smFlatNisnevichTopology S) ((flatToSm S).op ⋙ G.obj) := by
  intro E
  rw [smFlatNisnevichTopology, Presieve.isSheaf_coverage]
  rintro X R ⟨ι, U, f, rfl, hf⟩
  have hE : ∀ i, Etale (f i).left := hf.etale
  refine isSheafFor_coyoneda_of_existsUnique _ f (fun x hx ↦ ?_) E
  have hG := (isSheaf_forget_of_isSheaf (smNisnevichTopology S) G.property).isSheafFor
    (Presieve.ofArrows (fun i ↦ (flatToSm S).obj (U i)) fun i ↦ (flatToSm S).map (f i))
    (ofArrows_mem_smNisnevichTopology (fun i ↦ (flatToSm S).map (f i)) hf)
  rw [Presieve.isSheafFor_arrows_iff] at hG
  refine hG x fun i j Z a b h ↦ ?_
  obtain ⟨l, rfl, rfl⟩ := exists_lift_flatToSm_pullbackObj (f i) (f j) a b h
  have := hx i j _ (SmFlat.pullbackFst (f i) (f j)) (SmFlat.pullbackSnd (f i) (f j))
    (SmFlat.pullback_condition (f i) (f j))
  change G.obj.map (l ≫ _).op (x i) = G.obj.map (l ≫ _).op (x j)
  rw [op_comp, G.obj.map_comp, op_comp, G.obj.map_comp, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  exact congrArg _ this

end FlatToSm

/-! ### The comparison from the sheaf of symbols -/

section Comparison

variable (k : Type u) [Field k]

/-- **Restriction to the flat morphisms**: a Nisnevich sheaf on the smooth `k`-schemes with all
morphisms is a Nisnevich sheaf on the smooth `k`-schemes with the flat morphisms. -/
def AbSheaf.restrictFlat : AbSheaf k ⥤ FlatAbSheaf k where
  obj G := ⟨(flatToSm _).op ⋙ G.obj, isSheaf_flatToSm_op_comp G⟩
  map φ := ObjectProperty.homMk (Functor.whiskerLeft (flatToSm _).op φ.hom)

variable (n : ℕ)

/-- The presheaf of symbols on the flat morphisms maps to the restriction of its sheafification
on all morphisms. -/
def symbolsToRestricted :
    (flatToSm (Spec (CommRingCat.of k))).op ⋙ milnorSymbolsPresheaf (Spec (CommRingCat.of k)) n ⟶
      ((AbSheaf.restrictFlat k).obj (KMSymbols k n)).obj :=
  Functor.whiskerLeft (flatToSm _).op
    (toSheafify (smNisnevichTopology _) (milnorSymbolsPresheaf (Spec (CommRingCat.of k)) n))

instance : Presheaf.IsLocallyInjective (smFlatNisnevichTopology (Spec (CommRingCat.of k)))
    (symbolsToRestricted k n) where
  equalizerSieve_mem x y h :=
    (flatToSm (Spec (CommRingCat.of k))).cover_lift (smFlatNisnevichTopology _)
      (smNisnevichTopology _) (Presheaf.equalizerSieve_mem (smNisnevichTopology _)
        (toSheafify (smNisnevichTopology _)
          (milnorSymbolsPresheaf (Spec (CommRingCat.of k)) n)) x y h)

instance : Presheaf.IsLocallySurjective (smFlatNisnevichTopology (Spec (CommRingCat.of k)))
    (symbolsToRestricted k n) where
  imageSieve_mem s :=
    (flatToSm (Spec (CommRingCat.of k))).cover_lift (smFlatNisnevichTopology _)
      (smNisnevichTopology _) (Presheaf.imageSieve_mem (smNisnevichTopology _)
        (toSheafify (smNisnevichTopology _)
          (milnorSymbolsPresheaf (Spec (CommRingCat.of k)) n)) s)

/-- The symbols of global units as unramified classes, on the flat morphisms
(`milnorSymbolsToUnramified`), with `KM` as its target. -/
def symbolsToKM :
    (flatToSm (Spec (CommRingCat.of k))).op ⋙ milnorSymbolsPresheaf (Spec (CommRingCat.of k)) n ⟶
      (KM k n).obj :=
  milnorSymbolsToUnramified k n

/-- **The comparison from the sheaf of symbols to `KM`**, on the smooth `k`-schemes with flat
morphisms: the only map of sheaves that sends the class of a symbol of global units to its
unramified class. -/
def kmSymbolsToKM : (AbSheaf.restrictFlat k).obj (KMSymbols k n) ⟶ KM k n :=
  ObjectProperty.homMk (extension (smFlatNisnevichTopology _) (symbolsToRestricted k n)
    (KM k n).property (symbolsToKM k n))

@[reassoc (attr := simp)]
theorem symbolsToRestricted_comp_kmSymbolsToKM :
    symbolsToRestricted k n ≫ (kmSymbolsToKM k n).hom = symbolsToKM k n :=
  comp_extension _ _ _ _

theorem kmSymbolsToKM_unique (φ : (AbSheaf.restrictFlat k).obj (KMSymbols k n) ⟶ KM k n)
    (hφ : symbolsToRestricted k n ≫ φ.hom = symbolsToKM k n) : φ = kmSymbolsToKM k n :=
  ObjectProperty.hom_ext _ (extension_unique _ _ _ _ _ hφ)

/-- **The statement of the Gersten theorem in the form the comparison needs** (a `Prop`, not
proved and not assumed here): the symbols of global units map locally bijectively to the
unramified classes, for the Nisnevich topology on the smooth `k`-schemes with flat morphisms.
Locally injective: a class of `K^M_n(Γ(U))` that vanishes in the function fields vanishes on a
Nisnevich covering of `U`. Locally surjective: an unramified class is, on a Nisnevich covering,
the class of symbols of units.

Over an infinite field this is the content of Kerz, *The Gersten conjecture for Milnor
K-theory* (Invent. Math. 175, 2009): Theorem 1.3 (for a regular connected semi-local ring `A`
containing a field, with all residue fields infinite, `K^M_n(A) → K^M_n(Frac A)` is injective)
and the exactness of the Gersten complex stated in its introduction. The statements were read,
the proofs not; the passage from the local rings to coverings is not written out. Over `𝔽₂` it
is expected to fail in degree 2 (`MilnorSymbols.lean` has the failure on rings). -/
def SymbolsLocallyBijective : Prop :=
  Presheaf.IsLocallyInjective (smFlatNisnevichTopology (Spec (CommRingCat.of k)))
      (symbolsToKM k n) ∧
    Presheaf.IsLocallySurjective (smFlatNisnevichTopology (Spec (CommRingCat.of k)))
      (symbolsToKM k n)

/-- **The comparison is an isomorphism exactly when the symbols map locally bijectively to the
unramified classes.** -/
theorem isIso_kmSymbolsToKM_iff : IsIso (kmSymbolsToKM k n) ↔ SymbolsLocallyBijective k n := by
  constructor
  · intro h
    have : IsIso (kmSymbolsToKM k n).hom :=
      (inferInstance : IsIso ((sheafToPresheaf _ _).map (kmSymbolsToKM k n)))
    rw [SymbolsLocallyBijective, ← symbolsToRestricted_comp_kmSymbolsToKM]
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨h₁, h₂⟩
    let J := smFlatNisnevichTopology (Spec (CommRingCat.of k))
    let inv : (KM k n).obj ⟶ ((AbSheaf.restrictFlat k).obj (KMSymbols k n)).obj :=
      extension J (symbolsToKM k n) ((AbSheaf.restrictFlat k).obj (KMSymbols k n)).property
        (symbolsToRestricted k n)
    have hR := ((AbSheaf.restrictFlat k).obj (KMSymbols k n)).property
    have h₃ : (kmSymbolsToKM k n).hom ≫ inv = 𝟙 _ :=
      (extension_unique J (symbolsToRestricted k n) hR (symbolsToRestricted k n) _
        (by simp [inv])).trans
        (extension_unique J (symbolsToRestricted k n) hR (symbolsToRestricted k n) _
          (by simp)).symm
    have h₄ : inv ≫ (kmSymbolsToKM k n).hom = 𝟙 _ :=
      (extension_unique J (symbolsToKM k n) (KM k n).property (symbolsToKM k n) _
        (by simp [inv])).trans
        (extension_unique J (symbolsToKM k n) (KM k n).property (symbolsToKM k n) _
          (by simp)).symm
    exact ⟨ObjectProperty.homMk inv, ObjectProperty.hom_ext _ h₃, ObjectProperty.hom_ext _ h₄⟩

end Comparison

end AtlasOfSpheres
