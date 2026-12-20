import AtlasOfSpheres.Theory.MilnorWitt.CodimOnePoints
import AtlasOfSpheres.Theory.Motivic.SmoothNisnevich
import TauCeti.AlgebraicGeometry.Sites.Nisnevich.Basic
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Sites.Coverage

/-!
# The smooth schemes with flat morphisms as a Nisnevich site

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The site of Morel's Proposition 1.8 (*`𝔸¹`-algebraic topology over a field*, §1.1): the smooth
schemes over `S` with the flat `S`-morphisms. This category contains Morel's, the smooth schemes
with the smooth morphisms; it does not contain the closed immersions.

* `SmFlat S`, the category; over a field its morphisms keep the points of codimension at most one
  (`SmFlat.keepsCodimLEOnePoints`).
* `smFlatNisnevichCoverage S`, `smFlatNisnevichTopology S`: the coverage on `SmFlat S` of the
  families whose underlying morphisms form a Nisnevich covering (TauCeti's `IsNisnevichCovering`),
  and its topology. It is a coverage because the fibre product of a member with a flat morphism is
  smooth over `S` with flat projections (`SmFlat.pullbackObj`, `SmFlat.pullbackFst`,
  `SmFlat.pullbackSnd`), and Nisnevich coverings are stable under base change (TauCeti). The
  forgetful functor to `Sm/S` with all morphisms is not locally full, so this topology is defined
  here and not restricted from there.
* `isSheafFor_coyoneda_of_existsUnique`: a presheaf of abelian groups satisfies the sheaf condition
  for a family if compatible families of elements glue uniquely (the category is large, so
  mathlib's criterion by the forgetful functor does not apply).
* `FlatAbSheaf k`: the Nisnevich sheaves of abelian groups on this site over a field;
  `FlatAbSheaf.sections`, the sections over `Spec k`; `FlatAbSheaf.zero`.

The sheaves on it are in `UnramifiedSheaf.lean`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti
open TauCeti.AlgebraicGeometry.Scheme


noncomputable section

namespace AtlasOfSpheres

/-! ### The category -/

/-- Flat morphisms of schemes, as a `MorphismProperty` (see `smoothMorphisms` for why not
`@Flat`). -/
abbrev flatMorphisms : MorphismProperty Scheme.{u} := @Flat

/-- The smooth schemes over `S` with the flat morphisms over `S` between them. It contains the
smooth schemes with the smooth morphisms, the category of Morel's Proposition 1.8. -/
abbrev SmFlat (S : Scheme.{u}) : Type (u + 1) :=
  MorphismProperty.Over smoothMorphisms flatMorphisms S

instance (S : Scheme.{u}) : Category.{u} (SmFlat S) := inferInstance

/-- The forgetful functor from the smooth `S`-schemes with flat morphisms to schemes. -/
abbrev SmFlat.toScheme (S : Scheme.{u}) : SmFlat S ⥤ Scheme.{u} :=
  MorphismProperty.Over.forget smoothMorphisms flatMorphisms S ⋙ Over.forget S

theorem SmFlat.keepsCodimLEOnePoints (k : Type u) [Field k]
    {X Y : SmFlat (Spec (CommRingCat.of k))} (f : X ⟶ Y) :
    KeepsCodimLEOnePoints f.left :=
  have : Flat f.left := f.prop_hom_left
  have : Smooth Y.hom := Y.prop
  keepsCodimLEOnePoints_of_flat_of_smooth f.left Y.hom

/-! ### The sheaf condition of a presheaf of abelian groups, on elements -/

/-- A presheaf of abelian groups satisfies the sheaf condition for a family of morphisms if
compatible families of elements glue uniquely. -/
theorem isSheafFor_coyoneda_of_existsUnique {C : Type*} [Category C]
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) {X : C} {ι : Type*} {U : ι → C} (π : ∀ i, U i ⟶ X)
    (h : ∀ x : ∀ i, P.obj (op (U i)),
      (∀ i j (Z : C) (gi : Z ⟶ U i) (gj : Z ⟶ U j), gi ≫ π i = gj ≫ π j →
        P.map gi.op (x i) = P.map gj.op (x j)) →
      ∃! t : P.obj (op X), ∀ i, P.map (π i).op t = x i)
    (E : AddCommGrpCat.{u}) :
    (Presieve.ofArrows U π).IsSheafFor (P ⋙ coyoneda.obj (op E)) := by
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  let y : ∀ i, E ⟶ P.obj (op (U i)) := x
  have key : ∀ e : E, ∃! t : P.obj (op X), ∀ i, P.map (π i).op t = y i e := fun e ↦
    h (fun i ↦ y i e) fun i j Z gi gj w ↦ ConcreteCategory.congr_hom
      (show y i ≫ P.map gi.op = y j ≫ P.map gj.op from hx i j Z gi gj w) e
  choose t ht huniq using key
  let T : E ⟶ P.obj (op X) := AddCommGrpCat.ofHom
    { toFun := t
      map_zero' := (huniq 0 0 fun i ↦ by rw [map_zero, map_zero]).symm
      map_add' := fun a b ↦
        (huniq (a + b) (t a + t b) fun i ↦ by rw [map_add, ht a i, ht b i, map_add]).symm }
  refine ⟨T, fun i ↦ ?_, fun T' hT' ↦ ?_⟩
  · change T ≫ P.map (π i).op = y i
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun e ↦ ht e i)
  · let T'' : E ⟶ P.obj (op X) := T'
    change T'' = T
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun e ↦ huniq e (T'' e) fun i ↦
      ConcreteCategory.congr_hom (show T'' ≫ P.map (π i).op = y i from hT' i) e)

/-! ### The Nisnevich topology on smooth schemes with flat morphisms -/

section Topology

variable {S : Scheme.{u}}

/-- The fibre product in `SmFlat S` along a morphism that is étale on the underlying schemes. -/
def SmFlat.pullbackObj {A B X : SmFlat S} (f : A ⟶ X) (g : B ⟶ X) [Etale f.left] : SmFlat S :=
  MorphismProperty.Over.mk flatMorphisms (pullback.snd f.left g.left ≫ B.hom)
    (have : Smooth B.hom := B.prop
     inferInstanceAs (Smooth (pullback.snd f.left g.left ≫ B.hom)))

/-- The first projection of the fibre product, a base change of the flat `g`. -/
def SmFlat.pullbackFst {A B X : SmFlat S} (f : A ⟶ X) (g : B ⟶ X) [Etale f.left] :
    SmFlat.pullbackObj f g ⟶ A :=
  MorphismProperty.Over.homMk (pullback.fst f.left g.left)
    (by
      change pullback.fst f.left g.left ≫ A.hom = pullback.snd f.left g.left ≫ B.hom
      rw [← MorphismProperty.Over.w f, ← MorphismProperty.Over.w g, pullback.condition_assoc])
    (have : Flat g.left := g.prop_hom_left
     inferInstanceAs (Flat (pullback.fst f.left g.left)))

/-- The second projection of the fibre product, a base change of the étale `f`. -/
def SmFlat.pullbackSnd {A B X : SmFlat S} (f : A ⟶ X) (g : B ⟶ X) [Etale f.left] :
    SmFlat.pullbackObj f g ⟶ B :=
  MorphismProperty.Over.homMk (pullback.snd f.left g.left) rfl
    (inferInstanceAs (Flat (pullback.snd f.left g.left)))

theorem SmFlat.pullback_condition {A B X : SmFlat S} (f : A ⟶ X) (g : B ⟶ X) [Etale f.left] :
    SmFlat.pullbackFst f g ≫ f = SmFlat.pullbackSnd f g ≫ g := by
  ext
  exact pullback.condition

variable (S) in
/-- **The Nisnevich coverage on the smooth `S`-schemes with flat morphisms**: the families whose
underlying morphisms of schemes form a Nisnevich covering. Its members are étale, hence flat, and
the base change of a covering along a flat morphism is a covering. -/
def smFlatNisnevichCoverage : Coverage (SmFlat S) where
  coverings X := {R | ∃ (ι : Type (u + 1)) (U : ι → SmFlat S) (f : ∀ i, U i ⟶ X),
    R = Presieve.ofArrows U f ∧ IsNisnevichCovering fun i ↦ (f i).left}
  pullback := by
    rintro X Y g R ⟨ι, U, f, rfl, hf⟩
    have hE : ∀ i, Etale (f i).left := hf.etale
    refine ⟨Presieve.ofArrows (fun i ↦ SmFlat.pullbackObj (f i) g)
      (fun i ↦ SmFlat.pullbackSnd (f i) g), ⟨ι, _, _, rfl, ?_⟩, ?_⟩
    · exact hf.of_isPullback g.left (fun i ↦ pullback.snd (f i).left g.left)
        (fun i ↦ pullback.fst (f i).left g.left)
        fun i ↦ (IsPullback.of_hasPullback (f i).left g.left).flip
    · rintro Z _ ⟨i⟩
      exact ⟨U i, SmFlat.pullbackFst (f i) g, f i, Presieve.ofArrows.mk i,
        SmFlat.pullback_condition (f i) g⟩

variable (S) in
/-- The Nisnevich topology on the smooth `S`-schemes with flat morphisms. -/
def smFlatNisnevichTopology : GrothendieckTopology (SmFlat S) :=
  (smFlatNisnevichCoverage S).toGrothendieck

end Topology

/-- A smooth scheme over a field has regular local rings (TauCeti). -/
theorem isRegularLocalRing_stalk_of_smooth_field {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of k)) [Smooth p] (y : Y) :
    IsRegularLocalRing (Y.presheaf.stalk y) :=
  TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth p y

/-! ### Sheaves on the smooth schemes with flat morphisms -/

/-- Nisnevich sheaves of abelian groups on the smooth `k`-schemes with the flat morphisms. -/
abbrev FlatAbSheaf (k : Type u) [Field k] : Type (u + 1) :=
  Sheaf (smFlatNisnevichTopology (Spec (CommRingCat.of k))) AddCommGrpCat.{u}

/-- The base scheme as a smooth scheme over itself. -/
def smFlatBase (S : Scheme.{u}) : SmFlat S :=
  MorphismProperty.Over.mk flatMorphisms (𝟙 S) (inferInstanceAs (Smooth (𝟙 S)))

namespace FlatAbSheaf

variable {k : Type u} [Field k]

/-- The sections over `Spec k`. -/
def sections (F : FlatAbSheaf k) : Type u := F.obj.obj (op (smFlatBase _))

/-- The group structure on the sections over `Spec k`. -/
instance sectionsGroup (F : FlatAbSheaf k) : AddCommGroup F.sections :=
  inferInstanceAs (AddCommGroup (F.obj.obj (op (smFlatBase _))))

variable (k) in
/-- The zero sheaf. -/
def zero : FlatAbSheaf k :=
  ⟨(Functor.const _).obj (AddCommGrpCat.of PUnit.{u + 1}),
    Presheaf.isSheaf_of_isTerminal _ (AddCommGrpCat.isZero_of_subsingleton _).isTerminal⟩

instance : Unique (zero k).sections := inferInstanceAs (Unique PUnit.{u + 1})

end FlatAbSheaf

/-! ### The spectrum of a field -/

section Spec

variable (k : Type u) [Field k]

instance : Subsingleton (Spec (CommRingCat.of k)) :=
  inferInstanceAs (Subsingleton (PrimeSpectrum k))

/-- The function field of `Spec k` is `k`. -/
def functionFieldSpecEquiv : k ≃+* (Spec (CommRingCat.of k)).functionField :=
  (IsLocalization.atUnits (CommRingCat.of k) (nonZeroDivisors (CommRingCat.of k))
    (S := (Spec (CommRingCat.of k)).functionField) fun _ hx ↦
      (isUnit_iff_ne_zero (G₀ := k)).2 (nonZeroDivisors.ne_zero hx)).toRingEquiv

end Spec

end AtlasOfSpheres

end
