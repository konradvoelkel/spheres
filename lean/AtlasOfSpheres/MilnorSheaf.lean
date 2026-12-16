import AtlasOfSpheres.MilnorNisnevich
import Mathlib.CategoryTheory.Sites.Coverage

/-!
# The unramified Milnor K-sheaf on smooth schemes with flat morphisms

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Morel's Proposition 1.8 (*`𝔸¹`-algebraic topology over a field*, §1.1) for Milnor K-theory:
`unramifiedMilnorPresheaf k n` of `MilnorSections.lean` is a sheaf for the Nisnevich topology on
the smooth `k`-schemes with the flat `k`-morphisms (`isSheaf_unramifiedMilnorPresheaf`,
`unramifiedMilnorSheaf`). This category contains Morel's, the smooth schemes with the smooth
morphisms; it does not contain the closed immersions, so this is not yet a sheaf on `Sm/k` with all
morphisms. `MilnorKM.lean` defines `KM` by this sheaf; the sheaf on all morphisms, over a perfect
field, is `KMSm` of `SmKTheory.lean`.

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
* The sheaf condition is `MilnorNisnevich.lean`: a smooth scheme over a field has regular local
  rings (TauCeti), and compatibility is used on the fibre products only.

The restriction along closed immersions by the specializations (Morel's Lemma 1.12) is not in this
file: its first step, the specialization in codimension one, is `MilnorSpecialization.lean`, and the
sheaf on all morphisms is `KMSm`. Not formalized: that the map from the symbols is an isomorphism on
local rings (Kerz's Gersten theorem).
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti
open TauCeti.AlgebraicGeometry.Scheme

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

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
  MorphismProperty.Over.mk @Flat (pullback.snd f.left g.left ≫ B.hom)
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

/-! ### The sheaf -/

/-- A smooth scheme over a field has regular local rings (TauCeti). -/
theorem isRegularLocalRing_stalk_of_smooth_field {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of k)) [Smooth p] (y : Y) :
    IsRegularLocalRing (Y.presheaf.stalk y) :=
  TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth p y

/-- **Unramified Milnor K-theory is a Nisnevich sheaf on the smooth schemes over a field with the
flat morphisms** (Morel's Proposition 1.8 for Milnor K-theory). -/
theorem isSheaf_unramifiedMilnorPresheaf (k : Type u) [Field k] (n : ℕ) :
    Presheaf.IsSheaf (smFlatNisnevichTopology (Spec (CommRingCat.of k)))
      (unramifiedMilnorPresheaf k n) := by
  intro E
  rw [smFlatNisnevichTopology, Presieve.isSheaf_coverage]
  rintro X R ⟨ι, U, f, rfl, hf⟩
  have hE : ∀ i, Etale (f i).left := hf.etale
  have hX : ∀ x : X.left, IsRegularLocalRing (X.left.presheaf.stalk x) :=
    have : Smooth X.hom := X.prop
    isRegularLocalRing_stalk_of_smooth_field X.hom
  have hU : ∀ i (u : (U i).left), IsRegularLocalRing ((U i).left.presheaf.stalk u) := fun i ↦
    have : Smooth (U i).hom := (U i).prop
    isRegularLocalRing_stalk_of_smooth_field (U i).hom
  refine isSheafFor_coyoneda_of_existsUnique _ f (fun s hs ↦ ?_) E
  obtain ⟨α, hα⟩ := exists_unramifiedMilnorSections_of_isNisnevichCovering hf s
    fun i j h₁ h₂ ↦ hs i j (SmFlat.pullbackObj (f i) (f j)) (SmFlat.pullbackFst (f i) (f j))
      (SmFlat.pullbackSnd (f i) (f j)) (SmFlat.pullback_condition (f i) (f j))
  exact ⟨α, fun i ↦ hα i (SmFlat.keepsCodimLEOnePoints k (f i)), fun β hβ ↦
    unramifiedMilnorSections_ext_of_isNisnevichCovering hf fun i hi ↦
      (hβ i).trans (hα i hi).symm⟩

/-- **The unramified Milnor K-sheaf** on the smooth schemes over a field with the flat
morphisms. -/
def unramifiedMilnorSheaf (k : Type u) [Field k] (n : ℕ) :
    Sheaf (smFlatNisnevichTopology (Spec (CommRingCat.of k))) AddCommGrpCat.{u} :=
  ⟨unramifiedMilnorPresheaf k n, isSheaf_unramifiedMilnorPresheaf k n⟩

end AtlasOfSpheres

end
