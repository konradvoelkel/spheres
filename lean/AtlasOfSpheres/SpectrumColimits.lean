import AtlasOfSpheres.MotivicSpectrum
import Mathlib.CategoryTheory.Presentable.Adjunction

/-!
# Colimits of motivic spectra and free spectra

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

* `MotSpectrumOn.colimitCoconeIsColimit`: the spectra `MotSpectrumOn S` have all small colimits,
  formed level by level, because `X ↦ (S¹ ∧ X) ∧ 𝔾ₘ` (`MotSpaceFtOn.suspP1`) preserves them;
  `MotSpectrumOn.ev S n`, the `n`-th space, preserves them.
* `MotSpectrumOn.free n X`: the free spectrum `F_n X` on a pointed space `X` in level `n`, the
  point below level `n` and the suspension spectrum of `X` from there on;
  `MotSpectrumOn.freeAdjunction`: `F_n` is left adjoint to the `n`-th space. In the stable homotopy
  category `F_n X` is `Σ^{-2n,-n} Σ^∞ X` (not formalized).

Used for the small object argument on spectra (`EffectiveCover.lean`).
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TauCeti

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

open MotSpaceFtOn

namespace MotSpaceFtOn

variable (S) in
/-- The suspension `X ↦ (S¹ ∧ X) ∧ 𝔾ₘ`. -/
def suspP1 : MotSpaceFtOn S ⥤ MotSpaceFtOn S := tensorLeft (circle S) ⋙ tensorRight (gm S)

instance : PreservesColimitsOfSize.{u, u} (suspP1 S) where
  preservesColimitsOfShape {J _} := by
    refine preservesColimitsOfShape_of_evaluation (suspP1 S) J fun U ↦ ?_
    let T : PointedSSet.{u} ⥤ PointedSSet.{u} :=
      tensorLeft ((circle S).obj U) ⋙ tensorRight ((gm S).obj U)
    exact inferInstanceAs (PreservesColimitsOfShape J ((evaluation _ _).obj U ⋙ T))

end MotSpaceFtOn

namespace MotSpectrumOn

variable (S) in
/-- The `n`-th space of a spectrum. -/
@[simps]
def ev (n : ℕ) : MotSpectrumOn S ⥤ MotSpaceFtOn S where
  obj E := E.obj n
  map f := f.app n

variable (S) in
/-- The structure maps as a natural transformation. -/
@[simps]
def evσ (n : ℕ) : ev S n ⋙ suspP1 S ⟶ ev S (n + 1) where
  app E := E.σ n
  naturality _ _ f := (f.comm n).symm

section Colimits

variable {J : Type u} [SmallCategory J] (F : J ⥤ MotSpectrumOn S)

/-- The suspension of the colimit of the `n`-th spaces is the colimit of the suspensions. -/
def suspColimit (n : ℕ) : IsColimit ((suspP1 S).mapCocone (colimit.cocone (F ⋙ ev S n))) :=
  isColimitOfPreserves (suspP1 S) (colimit.isColimit _)

/-- The colimit of a diagram of spectra, level by level. -/
def colimitSpectrum : MotSpectrumOn S where
  obj n := colimit (F ⋙ ev S n)
  σ n := (suspColimit F n).desc
    { pt := _
      ι := Functor.whiskerLeft F (evσ S n) ≫ (colimit.cocone (F ⋙ ev S (n + 1))).ι }

lemma ι_colimitSpectrum_σ (n : ℕ) (j : J) :
    (suspP1 S).map (colimit.ι (F ⋙ ev S n) j) ≫ (colimitSpectrum F).σ n =
      (F.obj j).σ n ≫ colimit.ι (F ⋙ ev S (n + 1)) j :=
  (suspColimit F n).fac _ j

/-- The cocone of the colimit of spectra. -/
def colimitCocone : Cocone F where
  pt := colimitSpectrum F
  ι :=
    { app j := { app := fun n ↦ colimit.ι (F ⋙ ev S n) j
                 comm := fun n ↦ (ι_colimitSpectrum_σ F n j).symm }
      naturality i j f := by
        ext n : 1
        exact (colimit.w (F ⋙ ev S n) f).trans (Category.comp_id _).symm }

/-- It is a colimit. -/
def colimitCoconeIsColimit : IsColimit (colimitCocone F) where
  desc s :=
    { app := fun n ↦ colimit.desc (F ⋙ ev S n) ((ev S n).mapCocone s)
      comm := fun n ↦ (suspColimit F n).hom_ext fun j ↦ by
        refine ((reassoc_of% ι_colimitSpectrum_σ F n j) _).trans ?_
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg ((F.obj j).σ n ≫ ·) (colimit.ι_desc _ _)).trans ?_
        refine ((s.ι.app j).comm n).trans ?_
        refine Eq.trans ?_ (Category.assoc _ _ _)
        refine congrArg (· ≫ s.pt.σ n) ?_
        refine Eq.trans ?_ ((suspP1 S).map_comp _ _)
        exact congrArg (suspP1 S).map
          (colimit.ι_desc (F := F ⋙ ev S n) ((ev S n).mapCocone s) j).symm }
  fac s j := by
    ext n : 1
    exact colimit.ι_desc _ _
  uniq s m h := by
    ext n : 1
    refine colimit.hom_ext fun j ↦ ?_
    exact (congrArg (fun f ↦ Hom.app f n) (h j)).trans
      (colimit.ι_desc (F := F ⋙ ev S n) ((ev S n).mapCocone s) j).symm

instance : HasColimitsOfSize.{u, u} (MotSpectrumOn S) where
  has_colimits_of_shape _ _ := ⟨fun F ↦ ⟨⟨⟨_, colimitCoconeIsColimit F⟩⟩⟩⟩

instance (n : ℕ) : PreservesColimitsOfSize.{u, u} (ev S n) where
  preservesColimitsOfShape := ⟨fun {F} ↦
    preservesColimit_of_preserves_colimit_cocone (colimitCoconeIsColimit F)
      (colimit.isColimit (F ⋙ ev S n))⟩

end Colimits

/-! ### Free spectra -/

/-- Maps out of the suspension spectrum. -/
def suspensionHom {X : MotSpaceFtOn S} {E : MotSpectrumOn S} (f : X ⟶ E.obj 0) :
    suspension X ⟶ E where
  app := Nat.rec f fun n g ↦ (suspP1 S).map g ≫ E.σ n
  comm _ := Category.id_comp _

/-- The suspension spectrum is left adjoint to the zeroth space. -/
def suspensionHomEquiv (X : MotSpaceFtOn S) (E : MotSpectrumOn S) :
    (suspension X ⟶ E) ≃ (X ⟶ E.obj 0) where
  toFun g := g.app 0
  invFun := suspensionHom
  left_inv g := by
    ext n : 1
    induction n with
    | zero => rfl
    | succ n ih =>
      refine Eq.trans ?_ ((g.comm n).symm.trans (Category.id_comp _))
      exact congrArg (fun k ↦ (suspP1 S).map k ≫ E.σ n) ih
  right_inv _ := rfl

variable (S) in
/-- The point, as a pointed space. -/
def ptSpace : MotSpaceFtOn S := (Functor.const _).obj (Under.mk (𝟙 (SSet.stdSimplex.obj (.mk 0))))

variable (S) in
lemma isZero_ptSpace : IsZero (ptSpace S) := by
  refine Functor.isZero _ fun _ ↦ (IsZero.iff_id_eq_zero _).2 ?_
  ext1
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

variable (S) in
/-- The suspension of the point is initial. -/
def suspPt : IsInitial ((suspP1 S).obj (ptSpace S)) :=
  have : PreservesColimitsOfSize.{0, 0} (suspP1 S) := preservesColimitsOfSize_shrink.{0, u, 0, u} _
  (isZero_ptSpace S).isInitial.isInitialObj (suspP1 S) _

/-- The spaces of `delay`. -/
def delayObj (X : ℕ → MotSpaceFtOn S) : ℕ → MotSpaceFtOn S
  | 0 => ptSpace S
  | n + 1 => X n

/-- The spectrum `(*, E₀, E₁, …)`. -/
def delay (E : MotSpectrumOn S) : MotSpectrumOn S where
  obj := delayObj E.obj
  σ n := match n with
    | 0 => (suspPt S).to _
    | n + 1 => E.σ n

/-- The spectrum `(E₁, E₂, …)`. -/
def shift (E : MotSpectrumOn S) : MotSpectrumOn S where
  obj n := E.obj (n + 1)
  σ n := E.σ (n + 1)

/-- `delay` is left adjoint to `shift`. -/
def delayHomEquiv (E F : MotSpectrumOn S) : (delay E ⟶ F) ≃ (E ⟶ shift F) where
  toFun g := { app := fun n ↦ g.app (n + 1), comm := fun n ↦ g.comm (n + 1) }
  invFun g :=
    { app := fun n ↦ match n with
        | 0 => (isZero_ptSpace S).to_ _
        | n + 1 => g.app n
      comm := fun n ↦ match n with
        | 0 => (suspPt S).hom_ext _ _
        | n + 1 => g.comm n }
  left_inv g := by
    ext n : 1
    cases n with
    | zero => exact (isZero_ptSpace S).eq_of_src _ _
    | succ n => rfl
  right_inv _ := rfl

/-- **The free spectrum `F_n X`** on a pointed space `X` in level `n`, the desuspension
`Σ^{-2n,-n} Σ^∞ X`. -/
def free : ℕ → MotSpaceFtOn S → MotSpectrumOn S
  | 0, X => suspension X
  | n + 1, X => delay (free n X)

/-- Maps out of the free spectrum are maps to the `n`-th space. -/
def freeHomEquiv : (n : ℕ) → (X : MotSpaceFtOn S) → (E : MotSpectrumOn S) →
    (free n X ⟶ E) ≃ (X ⟶ E.obj n)
  | 0, X, E => suspensionHomEquiv X E
  | n + 1, X, E => (delayHomEquiv _ _).trans (freeHomEquiv n X (shift E))

lemma freeHomEquiv_comp : ∀ (n : ℕ) (X : MotSpaceFtOn S) {E E' : MotSpectrumOn S}
    (f : free n X ⟶ E) (g : E ⟶ E'),
    freeHomEquiv n X E' (f ≫ g) = freeHomEquiv n X E f ≫ g.app n
  | 0, _, _, _, _, _ => rfl
  | n + 1, X, E, E', f, g =>
    freeHomEquiv_comp n X (delayHomEquiv _ _ f)
      (show shift E ⟶ shift E' from
        { app := fun k ↦ g.app (k + 1), comm := fun k ↦ g.comm (k + 1) })

variable (S) in
/-- The functor `X ↦ F_n X`. -/
def freeFunctor (n : ℕ) : MotSpaceFtOn S ⥤ MotSpectrumOn S :=
  Adjunction.leftAdjointOfEquiv (G := ev S n) (F_obj := free n)
    (freeHomEquiv n) (fun X _ _ g f ↦ freeHomEquiv_comp n X f g)

variable (S) in
/-- The free spectrum functor is left adjoint to the `n`-th space. -/
def freeAdjunction (n : ℕ) : freeFunctor S n ⊣ ev S n :=
  Adjunction.adjunctionOfEquivLeft _ _

end MotSpectrumOn

end AtlasOfSpheres
