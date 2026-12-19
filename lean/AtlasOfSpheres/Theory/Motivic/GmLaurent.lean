import AtlasOfSpheres.Theory.Motivic.GmProduct
import AtlasOfSpheres.Theory.Motivic.LaurentUnits
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# The functions on `𝔾ₘ × V` and on `𝔸¹ × V`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

* `laurentIso A f : Spec A[T;T⁻¹] ≅ 𝔾ₘ × Spec A`, for an affine scheme over the base `S`, with the
  unit section as the evaluation at `T = 1` (`laurent_gmSec`) and base change as the map of Laurent
  polynomial rings (`laurent_gmMap`).
* `exists_unitsMap_gmMap_eq_zpow`: **an invertible function on `𝔾ₘ × Spec A` that is `1` on the unit
  section is locally on `Spec A` a power of the coordinate**, for a reduced ring `A`.
* `eq_one_of_unitsMap_gmSec`: **an invertible function on `𝔾ₘ × 𝔾ₘ × Spec A` that is `1` on both
  unit sections is `1`**, for a reduced ring `A`.
* `eq_one_of_unitsMap_zero`: an invertible function on `𝔸¹ × X` that is `1` on the zero section is
  `1`, for a reduced scheme `X`: the units are `𝔸¹`-invariant.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TauCeti LaurentPolynomial
open scoped CategoryTheory.MonObj CategoryTheory.Obj

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-! ### Morphisms to an affine scheme -/

section SpecHom

variable {X Y : Scheme.{u}} {A B : CommRingCat.{u}}

/-- The ring homomorphism of a morphism to an affine scheme. -/
def toRing (f : X ⟶ Spec A) : A ⟶ Γ(X, ⊤) := (Scheme.ΓSpecIso A).inv ≫ f.appTop

/-- The morphism to an affine scheme of a ring homomorphism. -/
def ofRing (φ : A ⟶ Γ(X, ⊤)) : X ⟶ Spec A := X.toSpecΓ ≫ Spec.map φ

/-- `toRing` of a composite is `toRing` followed by the map of global sections. -/
lemma toRing_comp (g : Y ⟶ X) (f : X ⟶ Spec A) : toRing (g ≫ f) = toRing f ≫ g.appTop := by
  simp [toRing]

/-- `toRing` of `Spec.map φ` is `φ`, up to `Γ(Spec B) ≅ B`. -/
lemma toRing_specMap (φ : A ⟶ B) : toRing (Spec.map φ) = φ ≫ (Scheme.ΓSpecIso B).inv :=
  (Scheme.ΓSpecIso_inv_naturality φ).symm

/-- `toRing` undoes `ofRing`. -/
lemma toRing_ofRing (φ : A ⟶ Γ(X, ⊤)) : toRing (ofRing φ) = φ := by
  rw [ofRing, toRing_comp, toRing_specMap, Category.assoc, Scheme.toSpecΓ_appTop,
    Iso.inv_hom_id, Category.comp_id]

/-- A morphism to an affine scheme is determined by its ring homomorphism. -/
lemma toRing_injective {f g : X ⟶ Spec A} (h : toRing f = toRing g) : f = g := ext_to_Spec h

end SpecHom

/-! ### The chart of `𝔾ₘ × Spec A` by Laurent polynomials -/

variable (S) in
/-- The coordinate of `𝔾_{m,S}`. -/
def gmFunOn : Γ((gmScheme S).left, ⊤)ˣ := GroupScheme.Gm.pointsMulEquiv (gmScheme S) (𝟙 _)

/-- The unit of a point of `𝔾ₘ`: the value of the coordinate. -/
lemma pointsMulEquiv_eq {T : Over S} (x : T ⟶ gmScheme S) :
    GroupScheme.Gm.pointsMulEquiv T x =
      Units.map x.left.appTop.hom.toMonoidHom (gmFunOn S) := by
  have h := GroupScheme.Gm.pointsMulEquiv_naturality x (𝟙 _)
  rwa [Category.comp_id] at h

/-- Points of `𝔾ₘ` over `S` with the same coordinate agree. -/
lemma gmPoint_ext {X : Scheme.{u}} {a b : X ⟶ (gmScheme S).left}
    (h : a ≫ (gmScheme S).hom = b ≫ (gmScheme S).hom)
    (h' : Units.map a.appTop.hom.toMonoidHom (gmFunOn S) =
      Units.map b.appTop.hom.toMonoidHom (gmFunOn S)) : a = b := by
  let T : Over S := Over.mk (a ≫ (gmScheme S).hom)
  let x : T ⟶ gmScheme S := Over.homMk a rfl
  let y : T ⟶ gmScheme S := Over.homMk b h.symm
  have e : x = y := (GroupScheme.Gm.pointsMulEquiv T).injective
    ((pointsMulEquiv_eq x).trans (h'.trans (pointsMulEquiv_eq y).symm))
  exact congrArg (fun z ↦ z.left) e

variable (A : CommRingCat.{u}) (f : Spec A ⟶ S)

/-- The ring of Laurent polynomials. -/
abbrev laurentRing : CommRingCat.{u} := .of A[T;T⁻¹]

/-- The projection `𝔾ₘ × Spec A ⟶ Spec A` in the chart. -/
abbrev laurentProj : Spec (laurentRing A) ⟶ Spec A := Spec.map (CommRingCat.ofHom C)

/-- The unit `T` on the spectrum of the ring of Laurent polynomials. -/
def laurentUnit : Γ(Spec (laurentRing A), ⊤)ˣ :=
  Units.map (Scheme.ΓSpecIso (laurentRing A)).inv.hom.toMonoidHom (unitT A)

/-- The projection `𝔾ₘ × Spec A ⟶ 𝔾ₘ` in the chart. -/
def laurentCoord : Spec (laurentRing A) ⟶ (gmScheme S).left :=
  ((GroupScheme.Gm.pointsMulEquiv (Over.mk (laurentProj A ≫ f))).symm (laurentUnit A)).left

/-- The `𝔾ₘ`-coordinate of the chart lies over the projection to `Spec A`. -/
lemma laurentCoord_hom : laurentCoord A f ≫ (gmScheme S).hom = laurentProj A ≫ f :=
  Over.w ((GroupScheme.Gm.pointsMulEquiv (Over.mk (laurentProj A ≫ f))).symm (laurentUnit A))

/-- The `𝔾ₘ`-coordinate of the chart pulls the coordinate of `𝔾ₘ` back to `T`. -/
lemma laurentCoord_unit :
    Units.map (laurentCoord A f).appTop.hom.toMonoidHom (gmFunOn S) = laurentUnit A :=
  (pointsMulEquiv_eq _).symm.trans (MulEquiv.apply_symm_apply _ _)

/-- The homomorphism from the Laurent polynomials of a point of `𝔾ₘ` and a point of `Spec A`. -/
def laurentDesc {X : Scheme.{u}} (a : X ⟶ (gmScheme S).left) (b : X ⟶ Spec A) :
    laurentRing A ⟶ Γ(X, ⊤) :=
  CommRingCat.ofHom (eval₂ (toRing b).hom (Units.map a.appTop.hom.toMonoidHom (gmFunOn S)))

/-- The morphism of `laurentDesc` pulls `T` back to the coordinate given by the point of `𝔾ₘ`. -/
lemma laurentDesc_unit {X : Scheme.{u}} (a : X ⟶ (gmScheme S).left) (b : X ⟶ Spec A) :
    Units.map (ofRing (laurentDesc A a b)).appTop.hom.toMonoidHom (laurentUnit A) =
      Units.map a.appTop.hom.toMonoidHom (gmFunOn S) := by
  have h := congrArg (fun φ : laurentRing A ⟶ Γ(X, ⊤) ↦ φ.hom (T 1))
    (toRing_ofRing (laurentDesc A a b))
  refine Units.ext (h.trans ((eval₂_T _ _ _).trans ?_))
  rw [zpow_one]

/-- The spectrum of the ring of Laurent polynomials is `𝔾ₘ × Spec A`. -/
lemma isPullback_laurent :
    IsPullback (laurentCoord A f) (laurentProj A) (gmScheme S).hom f := by
  have h₂ {X : Scheme.{u}} (a : X ⟶ (gmScheme S).left) (b : X ⟶ Spec A) :
      ofRing (laurentDesc A a b) ≫ laurentProj A = b := by
    apply toRing_injective
    rw [toRing_comp, toRing_specMap, Category.assoc]
    change CommRingCat.ofHom C ≫ toRing (ofRing (laurentDesc A a b)) = _
    rw [toRing_ofRing]
    ext x
    exact eval₂_C _ _ _
  refine ⟨⟨laurentCoord_hom A f⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ ofRing (laurentDesc A s.fst s.snd)) (fun s ↦ ?_) (fun s ↦ h₂ _ _)
    (fun s m h₁ h₂' ↦ ?_)⟩⟩
  · refine gmPoint_ext ?_ ?_
    · rw [Category.assoc, laurentCoord_hom, reassoc_of% h₂, s.condition]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
      refine Eq.trans ?_ (laurentDesc_unit A s.fst s.snd)
      rw [← laurentCoord_unit A f]
      rfl
  · apply toRing_injective
    rw [toRing_ofRing]
    ext1
    refine ringHom_ext_C_T (fun x ↦ ?_) ?_
    · have h := congrArg (fun φ : A ⟶ Γ(s.pt, ⊤) ↦ φ.hom x) (congrArg toRing h₂')
      rw [toRing_comp, toRing_specMap, Category.assoc] at h
      exact h.trans (eval₂_C _ _ _).symm
    · have h := congrArg (fun a : s.pt ⟶ (gmScheme S).left ↦
        (Units.map a.appTop.hom.toMonoidHom (gmFunOn S)).val) h₁
      rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] at h
      refine Eq.trans ?_ (h.trans (((eval₂_T _ _ _).trans (by rw [zpow_one])).symm))
      exact (congrArg (fun v : Γ(Spec (laurentRing A), ⊤)ˣ ↦ m.appTop.hom v.val)
        (laurentCoord_unit A f)).symm

/-- The chart `Spec A[T;T⁻¹] ≅ 𝔾ₘ × Spec A`. -/
def laurentIso : Spec (laurentRing A) ≅ pullback (gmScheme S).hom f :=
  (isPullback_laurent A f).isoPullback

/-- The chart, followed by the projection to `𝔾ₘ`, is its `𝔾ₘ`-coordinate. -/
@[reassoc]
lemma laurentIso_fst : (laurentIso A f).hom ≫ pullback.fst _ _ = laurentCoord A f :=
  (isPullback_laurent A f).isoPullback_hom_fst

/-- The chart, followed by the projection to `Spec A`, is the projection of the chart. -/
@[reassoc]
lemma laurentIso_snd : (laurentIso A f).hom ≫ pullback.snd _ _ = laurentProj A :=
  (isPullback_laurent A f).isoPullback_hom_snd

/-- The coordinate of the chart in a ring `R` over `A[T;T⁻¹]`: the image of `T`. -/
lemma map_laurentUnit {A B : CommRingCat.{u}} (φ : laurentRing A ⟶ B) :
    Units.map (Spec.map φ).appTop.hom.toMonoidHom (laurentUnit A) =
      Units.map (Scheme.ΓSpecIso B).inv.hom.toMonoidHom
        (Units.map φ.hom.toMonoidHom (unitT A)) :=
  Units.ext (congrArg (fun ψ : laurentRing A ⟶ Γ(Spec B, ⊤) ↦ ψ.hom (T 1)) (toRing_specMap φ))

variable (S) in
/-- The coordinate of the unit section is `1`. -/
lemma gmE_unit : Units.map (gmE S).appTop.hom.toMonoidHom (gmFunOn S) = 1 := by
  let e : Over.mk (𝟙 S) ⟶ gmScheme S := Over.homMk (gmE S) gmE_hom
  refine (pointsMulEquiv_eq e).symm.trans ?_
  have : e = 1 := by
    rw [Hom.one_def]
    ext : 1
    have h : (SemiCartesianMonoidalCategory.toUnit (Over.mk (𝟙 S))).left = 𝟙 S :=
      (Category.comp_id _).symm.trans
        (Over.w (SemiCartesianMonoidalCategory.toUnit (Over.mk (𝟙 S))))
    exact (Category.id_comp _).symm.trans (congrArg (· ≫ gmE S) h).symm
  rw [this, map_one]

/-- The unit section in the chart is the evaluation at `1`. -/
lemma laurent_gmSec :
    Spec.map (CommRingCat.ofHom (evalOne A)) ≫ (laurentIso A f).hom = gmSec f := by
  have h : Spec.map (CommRingCat.ofHom (evalOne A)) ≫ laurentProj A = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    exact evalOne_C a
  apply pullback.hom_ext
  · rw [Category.assoc, laurentIso_fst, gmSec_fst]
    refine gmPoint_ext ?_ ?_
    · rw [Category.assoc, laurentCoord_hom, reassoc_of% h, Category.assoc, gmE_hom,
        Category.comp_id]
    · rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
      refine Eq.trans (congrArg (Units.map (Spec.map (CommRingCat.ofHom
        (evalOne A))).appTop.hom.toMonoidHom) (laurentCoord_unit A f)) ?_
      refine Eq.trans ?_ ((congrArg (Units.map f.appTop.hom.toMonoidHom) (gmE_unit S)).trans
        (map_one _)).symm
      rw [map_laurentUnit]
      have : Units.map (CommRingCat.ofHom (evalOne A)).hom.toMonoidHom (unitT A) = 1 :=
        Units.ext (evalOne_T 1)
      rw [this, map_one]
  · rw [Category.assoc, laurentIso_snd, gmSec_snd, h]

/-- `𝔾ₘ × Spec φ` in the charts. -/
lemma laurent_gmMap {A B : CommRingCat.{u}} (φ : A ⟶ B) (f : Spec A ⟶ S) (g : Spec B ⟶ S)
    (w : Spec.map φ ≫ f = g) :
    Spec.map (CommRingCat.ofHom (mapHom φ.hom)) ≫ (laurentIso A f).hom =
      (laurentIso B g).hom ≫ gmMap g f (Spec.map φ) w := by
  have h : Spec.map (CommRingCat.ofHom (mapHom φ.hom)) ≫ laurentProj A =
      laurentProj B ≫ Spec.map φ := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a : 2
    exact mapHom_C φ.hom a
  apply pullback.hom_ext
  · rw [Category.assoc, laurentIso_fst, Category.assoc, gmMap_fst, laurentIso_fst]
    refine gmPoint_ext ?_ ?_
    · rw [Category.assoc, laurentCoord_hom, reassoc_of% h, laurentCoord_hom, w]
    · rw [Scheme.Hom.comp_appTop]
      refine Eq.trans (congrArg (Units.map (Spec.map (CommRingCat.ofHom
        (mapHom φ.hom))).appTop.hom.toMonoidHom) (laurentCoord_unit A f)) ?_
      rw [map_laurentUnit, laurentCoord_unit]
      exact congrArg _ (Units.ext (mapHom_T φ.hom 1))
  · rw [Category.assoc, laurentIso_snd, Category.assoc, gmMap_snd, laurentIso_snd_assoc, h]

/-! ### Units -/

/-- Pulling back invertible functions along a morphism of schemes. -/
abbrev unitsMap {X Y : Scheme.{u}} (g : X ⟶ Y) : Γ(Y, ⊤)ˣ →* Γ(X, ⊤)ˣ :=
  Units.map g.appTop.hom.toMonoidHom

/-- Pulling back invertible functions is contravariantly functorial. -/
lemma unitsMap_comp {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z) (u : Γ(Z, ⊤)ˣ) :
    unitsMap (g ≫ h) u = unitsMap g (unitsMap h u) :=
  Units.ext (congrArg (fun φ : Γ(Z, ⊤) ⟶ Γ(X, ⊤) ↦ φ.hom u.val) (Scheme.Hom.comp_appTop g h))

/-- Pulling back invertible functions along the identity does nothing. -/
lemma unitsMap_id {X : Scheme.{u}} (u : Γ(X, ⊤)ˣ) : unitsMap (𝟙 X) u = u :=
  Units.ext (congrArg (fun φ : Γ(X, ⊤) ⟶ Γ(X, ⊤) ↦ φ.hom u.val) Scheme.Hom.id_appTop)

/-- An invertible function whose pullback along an isomorphism is `1` is `1`. -/
lemma unitsMap_eq_one_of_isIso {X Y : Scheme.{u}} (g : X ⟶ Y) [IsIso g] {u : Γ(Y, ⊤)ˣ}
    (h : unitsMap g u = 1) : u = 1 := by
  rw [← unitsMap_id u, ← IsIso.inv_hom_id g, unitsMap_comp, h, map_one]

/-- The invertible functions on the spectrum of a ring are its units. -/
def unitsSpec (A : CommRingCat.{u}) : Aˣ ≃* Γ(Spec A, ⊤)ˣ :=
  Units.mapEquiv (Scheme.ΓSpecIso A).symm.commRingCatIsoToRingEquiv.toMulEquiv

/-- Pulling back along `Spec.map φ` is `φ` on the units. -/
lemma unitsMap_unitsSpec {A B : CommRingCat.{u}} (φ : A ⟶ B) (u : Aˣ) :
    unitsMap (Spec.map φ) (unitsSpec A u) = unitsSpec B (Units.map φ.hom.toMonoidHom u) :=
  Units.ext (congrArg (fun ψ : A ⟶ Γ(Spec B, ⊤) ↦ ψ.hom u.val) (toRing_specMap φ))

/-- The coordinate of `𝔾ₘ` on `𝔾ₘ × X`. -/
def gmTautUnit {X : Scheme.{u}} (f : X ⟶ S) : Γ(pullback (gmScheme S).hom f, ⊤)ˣ :=
  unitsMap (pullback.fst _ _) (gmFunOn S)

/-- `gmMap` pulls the coordinate of `𝔾ₘ` back to the coordinate of `𝔾ₘ`. -/
lemma unitsMap_gmMap_gmTautUnit {X Y : Scheme.{u}} (f : X ⟶ S) (f' : Y ⟶ S) (g : X ⟶ Y)
    (w : g ≫ f' = f) : unitsMap (gmMap f f' g w) (gmTautUnit f') = gmTautUnit f := by
  rw [gmTautUnit, ← unitsMap_comp, gmMap_fst, gmTautUnit]

/-- The unit section pulls the coordinate of `𝔾ₘ` back to `1`. -/
lemma unitsMap_gmSec_gmTautUnit {X : Scheme.{u}} (f : X ⟶ S) :
    unitsMap (gmSec f) (gmTautUnit f) = 1 := by
  rw [gmTautUnit, ← unitsMap_comp, gmSec_fst, unitsMap_comp]
  exact (congrArg (unitsMap f) (gmE_unit S)).trans (map_one _)

/-- The chart pulls the coordinate of `𝔾ₘ` back to `T`. -/
lemma unitsMap_laurentIso_gmTautUnit :
    unitsMap (laurentIso A f).hom (gmTautUnit f) = unitsSpec (laurentRing A) (unitT A) := by
  rw [gmTautUnit, ← unitsMap_comp, laurentIso_fst]
  exact laurentCoord_unit A f

/-- Powers of the coordinate on `𝔾ₘ × Spec A` are different, for a ring `A ≠ 0`. -/
lemma gmTautUnit_zpow_injective [Nontrivial A] {n m : ℤ}
    (h : gmTautUnit f ^ n = gmTautUnit f ^ m) : n = m := by
  have h' := congrArg (unitsMap (laurentIso A f).hom) h
  rw [map_zpow, map_zpow, unitsMap_laurentIso_gmTautUnit, ← map_zpow, ← map_zpow] at h'
  have e := congrArg Units.val ((unitsSpec _).injective h')
  rw [val_unitT_zpow, val_unitT_zpow] at e
  have c := congrArg (fun p : A[T;T⁻¹] ↦ p.coeff n) e
  simp only [coeff_T, ite_eq_left] at c
  by_contra hne
  rw [ite_eq_right (Ne.symm hne)] at c
  exact one_ne_zero c

/-- **An invertible function on `𝔾ₘ × Spec A` with value `1` on the unit section is locally a power
of the coordinate**, for a reduced ring `A`: there are `aₙ` in `A` without common zero such that
it is the `n`-th power where `aₙ` is invertible. -/
theorem exists_unitsMap_gmMap_eq_zpow [IsReduced A] (v : Γ(pullback (gmScheme S).hom f, ⊤)ˣ)
    (h : unitsMap (gmSec f) v = 1) :
    ∃ a : ℤ → A, (∀ p : Ideal A, p.IsPrime → ∃ n, a n ∉ p) ∧
      ∀ (n : ℤ) (B : CommRingCat.{u}) (φ : A ⟶ B) (g : Spec B ⟶ S) (w : Spec.map φ ≫ f = g),
        IsUnit (φ.hom (a n)) → unitsMap (gmMap g f (Spec.map φ) w) v = gmTautUnit g ^ n := by
  obtain ⟨F, hF⟩ := (unitsSpec (laurentRing A)).surjective (unitsMap (laurentIso A f).hom v)
  have h₁ : evalOne A F.val = 1 := by
    have e := unitsMap_unitsSpec (CommRingCat.ofHom (evalOne A)) F
    rw [hF, ← unitsMap_comp, laurent_gmSec, h] at e
    exact congrArg Units.val ((unitsSpec A).injective (e.symm.trans (map_one _).symm))
  refine ⟨fun n ↦ F.val.coeff n, fun p _ ↦ exists_coeff_notMem F.isUnit h₁ p,
    fun n B φ g w hn ↦ ?_⟩
  have h₂ : Units.map (mapHom φ.hom).toMonoidHom F = unitT B ^ n := by
    apply Units.ext
    rw [val_unitT_zpow]
    have e := congrArg (mapHom φ.hom) (C_coeff_mul F.isUnit h₁ n)
    rw [map_mul, map_mul, mapHom_C, mapHom_T] at e
    exact (hn.map C).mul_left_cancel e
  apply div_eq_one.1
  apply unitsMap_eq_one_of_isIso (laurentIso B g).hom
  rw [map_div, map_zpow, unitsMap_laurentIso_gmTautUnit, ← unitsMap_comp,
    ← laurent_gmMap φ f g w, unitsMap_comp, ← hF, unitsMap_unitsSpec, ← map_zpow]
  exact div_eq_one.2 (congrArg _ h₂)

/-- **An invertible function on `𝔾ₘ × 𝔾ₘ × Spec A` with value `1` on both unit sections is `1`**,
for a reduced ring `A`. -/
theorem eq_one_of_unitsMap_gmSec [IsReduced A]
    (v : Γ(pullback (gmScheme S).hom (pullback.snd (gmScheme S).hom f ≫ f), ⊤)ˣ)
    (h₁ : unitsMap (gmSec _) v = 1)
    (h₂ : unitsMap (gmMap f (pullback.snd (gmScheme S).hom f ≫ f) (gmSec f)
      (gmSec_snd_assoc f _)) v = 1) : v = 1 := by
  let c := (laurentIso A f).hom
  let f₁ := pullback.snd (gmScheme S).hom f ≫ f
  let f₂ : Spec (laurentRing A) ⟶ S := c ≫ f₁
  have : IsIso (gmMap f₂ f₁ c rfl) := by
    refine ⟨gmMap f₁ f₂ (laurentIso A f).inv (Iso.inv_hom_id_assoc _ _), ?_, ?_⟩
    · apply pullback.hom_ext <;> simp [c]
    · apply pullback.hom_ext <;> simp [c]
  apply unitsMap_eq_one_of_isIso (gmMap f₂ f₁ c rfl)
  apply unitsMap_eq_one_of_isIso (laurentIso _ f₂).hom
  obtain ⟨F, hF⟩ := (unitsSpec _).surjective
    (unitsMap (laurentIso _ f₂).hom (unitsMap (gmMap f₂ f₁ c rfl) v))
  have e₁ : evalOne _ F.val = 1 := by
    have e := unitsMap_unitsSpec (CommRingCat.ofHom (evalOne (laurentRing A))) F
    rw [hF, ← unitsMap_comp, laurent_gmSec, ← unitsMap_comp, ← gmSec_naturality, unitsMap_comp,
      h₁, map_one] at e
    exact congrArg Units.val ((unitsSpec _).injective (e.symm.trans (map_one _).symm))
  have e₂ : mapHom (evalOne A) F.val = 1 := by
    have w : Spec.map (CommRingCat.ofHom (evalOne A)) ≫ f₂ = f := by
      rw [← Category.assoc, laurent_gmSec, gmSec_snd_assoc]
    have e := unitsMap_unitsSpec (CommRingCat.ofHom (mapHom (evalOne A))) F
    have e₃ : gmMap f f₂ (Spec.map (CommRingCat.ofHom (evalOne A))) w ≫ gmMap f₂ f₁ c rfl =
        gmMap f f₁ (gmSec f) (gmSec_snd_assoc f _) := by
      apply pullback.hom_ext
      · rw [Category.assoc, gmMap_fst, gmMap_fst, gmMap_fst]
      · rw [Category.assoc, gmMap_snd, gmMap_snd_assoc, gmMap_snd, laurent_gmSec]
    have e₄ := laurent_gmMap (CommRingCat.ofHom (evalOne A)) f₂ f w
    have e₅ := congrArg (fun g ↦ unitsMap g (unitsMap (gmMap f₂ f₁ c rfl) v)) e₄
    simp only at e₅
    rw [unitsMap_comp, ← hF, unitsMap_comp, ← unitsMap_comp _ (gmMap f₂ f₁ c rfl), e₃, h₂,
      map_one] at e₅
    exact congrArg Units.val ((unitsSpec _).injective
      ((unitsMap_unitsSpec (CommRingCat.ofHom (mapHom (evalOne A))) F).symm.trans
        (e₅.trans (map_one _).symm)))
  have e : F = 1 := Units.ext (eq_one_of_isUnit_of_evalOne F.isUnit e₁ e₂)
  rw [← hF, e, map_one]

/-! ### The affine line -/

/-- An invertible function on `𝔸¹ × Spec A` with value `1` on the zero section is `1`, for a reduced
ring `A`. -/
lemma eq_one_of_unitsMap_zero_spec [IsReduced A] (n : Type u)
    (v : Γ(𝔸(n; Spec A), ⊤)ˣ)
    (h : unitsMap (AffineSpace.homOfVector (𝟙 (Spec A)) (0 : n → Γ(Spec A, ⊤))) v = 1) :
    v = 1 := by
  obtain ⟨F, hF⟩ := (unitsSpec _).surjective (unitsMap (AffineSpace.SpecIso n A).inv v)
  apply unitsMap_eq_one_of_isIso (AffineSpace.SpecIso n A).inv
  rw [← hF]
  let ε : CommRingCat.of (MvPolynomial n A) ⟶ A :=
    CommRingCat.ofHom (MvPolynomial.eval (0 : n → A))
  have hε : Spec.map ε ≫ (AffineSpace.SpecIso n A).inv =
      AffineSpace.homOfVector (𝟙 (Spec A)) (0 : n → Γ(Spec A, ⊤)) := by
    refine AffineSpace.hom_ext ?_ fun i ↦ ?_
    · rw [Category.assoc, AffineSpace.SpecIso_inv_over, AffineSpace.homOfVector_over,
        ← Spec.map_comp, ← Spec.map_id]
      congr 1
      ext a
      exact MvPolynomial.eval_C a
    · rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop]
      refine (congrArg (Spec.map ε).appTop (AffineSpace.SpecIso_inv_appTop_coord A i)).trans ?_
      refine (congrArg (fun ψ : _ ⟶ Γ(Spec A, ⊤) ↦ ψ.hom (MvPolynomial.X i))
        (toRing_specMap ε)).trans ?_
      exact (congrArg (Scheme.ΓSpecIso A).inv (MvPolynomial.eval_X i)).trans (map_zero _)
  have e := unitsMap_unitsSpec ε F
  rw [hF, ← unitsMap_comp, hε, h] at e
  have e₁ : Units.map ε.hom.toMonoidHom F = 1 :=
    (unitsSpec A).injective (e.symm.trans (map_one _).symm)
  obtain ⟨r, hr, hF'⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 F.isUnit
  have e₂ : r = 1 := by
    have := congrArg Units.val e₁
    refine Eq.trans ?_ this
    exact (MvPolynomial.eval_C (f := (0 : n → A)) r).symm.trans
      (congrArg (MvPolynomial.eval (0 : n → A)) hF'.symm)
  have e₃ : F = 1 := Units.ext (by rw [hF', e₂, map_one]; rfl)
  rw [e₃, map_one]

/-- **An invertible function on `𝔸¹ × X` with value `1` on the zero section is `1`**, for a reduced
scheme `X`. -/
theorem eq_one_of_unitsMap_zero {X : Scheme.{u}} [AlgebraicGeometry.IsReduced X] (n : Type u)
    (v : Γ(𝔸(n; X), ⊤)ˣ)
    (h : unitsMap (AffineSpace.homOfVector (𝟙 X) (0 : n → Γ(X, ⊤))) v = 1) : v = 1 := by
  let 𝒰 := X.affineOpenCover
  let 𝒱 := 𝒰.openCover.pullback₁ (𝔸(n; X) ↘ X)
  refine Units.ext (Scheme.OpenCover.ext_elem _ _ 𝒱 fun i ↦ ?_)
  let g : Spec (𝒰.X i) ⟶ X := 𝒰.f i
  have hr : _root_.IsReduced (𝒰.X i) := by
    have : IsOpenImmersion g := 𝒰.map_prop i
    have := isReduced_of_isOpenImmersion g
    exact (affine_isReduced_iff _).1 this
  have e : unitsMap (AffineSpace.map n g) v = 1 := by
    apply eq_one_of_unitsMap_zero_spec
    rw [← unitsMap_comp]
    have : AffineSpace.homOfVector (𝟙 (Spec (𝒰.X i))) (0 : n → Γ(Spec (𝒰.X i), ⊤)) ≫
        AffineSpace.map n g =
          g ≫ AffineSpace.homOfVector (𝟙 X) (0 : n → Γ(X, ⊤)) := by
      refine AffineSpace.hom_ext (by simp) fun j ↦ ?_
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
      refine (congrArg (Scheme.Hom.appTop _) (AffineSpace.map_appTop_coord g j)).trans ?_
      refine (AffineSpace.homOfVector_appTop_coord _ _ j).trans ?_
      exact ((congrArg g.appTop (AffineSpace.homOfVector_appTop_coord (𝟙 X) (0 : n → Γ(X, ⊤))
        j)).trans (map_zero g.appTop.hom)).symm
    rw [this, unitsMap_comp, h, map_one]
  let q : 𝒱.X i ≅ 𝔸(n; Spec (𝒰.X i)) :=
    (IsPullback.of_hasPullback (𝔸(n; X) ↘ X) g).isoIsPullback _ _ (AffineSpace.isPullback_map g)
  have hq : q.hom ≫ AffineSpace.map n g = 𝒱.f i := IsPullback.isoIsPullback_hom_fst _ _ _ _
  have e' : unitsMap (𝒱.f i) v = unitsMap (𝒱.f i) 1 := by
    rw [← hq, unitsMap_comp, e, map_one, map_one]
  exact congrArg Units.val e'

end AtlasOfSpheres
