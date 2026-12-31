import AtlasOfSpheres.Theory.Motivic.LocalBijection
import AtlasOfSpheres.Theory.Motivic.SplitCayleyPlaneExcision
import Mathlib.RingTheory.Etale.StandardEtale

/-!
# Nisnevich covers from functions and étale algebras

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `V` be a smooth scheme of finite type, `a i` functions on `V` and `E` an étale algebra over the
functions on `V`. If at every point of `V` one of the `a i` is invertible or `E` has a point over
the residue field, then a sieve is a Nisnevich cover as soon as it contains the maps that make some
`a i` invertible and the maps along which `E` has a section (`nisCover_of_etale`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-- The value of a function at a point. -/
def valAt {V : SmFtSite S} (x : V.scheme) : Fun V →+* V.scheme.residueField x :=
  (V.scheme.evaluation ⊤ x trivial).hom

section Etale

variable (V : SmFtSite S) (E : Type u) [CommRing E] [Algebra (Fun V) E] [Algebra.Etale (Fun V) E]

/-- The map `Spec E ⟶ Spec Γ(V)`. -/
def etMap : Spec (CommRingCat.of E) ⟶ Spec Γ(V.scheme, ⊤) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Fun V) E))

instance : Etale (etMap V E) :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).2 (RingHom.etale_algebraMap.2 inferInstance)

instance : IsAffineHom (etMap V E) := inferInstanceAs (IsAffineHom (Spec.map _))

/-- The étale scheme over `V` of an étale algebra over its functions. -/
def etSite : SmFtSite S :=
  haveI : CompactSpace V.scheme := V.property.1
  haveI : V.scheme.IsSeparated := V.property.2
  haveI : Smooth V.str := V.obj.prop
  haveI : CompactSpace (pullback V.scheme.toSpecΓ (etMap V E) : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst V.scheme.toSpecΓ (etMap V E))
  haveI : (pullback V.scheme.toSpecΓ (etMap V E) : Scheme.{u}).IsSeparated :=
    .of_hom (pullback.fst V.scheme.toSpecΓ (etMap V E))
  SmFtSite.mk' (pullback.fst V.scheme.toSpecΓ (etMap V E) ≫ V.str)

/-- Its projection. -/
def etπ : etSite V E ⟶ V := SmFtSite.homMk (pullback.fst V.scheme.toSpecΓ (etMap V E)) rfl

instance : Etale (etπ V E).hom.left :=
  inferInstanceAs (Etale (pullback.fst V.scheme.toSpecΓ (etMap V E)))

/-- The tautological section of `E` over `etSite V E`. -/
def etSec : E →+* Fun (etSite V E) :=
  ((Scheme.ΓSpecIso (CommRingCat.of E)).inv ≫
    (pullback.snd V.scheme.toSpecΓ (etMap V E)).appTop).hom

lemma etSec_comp : (etSec V E).comp (algebraMap (Fun V) E) = pull (etπ V E) := by
  have h := congrArg (fun t ↦ (Scheme.ΓSpecIso Γ(V.scheme, ⊤)).inv ≫ t.appTop)
    (pullback.condition (f := V.scheme.toSpecΓ) (g := etMap V E))
  simp only [Scheme.Hom.comp_appTop] at h
  rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id_assoc, etMap, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality, Category.assoc] at h
  exact congrArg CommRingCat.Hom.hom h.symm

/-- A point of `E` over the residue field at `x` gives a point of `etSite V E` over `x` with the
same residue field. -/
lemma exists_etSite_point (x : V.scheme) (ψ : E →+* V.scheme.residueField x)
    (hψ : ψ.comp (algebraMap (Fun V) E) = valAt x) :
    ∃ y : (etSite V E).scheme, (etπ V E).hom.left y = x ∧
      IsIso ((etπ V E).hom.left.residueFieldMap y) := by
  let φ : V.scheme.presheaf.stalk x ⟶ CommRingCat.of (V.scheme.residueField x) :=
    V.scheme.residue x
  have : IsLocalHom φ.hom :=
    inferInstanceAs (IsLocalHom (IsLocalRing.residue (V.scheme.presheaf.stalk x)))
  have hφ : Function.Bijective (IsLocalRing.ResidueField.map φ.hom) := by
    refine ⟨RingHom.injective _, fun z ↦ ?_⟩
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨z, rfl⟩ := V.scheme.residue_surjective x z
    exact ⟨IsLocalRing.residue _ z, rfl⟩
  have w : (Spec.map φ ≫ V.scheme.fromSpecStalk x) ≫ V.scheme.toSpecΓ =
      Spec.map (CommRingCat.ofHom ψ) ≫ etMap V E := by
    rw [Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp, etMap, ← Spec.map_comp]
    exact congrArg (fun t ↦ Spec.map (CommRingCat.ofHom t)) hψ.symm
  exact ⟨_, Scheme.Hom.isIso_residueFieldMap_of_lift (etπ V E).hom.left φ hφ
    (pullback.lift _ _ w) (pullback.lift_fst _ _ w)⟩

end Etale

/-- *A cover from opens and a family of étale algebras.* -/
theorem nisCover_of_etaleFamily (V : SmFtSite S) {ι κ : Type*} (a : ι → Fun V) (E : κ → Type u)
    [∀ k, CommRing (E k)] [∀ k, Algebra (Fun V) (E k)] [∀ k, Algebra.Etale (Fun V) (E k)]
    (h : ∀ x : V.scheme, (∃ i, x ∈ V.scheme.basicOpen (a i)) ∨
      ∃ k, ∃ ψ : E k →+* V.scheme.residueField x, ψ.comp (algebraMap (Fun V) (E k)) = valAt x)
    (T : Sieve V) (h₁ : ∀ ⦃W⦄ (g : W ⟶ V) i, IsUnit (pull g (a i)) → T g)
    (h₂ : ∀ ⦃W⦄ (g : W ⟶ V) k (φ : E k →+* Fun W),
      φ.comp (algebraMap (Fun V) (E k)) = pull g → T g) : NisCover T := by
  let part : ι ⊕ κ → SmFtSite S := Sum.elim (fun i ↦ away V (a i)) fun k ↦ etSite V (E k)
  let f : ∀ i, part i ⟶ V := Sum.rec (fun i ↦ awayι V (a i)) fun k ↦ etπ V (E k)
  have hf : TauCeti.AlgebraicGeometry.Scheme.IsNisnevichCovering
      fun i ↦ ((SmFtSite.toSm S).map (f i)).left := by
    constructor
    · rintro (i | k)
      · exact inferInstanceAs (Etale (awayι V (a i)).hom.left)
      · exact inferInstanceAs (Etale (etπ V (E k)).hom.left)
    · intro x
      rcases h x with ⟨i, hi⟩ | ⟨k, ψ, hψ⟩
      · obtain ⟨y, hy⟩ : x ∈ Set.range (awayι V (a i)).hom.left := by
          rw [range_awayι]
          exact hi
        exact ⟨.inl i, y, hy, inferInstanceAs (IsIso ((awayι V (a i)).hom.left.residueFieldMap y))⟩
      · obtain ⟨y, hy⟩ := exists_etSite_point V (E k) x ψ hψ
        exact ⟨.inr k, y, hy⟩
  refine GrothendieckTopology.superset_covering _ ?_ (ofArrows_mem_smNisnevichTopology _ hf)
  rintro Z r ⟨_, b, c, ⟨i⟩, rfl⟩
  refine ⟨part i, f i, b, ?_, rfl⟩
  rcases i with i | k
  · exact h₁ _ i (isUnit_pull_awayι _ _)
  · exact h₂ _ k _ (etSec_comp V (E k))

/-- *A cover from opens and an étale algebra.* -/
theorem nisCover_of_etale (V : SmFtSite S) (E : Type u) [CommRing E] [Algebra (Fun V) E]
    [Algebra.Etale (Fun V) E] {ι : Type*} (a : ι → Fun V)
    (h : ∀ x : V.scheme, (∃ i, x ∈ V.scheme.basicOpen (a i)) ∨
      ∃ ψ : E →+* V.scheme.residueField x, ψ.comp (algebraMap (Fun V) E) = valAt x)
    (T : Sieve V) (h₁ : ∀ ⦃W⦄ (g : W ⟶ V) i, IsUnit (pull g (a i)) → T g)
    (h₂ : ∀ ⦃W⦄ (g : W ⟶ V) (φ : E →+* Fun W), φ.comp (algebraMap (Fun V) E) = pull g → T g) :
    NisCover T :=
  nisCover_of_etaleFamily V a (fun _ : Unit ↦ E) (fun x ↦ (h x).imp id fun k ↦ ⟨(), k⟩) T h₁
    fun _ g _ φ hφ ↦ h₂ g φ hφ

/-- *A cover from opens.* -/
theorem nisCover_of_isUnit {V : SmFtSite S} {ι : Type*} (a : ι → Fun V)
    (h : ∀ x : V.scheme, ∃ i, x ∈ V.scheme.basicOpen (a i))
    (T : Sieve V) (h₁ : ∀ ⦃W⦄ (g : W ⟶ V) i, IsUnit (pull g (a i)) → T g) : NisCover T := by
  let f (i : ι) : away V (a i) ⟶ V := awayι V (a i)
  have hf : TauCeti.AlgebraicGeometry.Scheme.IsNisnevichCovering
      fun i ↦ ((SmFtSite.toSm S).map (f i)).left := by
    refine ⟨fun i ↦ inferInstanceAs (Etale (awayι V (a i)).hom.left), fun x ↦ ?_⟩
    obtain ⟨i, hi⟩ := h x
    obtain ⟨y, hy⟩ : x ∈ Set.range (awayι V (a i)).hom.left := by
      rw [range_awayι]
      exact hi
    exact ⟨i, y, hy, inferInstanceAs (IsIso ((awayι V (a i)).hom.left.residueFieldMap y))⟩
  refine GrothendieckTopology.superset_covering _ ?_ (ofArrows_mem_smNisnevichTopology _ hf)
  rintro Z r ⟨_, b, c, ⟨i⟩, rfl⟩
  exact ⟨_, f i, b, h₁ _ i (isUnit_pull_awayι _ _), rfl⟩

end AtlasOfSpheres

end
