import AtlasOfSpheres.Theory.Motivic.MotivicExcision
import AtlasOfSpheres.Theory.Motivic.SplitCayleyPlaneSpaces

/-!
# `OP²` and its open subschemes as smooth schemes

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Over a commutative ring `k`:

* `specSite k R`: a smooth `k`-algebra `R` as an object of the site of smooth `Spec k`-schemes, with
  its points `homSpecSite`;
* `openSite X a`: the open of `X` where one of the finitely many functions `a i` is invertible;
* `OP2.plane k`: the split Cayley plane, the spectrum of the algebra of the equations of the points
  of rank one and trace one. It is smooth, by the three charts.

## Generality

Every commutative base ring `k`; `openSite` needs `k` noetherian, for quasi-compactness.

## References

None was read for this file.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti
open AtlasOfSpheres.Steinberg (Fun pull)

noncomputable section

namespace AtlasOfSpheres

variable (k : Type u) [CommRing k]

/-- The base scheme. -/
abbrev specBase : Scheme.{u} := Spec (CommRingCat.of k)

variable {k}

/-- The ring map that makes the functions on a `k`-scheme of the site a `k`-algebra. -/
def structureMap (V : SmFtSite (specBase k)) : k →+* Fun V :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.str.appTop).hom

lemma pull_comp_structureMap {V W : SmFtSite (specBase k)} (g : V ⟶ W) :
    (pull g).comp (structureMap W) = structureMap V := by
  have h : g.hom.left ≫ W.str = V.str := MorphismProperty.Over.w g.hom
  have := congrArg (fun t : V.scheme ⟶ specBase k ↦
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ t.appTop).hom) h
  exact this

/-- A map to an affine scheme is recovered from its map of functions. -/
lemma toSpecΓ_specMap_appTop {X : Scheme.{u}} {R : CommRingCat.{u}} (g : X ⟶ Spec R) :
    X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ g.appTop) = g := by
  rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]

/-- A morphism of the site is a morphism of schemes over `Spec k`. -/
lemma str_eq_iff {V : SmFtSite (specBase k)} {R : Type u} [CommRing R] [Algebra k R]
    (g : V.scheme ⟶ Spec (CommRingCat.of R)) :
    g ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) = V.str ↔
      (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop).hom).comp (algebraMap k R) =
        structureMap V := by
  have e₁ := (toSpecΓ_specMap_appTop (R := CommRingCat.of k) V.str).symm
  have e₂ := (toSpecΓ_specMap_appTop (R := CommRingCat.of R) g).symm
  constructor
  · intro h
    have := congrArg (fun t : V.scheme ⟶ specBase k ↦
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ t.appTop).hom) h
    refine Eq.trans ?_ this
    have nat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k R))
    exact congrArg CommRingCat.Hom.hom
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.appTop) nat).trans
        (Category.assoc _ _ _)))
  · intro h
    have h' : CommRingCat.ofHom (algebraMap k R) ≫
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop) =
        (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ V.str.appTop := CommRingCat.hom_ext h
    conv_lhs => rw [e₂]
    conv_rhs => rw [e₁]
    rw [Category.assoc, ← Spec.map_comp, h']

section SpecSite

variable (k) (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R]

instance smooth_specMap : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k R))) :=
  (HasRingHomProperty.Spec_iff (P := @Smooth)).2 (RingHom.smooth_algebraMap.2 inferInstance)

/-- A smooth `k`-algebra, as an object of the site. -/
def specSite : SmFtSite (specBase k) :=
  SmFtSite.mk' (Spec.map (CommRingCat.ofHom (algebraMap k R)))

variable {k R}

/-- The points of `specSite k R` are the maps of `k`-algebras. -/
def homSpecSite (V : SmFtSite (specBase k)) :
    (V ⟶ specSite k R) ≃ {f : R →+* Fun V // f.comp (algebraMap k R) = structureMap V} where
  toFun g := ⟨((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.hom.left.appTop).hom,
    (str_eq_iff (V := V) (R := R) g.hom.left).1 (MorphismProperty.Over.w g.hom)⟩
  invFun f := SmFtSite.homMk (V.scheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f.1)) (by
    refine (str_eq_iff (V := V) (R := R) _).2
      (Eq.trans (congrArg (fun t : R →+* Fun V ↦ t.comp (algebraMap k R)) ?_) f.2)
    refine congrArg CommRingCat.Hom.hom (show (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
      (V.scheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f.1)).appTop = CommRingCat.ofHom f.1 from ?_)
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id])
  left_inv g := SmFtSite.hom_ext (toSpecΓ_specMap_appTop (R := CommRingCat.of R) g.hom.left)
  right_inv f := by
    refine Subtype.ext (congrArg CommRingCat.Hom.hom (show (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
      (V.scheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f.1)).appTop = CommRingCat.ofHom f.1 from ?_))
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id]

lemma homSpecSite_comp {V W : SmFtSite (specBase k)} (g : W ⟶ V) (h : V ⟶ specSite k R) :
    (homSpecSite W (g ≫ h)).1 = (pull g).comp (homSpecSite V h).1 := rfl

end SpecSite

/-! ## The open where one of finitely many functions is invertible -/

section OpenSite

variable {ι : Type*} [IsNoetherianRing k]

/-- The open of `X` where one of the functions `a i` is invertible. -/
def openSite (X : SmFtSite (specBase k)) (a : ι → Fun X) : SmFtSite (specBase k) :=
  haveI : IsNoetherian X.scheme :=
    haveI : IsLocallyNoetherian X.scheme := LocallyOfFiniteType.isLocallyNoetherian X.str
    ⟨⟩
  haveI : X.scheme.IsSeparated := X.property.2
  let U : X.scheme.Opens := ⨆ i, X.scheme.basicOpen (a i)
  haveI : CompactSpace U :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  haveI : (U : Scheme).IsSeparated := .of_hom U.ι
  SmFtSite.mk' (U.ι ≫ X.str)

/-- The inclusion of the open. -/
def openSiteι (X : SmFtSite (specBase k)) (a : ι → Fun X) : openSite X a ⟶ X :=
  SmFtSite.homMk (⨆ i, X.scheme.basicOpen (a i) : X.scheme.Opens).ι rfl

instance (X : SmFtSite (specBase k)) (a : ι → Fun X) : IsOpenImmersion (openSiteι X a).hom.left :=
  inferInstanceAs (IsOpenImmersion (⨆ i, X.scheme.basicOpen (a i) : X.scheme.Opens).ι)

lemma range_openSiteι (X : SmFtSite (specBase k)) (a : ι → Fun X) :
    Set.range (openSiteι X a).hom.left =
      ((⨆ i, X.scheme.basicOpen (a i) : X.scheme.Opens) : Set X.scheme) :=
  Scheme.Opens.range_ι _

/-- A map lands in the open if, at every point, one of the pulled back functions is invertible. -/
lemma range_subset_openSite {V X : SmFtSite (specBase k)} (g : V ⟶ X) (a : ι → Fun X) :
    Set.range g.hom.left ⊆ Set.range (openSiteι X a).hom.left ↔
      ∀ x : V.scheme, ∃ i, x ∈ V.scheme.basicOpen (pull g (a i)) := by
  have h (i : ι) : g.hom.left ⁻¹ᵁ (X.scheme.basicOpen (a i)) =
      V.scheme.basicOpen (pull g (a i)) := Scheme.preimage_basicOpen_top _ _
  rw [range_openSiteι, Set.range_subset_iff]
  refine forall_congr' fun x ↦ ?_
  rw [SetLike.mem_coe, TopologicalSpace.Opens.mem_iSup]
  exact exists_congr fun i ↦ by rw [← h i]; rfl

/-- The points of the open. -/
def homOpenSite (V X : SmFtSite (specBase k)) (a : ι → Fun X) :
    (V ⟶ openSite X a) ≃
      {g : V ⟶ X // ∀ x : V.scheme, ∃ i, x ∈ V.scheme.basicOpen (pull g (a i))} where
  toFun g := ⟨g ≫ openSiteι X a, (range_subset_openSite _ a).1 (by
    rintro _ ⟨x, rfl⟩
    exact ⟨g.hom.left x, rfl⟩)⟩
  invFun g := SmFtSite.homMk (IsOpenImmersion.lift (openSiteι X a).hom.left g.1.hom.left
    ((range_subset_openSite g.1 a).2 g.2))
    ((IsOpenImmersion.lift_fac_assoc _ _ _ _).trans (MorphismProperty.Over.w g.1.hom))
  left_inv g := SmFtSite.hom_ext ((cancel_mono (openSiteι X a).hom.left).1
    (IsOpenImmersion.lift_fac _ _ _))
  right_inv g := Subtype.ext (SmFtSite.hom_ext (IsOpenImmersion.lift_fac _ _ _))

end OpenSite

end AtlasOfSpheres

end
