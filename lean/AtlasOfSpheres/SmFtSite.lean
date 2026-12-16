import AtlasOfSpheres.SmoothNisnevich
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Sites.Big.Sheafify

/-!
# The site of smooth separated schemes of finite type, essentially small

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Morel–Voevodsky's unstable motivic homotopy theory over `S` lives on `Sm/S` of finite type, an
essentially small category: that is what the small object argument, and with it a model structure
or a localization with small hom-sets, needs. `SmFtSite S` is the full subcategory of `Sm/S`
(`SmSite S`) on the smooth `S`-schemes that are quasi-compact and separated, both as schemes (over
`Spec ℤ`). Over a quasi-compact and separated base such as `Spec k` these are exactly the smooth
separated `S`-schemes of finite type (smooth means locally of finite presentation; a morphism from a
quasi-compact scheme to a quasi-separated one is quasi-compact; for separatedness
`Scheme.isSeparated_iff_of_hom`), the category `Sm_k` of Asok and Fasel (arXiv:1209.5631v4).
Separated since 2026-12-15 (Konrad): the complex points of such a scheme are to be a Hausdorff
space, which the realizations need. Until then the site had the non-separated schemes too; that both
give the same homotopy sheaves is not formalized. Over a base that is not separated the condition is
not the one relative to `S`; the affine schemes are in the site over every base.

The essential smallness rests on `essentiallySmall_compactSpace_locallyOfFiniteType`: the
quasi-compact schemes locally of finite type over any scheme `X` form, up to isomorphism, a
`u`-small family. mathlib proves this for affine schemes (`essentiallySmall_costructuredArrow_Spec`)
and lists the quasi-compact case as a TODO. The proof: TauCeti gives a `u`-small family of rings `A i`
over `X` that represents every affine scheme locally of finite type over `X`
(`Scheme.exists_family_Spec_locallyOfFiniteType`); a quasi-compact `Y` has a finite affine open
cover, whose members are isomorphic to some `Spec (A i)`, and `Y` is the colimit of the multispan
of the cover (mathlib's gluing, `Scheme.Cover.fromGlued`). That multispan is determined by `u`-small
data (`AffineGlueDatum`): finitely many indices, an open of each `Spec (A i)` for each pair, and the
transition maps.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry


noncomputable section

namespace AtlasOfSpheres

/-- `u`-small data of a multispan of open subschemes of affine schemes from a family `A`. -/
structure AffineGlueDatum {ι : Type u} (A : ι → CommRingCat.{u}) : Type u where
  /-- The number of affine schemes. -/
  n : ℕ
  /-- Their members of the family. -/
  a : ULift.{u} (Fin n) → ι
  /-- The open part of the `i`-th one that is glued to the `j`-th. -/
  O : ∀ i _j : ULift.{u} (Fin n), (Spec (A (a i))).Opens
  /-- The transition maps. -/
  φ : ∀ i j : ULift.{u} (Fin n), (O i j).toScheme ⟶ Spec (A (a j))

namespace AffineGlueDatum

variable {ι : Type u} {A : ι → CommRingCat.{u}} (d : AffineGlueDatum A)

/-- The multispan of the datum. -/
def index : MultispanIndex (.prod (ULift.{u} (Fin d.n))) Scheme.{u} where
  left p := (d.O p.1 p.2).toScheme
  right i := Spec (A (d.a i))
  fst p := (d.O p.1 p.2).ι
  snd p := d.φ p.1 p.2

open Classical in
/-- The colimit of the multispan, where it exists. -/
def scheme : Scheme.{u} :=
  if h : HasColimit d.index.multispan then @colimit _ _ _ _ _ h else ⊥_ Scheme.{u}

end AffineGlueDatum

/-- The open cover of `Y` by a family of open immersions. -/
def coverOfOpenImmersions {Y : Scheme.{u}} {J : Type u} (X : J → Scheme.{u}) (f : ∀ i, X i ⟶ Y)
    [hf : ∀ i, IsOpenImmersion (f i)] (covers : ∀ y, ∃ i x, f i x = y) : Y.OpenCover :=
  Scheme.Cover.mkOfCovers J X f covers (fun i ↦ hf i)

set_option backward.isDefEq.respectTransparency.types false in
/-- A scheme with a finite cover by open immersions from affine schemes of the family is the
colimit of the multispan of a datum. -/
theorem AffineGlueDatum.exists_of_cover {Y : Scheme.{u}} {ι : Type u} {A : ι → CommRingCat.{u}}
    (n : ℕ) (a : ULift.{u} (Fin n) → ι) (f : ∀ i, Spec (A (a i)) ⟶ Y)
    [hf : ∀ i, IsOpenImmersion (f i)] (covers : ∀ y, ∃ i x, f i x = y) :
    ∃ d : AffineGlueDatum A, Nonempty (d.scheme ≅ Y) := by
  let O : ∀ i j, (Spec (A (a i))).Opens := fun i j ↦ (f i) ⁻¹ᵁ (f j).opensRange
  have hr : ∀ i j, Set.range (O i j).ι = Set.range (pullback.fst (f i) (f j)) := by
    intro i j
    rw [Scheme.Opens.range_ι, IsOpenImmersion.range_pullbackFst]
  let ψ : ∀ i j, (O i j).toScheme ≅ pullback (f i) (f j) := fun i j ↦
    IsOpenImmersion.isoOfRangeEq _ _ (hr i j)
  let φ : ∀ i j, (O i j).toScheme ⟶ Spec (A (a j)) := fun i j ↦ (ψ i j).hom ≫ pullback.snd _ _
  let 𝒱 := coverOfOpenImmersions (fun i ↦ Spec (A (a i))) f covers
  have hG : HasColimit 𝒱.gluedCover.diagram.multispan := inferInstance
  have hI : IsIso 𝒱.fromGlued := inferInstance
  refine ⟨⟨n, a, O, φ⟩, ?_⟩
  let α : (AffineGlueDatum.index ⟨n, a, O, φ⟩).multispan ≅ 𝒱.gluedCover.diagram.multispan :=
    NatIso.ofComponents
      (fun x ↦ match x with
        | .left p => ψ p.1 p.2
        | .right i => Iso.refl _)
      (by
        rintro (_ | _) (_ | _) (_ | _ | _)
        · simp
        · change (O _ _).ι ≫ 𝟙 _ = (ψ _ _).hom ≫ pullback.fst (f _) (f _)
          simp [ψ]
        · change ((ψ _ _).hom ≫ pullback.snd _ _) ≫ 𝟙 _ =
            (ψ _ _).hom ≫ (pullbackSymmetry (f _) (f _)).hom ≫ pullback.fst (f _) (f _)
          simp
        · simp)
  -- the instances for the glued cover are passed by hand: instance search does not see through
  -- `Scheme.Cover.gluedCover` to the index shape of the datum
  have hF : HasColimit (AffineGlueDatum.index ⟨n, a, O, φ⟩).multispan :=
    @hasColimit_of_iso _ _ _ _ _ _ hG α
  have e : AffineGlueDatum.scheme ⟨n, a, O, φ⟩ =
      colimit (AffineGlueDatum.index ⟨n, a, O, φ⟩).multispan := by
    rw [AffineGlueDatum.scheme, dite_eq_left_of_eq_true (eq_true hF)]
  exact ⟨eqToIso e ≪≫ @HasColimit.isoOfNatIso _ _ _ _ _ _ hF hG α ≪≫ @asIso _ _ _ _ _ hI⟩

/-- Every quasi-compact scheme locally of finite type over `X` is the scheme of a datum over a
family of affine schemes that represents the affine schemes locally of finite type over `X`. -/
theorem exists_affineGlueDatum {X : Scheme.{u}} {ι : Type u} {A : ι → CommRingCat.{u}}
    (fA : ∀ i, Spec (A i) ⟶ X)
    (hA : ∀ (B : CommRingCat.{u}) (b : Spec B ⟶ X), LocallyOfFiniteType b →
      ∃ (i : ι) (g : Spec B ≅ Spec (A i)), g.hom ≫ fA i = b)
    (Y : Scheme.{u}) [CompactSpace Y] (g : Y ⟶ X) [LocallyOfFiniteType g] :
    ∃ d : AffineGlueDatum A, Nonempty (d.scheme ≅ Y) := by
  let 𝒰 := Y.affineCover.finiteSubcover
  let σ : ULift.{u} (Fin (Fintype.card 𝒰.I₀)) ≃ 𝒰.I₀ :=
    Equiv.ulift.trans (Fintype.equivFin _).symm
  have key : ∀ k : 𝒰.I₀, ∃ i, Nonempty (𝒰.X k ≅ Spec (A i)) := by
    intro k
    have : IsAffine (𝒰.X k) := by dsimp [𝒰]; infer_instance
    obtain ⟨i, e, -⟩ := hA _ ((𝒰.X k).isoSpec.inv ≫ 𝒰.f k ≫ g) inferInstance
    exact ⟨i, ⟨(𝒰.X k).isoSpec ≪≫ e⟩⟩
  choose a e using key
  refine AffineGlueDatum.exists_of_cover _ (a ∘ σ) (fun i ↦ (e (σ i)).some.inv ≫ 𝒰.f (σ i))
    (hf := fun i ↦ inferInstance) fun y ↦ ?_
  obtain ⟨k, z, rfl⟩ := 𝒰.exists_eq y
  obtain ⟨i, rfl⟩ := σ.surjective k
  exact ⟨i, (e (σ i)).some.hom z, by simp⟩

/-- Quasi-compact schemes locally of finite type over a scheme `X` form, up to isomorphism, a
`u`-small family (Mathlib has this for affine schemes, `essentiallySmall_costructuredArrow_Spec`,
and lists the quasi-compact case as a TODO). -/
theorem essentiallySmall_compactSpace_locallyOfFiniteType (X : Scheme.{u}) :
    ObjectProperty.EssentiallySmall.{u}
      (fun Y : Scheme.{u} ↦ CompactSpace Y ∧ ∃ g : Y ⟶ X, LocallyOfFiniteType g) := by
  obtain ⟨ι, A, fA, -, hA⟩ := Scheme.exists_family_Spec_locallyOfFiniteType X
  refine .of_le (Q := (ObjectProperty.ofObj (AffineGlueDatum.scheme (A := A))).isoClosure) ?_
  rintro Y ⟨hY, g, hg⟩
  obtain ⟨d, ⟨e⟩⟩ := exists_affineGlueDatum fA hA Y g
  exact ⟨_, ⟨d⟩, ⟨e.symm⟩⟩

/-- A scheme with a separated morphism to a separated scheme is separated. -/
theorem _root_.AlgebraicGeometry.Scheme.IsSeparated.of_hom {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsSeparated f] [Y.IsSeparated] : X.IsSeparated :=
  ⟨by rw [← terminal.comp_from f]; infer_instance⟩

/-- Over a separated base, a scheme is separated if and only if its structure morphism is. -/
theorem _root_.AlgebraicGeometry.Scheme.isSeparated_iff_of_hom {X S : Scheme.{u}} (f : X ⟶ S)
    [S.IsSeparated] : X.IsSeparated ↔ IsSeparated f :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ .of_hom f⟩

/-- The smooth `S`-schemes with quasi-compact and separated total space: for a quasi-compact and
separated base such as `Spec k`, the smooth separated `S`-schemes of finite type, the site of
Morel–Voevodsky. -/
abbrev SmFtSite (S : Scheme.{u}) : Type (u + 1) :=
  ObjectProperty.FullSubcategory (C := SmSite S) fun U ↦ CompactSpace U.left ∧ U.left.IsSeparated

/-- The inclusion into all smooth `S`-schemes. -/
abbrev SmFtSite.toSm (S : Scheme.{u}) : SmFtSite S ⥤ SmSite S := ObjectProperty.ι _

instance (S : Scheme.{u}) : EssentiallySmall.{u} (SmFtSite S) := by
  refine EssentiallySmall.of_functor.{u} (SmFtSite.toSm S ⋙ MorphismProperty.Over.forget _ _ _ ⋙
    Over.forget S) ?_ fun Z ↦ ?_
  · have h := essentiallySmall_compactSpace_locallyOfFiniteType S
    refine ObjectProperty.EssentiallySmall.of_le.{u} (Q := ObjectProperty.isoClosure
      (C := Scheme.{u}) fun Y ↦ CompactSpace Y ∧ ∃ g : Y ⟶ S, LocallyOfFiniteType g) ?_
    rintro Y ⟨U, ⟨e⟩⟩
    have : Smooth U.obj.hom := U.obj.prop
    exact ⟨U.obj.left, ⟨U.property.1, U.obj.hom, inferInstance⟩, ⟨e.symm⟩⟩
  · let obj : {g : Z ⟶ S // Smooth g ∧ CompactSpace Z ∧ Z.IsSeparated} → SmFtSite S :=
      fun g ↦ ⟨MorphismProperty.Over.mk ⊤ g.1 g.2.1, g.2.2⟩
    have : ObjectProperty.Small.{u} (ObjectProperty.ofObj obj) := inferInstance
    refine ObjectProperty.EssentiallySmall.of_le.{u}
      (Q := (ObjectProperty.ofObj obj).isoClosure) ?_
    rintro U ⟨e⟩
    change U.obj.left ≅ Z at e
    have : CompactSpace U.obj.left := U.property.1
    have : U.obj.left.IsSeparated := U.property.2
    have : Smooth U.obj.hom := U.obj.prop
    have hZ : CompactSpace Z := (Scheme.homeoOfIso e).compactSpace
    refine ⟨_, ⟨⟨e.inv ≫ U.obj.hom, inferInstance, hZ, .of_hom e.inv⟩⟩, ⟨?_⟩⟩
    exact (ObjectProperty.fullyFaithfulι _).preimageIso
      (MorphismProperty.Over.isoMk e (by simp [obj, MorphismProperty.Over.mk]))

end AtlasOfSpheres

end
