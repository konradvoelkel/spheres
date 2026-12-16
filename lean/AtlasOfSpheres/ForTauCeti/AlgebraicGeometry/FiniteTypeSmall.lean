/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import Mathlib.AlgebraicGeometry.Gluing
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheafify

/-!
# Quasi-compact schemes locally of finite type over a base are essentially small

The quasi-compact schemes locally of finite type over a scheme `X : Scheme.{u}` form, up to
isomorphism, a `u`-small family
(`AlgebraicGeometry.Scheme.essentiallySmall_compactSpace_locallyOfFiniteType`).

`Scheme.exists_family_Spec_locallyOfFiniteType` gives a `u`-small family of rings `A i` over `X`
that represents every affine scheme locally of finite type over `X`. A quasi-compact `Y` has a
finite affine open cover, whose members are isomorphic to some `Spec (A i)`, and `Y` is the colimit
of the multispan of the cover (`Scheme.Cover.fromGlued`). That multispan is determined by `u`-small
data (`Scheme.AffineGlueDatum`): finitely many indices, an open subset of each `Spec (A i)` for each
pair, and the transition maps.
-/

@[expose] public section

universe u

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry.Scheme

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
        · exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
            ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
              (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm)))
        · change (O _ _).ι ≫ 𝟙 _ = (ψ _ _).hom ≫ pullback.fst (f _) (f _)
          simp [ψ]
        · change ((ψ _ _).hom ≫ pullback.snd _ _) ≫ 𝟙 _ =
            (ψ _ _).hom ≫ (pullbackSymmetry (f _) (f _)).hom ≫ pullback.fst (f _) (f _)
          simp
        · exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
            ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
              (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm))))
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

end AlgebraicGeometry.Scheme
