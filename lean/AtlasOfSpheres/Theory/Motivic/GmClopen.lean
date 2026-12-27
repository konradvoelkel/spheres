import AtlasOfSpheres.Theory.Motivic.LocallyConstantSheaf

/-!
# Clopen parts of `𝔾ₘ × X`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The fibres of `𝔾ₘ × X ⟶ X` are connected and the unit section meets each of them, so a clopen
part of `𝔾ₘ × X` is determined by its intersection with the unit section, and a locally constant
function on `𝔾ₘ × X` by its restriction to the unit section. The proof is by idempotents, as for
the affine line (`GmSmashAffineLine.lean`): over a domain a Laurent polynomial that is idempotent
is `0` or `1`, and a reduced ring embeds into the product of its quotients by prime ideals.

## Main results

* `LaurentPolynomial.eq_zero_of_isIdempotentElem`: an idempotent Laurent polynomial over a reduced
  ring with value `0` at `1` is `0`.
* `eq_empty_of_isClopen_gm`: a clopen part of `𝔾ₘ × X` that does not meet the unit section is empty.
* `locallyConstantPresheaf.injective_map_gmUnit`: a locally constant function on `𝔾ₘ × V` is
  determined by its restriction to the unit section. So the `𝔾ₘ`-loops of a presheaf of groups of
  locally constant functions vanish.

## Generality

Reduced schemes `X` over any base; the last result for smooth schemes over a field.

## References

None was read for this file; the argument is ours (V5 of `research/lean-plan.md`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry
open LaurentPolynomial

noncomputable section

namespace AtlasOfSpheres

/-- *An idempotent Laurent polynomial over a reduced ring with value `0` at `1` is `0`.* -/
theorem _root_.LaurentPolynomial.eq_zero_of_isIdempotentElem {A : Type*} [CommRing A] [IsReduced A]
    {f : A[T;T⁻¹]} (hf : IsIdempotentElem f) (h : evalOne A f = 0) : f = 0 := by
  ext n
  refine eq_zero_of_forall_prime fun p hp ↦ ?_
  have : IsDomain (A ⧸ p) := Ideal.Quotient.isDomain p
  have h₀ : mapHom (Ideal.Quotient.mk p) f = 0 := by
    refine (IsIdempotentElem.iff_eq_zero_or_one.1 (hf.map _)).resolve_right fun h₁ ↦ ?_
    have := evalOne_mapHom (Ideal.Quotient.mk p) f
    rw [h₁, h, map_one, map_zero] at this
    exact one_ne_zero this
  rw [← coeff_mapHom, h₀]
  rfl

variable {S X : Scheme.{u}}

/-- An idempotent function on `𝔾ₘ × Spec A` with value `0` on the unit section is `0`, for a
reduced ring `A`. -/
lemma eq_zero_of_isIdempotentElem_gm_spec (A : CommRingCat.{u}) [IsReduced A] (f : Spec A ⟶ S)
    (e : Γ(pullback (gmScheme S).hom f, ⊤)) (he : IsIdempotentElem e)
    (h : (gmSec f).appTop e = 0) : e = 0 := by
  let ι := laurentIso A f
  let e' := ι.hom.appTop e
  let F : A[T;T⁻¹] := (Scheme.ΓSpecIso (laurentRing A)).hom e'
  let ε : laurentRing A ⟶ A := CommRingCat.ofHom (evalOne A)
  have h₁ : (Spec.map ε).appTop e' = 0 := by
    rw [← appTop_comp_apply, laurent_gmSec]
    exact h
  have h₂ : evalOne A F = 0 := by
    have := congrArg (fun φ ↦ φ.hom e') (Scheme.ΓSpecIso_naturality ε)
    simp only [CommRingCat.comp_apply] at this
    rw [h₁, map_zero] at this
    exact this.symm
  have hF : IsIdempotentElem F := (he.map ι.hom.appTop.hom).map _
  have h₃ : F = 0 := LaurentPolynomial.eq_zero_of_isIdempotentElem hF h₂
  have h₄ : e' = 0 := by
    rw [← Iso.hom_inv_id_apply (Scheme.ΓSpecIso (laurentRing A)) e']
    exact (congrArg _ h₃).trans (map_zero _)
  have h₅ : e = ι.inv.appTop e' := by
    rw [← appTop_comp_apply, ι.inv_hom_id, Scheme.Hom.id_appTop]
    rfl
  rw [h₅, h₄, map_zero]

/-- *An idempotent function on `𝔾ₘ × X` with value `0` on the unit section is `0`*, for a reduced
scheme `X`. -/
theorem eq_zero_of_isIdempotentElem_gm [AlgebraicGeometry.IsReduced X] (f : X ⟶ S)
    (e : Γ(pullback (gmScheme S).hom f, ⊤)) (he : IsIdempotentElem e)
    (h : (gmSec f).appTop e = 0) : e = 0 := by
  let 𝒰 := X.affineOpenCover
  let 𝒱 := 𝒰.openCover.pullback₁ (pullback.snd (gmScheme S).hom f)
  refine Scheme.OpenCover.ext_elem _ _ 𝒱 fun i ↦ ?_
  let g : Spec (𝒰.X i) ⟶ X := 𝒰.f i
  have hr : _root_.IsReduced (𝒰.X i) := by
    have : IsOpenImmersion g := 𝒰.map_prop i
    have := isReduced_of_isOpenImmersion g
    exact (affine_isReduced_iff _).1 this
  have e₁ : (gmMap (g ≫ f) f g rfl).appTop e = 0 := by
    refine eq_zero_of_isIdempotentElem_gm_spec _ _ _ (he.map _) ?_
    rw [← appTop_comp_apply, ← gmSec_naturality, appTop_comp_apply, h, map_zero]
  have sq : IsPullback (gmMap (g ≫ f) f g rfl) (pullback.snd _ _) (pullback.snd _ _) g := by
    refine IsPullback.of_right ?_ (gmMap_snd _ _ _ _)
      (IsPullback.of_hasPullback (gmScheme S).hom f)
    rw [gmMap_fst]
    exact IsPullback.of_hasPullback _ _
  let q : 𝒱.X i ≅ pullback (gmScheme S).hom (g ≫ f) :=
    (IsPullback.of_hasPullback (pullback.snd (gmScheme S).hom f) g).isoIsPullback _ _ sq
  have hq : q.hom ≫ gmMap (g ≫ f) f g rfl = 𝒱.f i := IsPullback.isoIsPullback_hom_fst _ _ _ _
  change (𝒱.f i).appTop e = (𝒱.f i).appTop 0
  rw [← hq, appTop_comp_apply, e₁, map_zero, map_zero]

/-- *A clopen part of `𝔾ₘ × X` that does not meet the unit section is empty*, for a reduced scheme
`X`. -/
theorem eq_empty_of_isClopen_gm [AlgebraicGeometry.IsReduced X] (f : X ⟶ S)
    {Z : Set ↥(pullback (gmScheme S).hom f)} (hZ : IsClopen Z) (h : gmSec f ⁻¹' Z = ∅) :
    Z = ∅ := by
  obtain ⟨e, he⟩ := exists_piecewise Z hZ 1 0
  have hidem : IsIdempotentElem e :=
    TopCat.Presheaf.section_ext (pullback (gmScheme S).hom f).sheaf _ _ _ fun x _ ↦ by
      change (pullback (gmScheme S).hom f).presheaf.germ ⊤ x trivial (e * e) =
        (pullback (gmScheme S).hom f).presheaf.germ ⊤ x trivial e
      rw [map_mul, he x]
      split_ifs <;> simp
  have h₀ : (gmSec f).appTop e = 0 := TopCat.Presheaf.section_ext X.sheaf _ _ _ fun x _ ↦ by
    change X.presheaf.germ ⊤ x trivial ((gmSec f).appTop e) = X.presheaf.germ ⊤ x trivial 0
    have hx : gmSec f x ∉ Z := fun hx ↦ (Set.ext_iff.1 h x).1 hx
    have hg := he (gmSec f x)
    rw [ite_eq_right hx, map_zero] at hg
    have := Scheme.Hom.germ_stalkMap_apply (gmSec f) ⊤ x trivial e
    rw [hg, map_zero] at this
    exact this.symm.trans (map_zero _).symm
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  have hx' := he x
  rw [ite_eq_left hx, eq_zero_of_isIdempotentElem_gm f e hidem h₀, map_zero, map_one] at hx'
  exact zero_ne_one hx'

/-- *A locally constant function on `𝔾ₘ × V` is determined by its restriction to the unit
section*, for `V` smooth over a field. -/
theorem locallyConstantPresheaf.injective_map_gmUnit {k : Type u} [Field k] {A : Type u}
    (V : SmFtSite (Spec (CommRingCat.of k))) :
    Function.Injective ((locallyConstantPresheaf _ A).map
      ((SmFtSite.gmUnit (Spec (CommRingCat.of k))).app V).op) := by
  intro s t h
  let s' : LocallyConstant ((SmFtSite.gmProd _).obj V).obj.left A := s
  let t' : LocallyConstant ((SmFtSite.gmProd _).obj V).obj.left A := t
  have : ∀ x, IsDomain (V.obj.left.presheaf.stalk x) := isDomain_stalk_of_smooth k V.str
  have : AlgebraicGeometry.IsReduced V.obj.left := isReduced_of_isReduced_stalk _
  have hZ : IsClopen {x | s' x ≠ t' x} := by
    have := (s'.isLocallyConstant.prodMk t'.isLocallyConstant).comp fun p : A × A ↦ p.1 = p.2
    convert (this.isClopen_fiber True).compl using 1
    ext x
    exact not_congr ⟨eq_true, of_eq_true⟩
  have hE := eq_empty_of_isClopen_gm V.str hZ <| Set.eq_empty_of_forall_notMem fun x hx ↦
    hx (LocallyConstant.congr_fun h x)
  refine LocallyConstant.ext fun x ↦ ?_
  by_contra hx
  exact (Set.ext_iff.1 hE x).1 hx

end AtlasOfSpheres

end
