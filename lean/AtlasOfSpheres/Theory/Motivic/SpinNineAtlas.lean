import AtlasOfSpheres.Theory.Motivic.MotivicSpin
import AtlasOfSpheres.Theory.Motivic.SpinNineGroup
import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.IsometryEquiv

/-!
# The atlas's split spin group of rank nine is the stabilizer of a point of the octonionic plane

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.
## Main definitions and results

* `splitSpin_eq`: the atlas's group `splitSpin R n` (`MotivicSpin.lean`) is TauCeti's
  `CliffordAlgebra.normOneSpinGroup` of the atlas's split form, for every `n` and every commutative
  ring `R`.
* `splitSpinEquiv A`: for `n = 9` it is isomorphic to `Spin9 A` (`SpinNineGroup.lean`), by the
  isometry `splitIsometry A` that orders the coordinates of the form; `splitSpinEquiv_map`:
  naturally in `A`.
* `spinFunctorIsoStab`: *the functor `spinFunctor 9` of the atlas is isomorphic to the stabilizer of
  the base point of the split octonionic plane* in the automorphisms of the split Albert algebra, as
  functors from commutative rings to groups.
* `spinSpaceIsoStab S`: so the pointed motivic space `grpSpace S (spinFunctor 9)`, which the
  motivic statements of the atlas on `Spin₉` are about, is the one of the stabilizer, over every base `S`.
* `existsUnique_of_splitSpin_invariant`: *the plane is the Nisnevich sheaf quotient of `OP2.F4` by
  the atlas's `Spin₉`*, on the smooth, quasi-compact, separated `S`-schemes, for every scheme `S`.

## What is not proved

`OP2.F4` is the group of the linear automorphisms of the split Albert algebra that preserve the unit
and the adjoint. The atlas's `f4Functor` (`MotivicExceptional.lean`) is the Chevalley group of type
F₄. That the two are isomorphic is not proved, so nothing here is about the statements of the atlas
on `F₄`. No homotopy sheaf is computed.

## Generality

Every commutative ring and every scheme, `2` invertible or not.

## References

None was read for this file.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite TauCeti CliffordAlgebra
open QuadraticForm (baseChangeForm)
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh

noncomputable section

namespace AtlasOfSpheres

/-- *The atlas's split spin group is TauCeti's spin group of the same form.* -/
theorem splitSpin_eq (R : Type u) [CommRing R] (n : ℕ) :
    splitSpin R n = normOneSpinGroup (splitForm R n) := by
  ext x
  rw [mem_normOneSpinGroup_iff, mem_specialCliffordGroup_iff_conj]
  constructor
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    refine ⟨⟨h₀, fun m ↦ ?_, fun m ↦ ?_⟩, ?_⟩
    · obtain ⟨w, hw⟩ := h₁ m
      exact ⟨w, by rw [hw, mul_assoc, x.mul_inv, mul_one]⟩
    · obtain ⟨w, hw⟩ := h₂ m
      exact ⟨w, by rw [mul_assoc, hw, ← mul_assoc, x.inv_mul, one_mul]⟩
    · rw [← Units.inv_eq_of_mul_eq_one_right h₃, x.inv_mul]
  · rintro ⟨⟨h₀, h₁, h₂⟩, h₃⟩
    refine ⟨h₀, fun m ↦ ?_, fun m ↦ ?_, ?_⟩
    · obtain ⟨w, hw⟩ := h₁ m
      exact ⟨w, by rw [hw, mul_assoc, x.inv_mul, mul_one]⟩
    · obtain ⟨w, hw⟩ := h₂ m
      exact ⟨w, by rw [hw, ← mul_assoc, ← mul_assoc, x.mul_inv, one_mul]⟩
    · rw [← Units.inv_eq_of_mul_eq_one_left h₃, x.mul_inv]

namespace OP2

/-! ## The coordinates of the form -/

section Ring

variable (A : Type u) [CommRing A]

/-- The coordinates of `x₀ x₈ + x₁ x₇ + x₂ x₆ + x₃ x₅ + x₄²`, as four hyperbolic planes and a
line. -/
def splitCoord : (Fin 9 → A) ≃ₗ[A] SplitModule A 9 where
  toFun x := (fun i ↦ x ⟨i, by omega⟩, fun i ↦ x ⟨8 - i, by omega⟩, fun _ ↦ x 4)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ![v.1 ⟨0, by decide⟩, v.1 ⟨1, by decide⟩, v.1 ⟨2, by decide⟩, v.1 ⟨3, by decide⟩,
    v.2.2 ⟨0, by decide⟩, v.2.1 ⟨3, by decide⟩, v.2.1 ⟨2, by decide⟩, v.2.1 ⟨1, by decide⟩,
    v.2.1 ⟨0, by decide⟩]
  left_inv x := funext fun i ↦ by fin_cases i <;> rfl
  right_inv v := by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
    · change Fin 4 at i
      fin_cases i <;> rfl
    · change Fin 4 at i
      fin_cases i <;> rfl
    · change Fin 1 at i
      fin_cases i
      rfl

/-- The split form of rank nine of TauCeti and the one of the atlas are isometric. -/
def splitIsometry : (baseChangeForm q9 A).IsometryEquiv (splitForm A 9) where
  toLinearEquiv := splitCoord A
  map_app' x := by
    rw [q9_eq, splitForm_apply, QuadraticForm.splitForm_apply]
    change (∑ i : Fin 4, x ⟨i, _⟩ * x ⟨8 - i, _⟩) + ∑ _j : Fin 1, x 4 * x 4 = _
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [Fin.rev, Fin.ext_iff]
    ring

/-- *The spin group of the atlas, for `n = 9`, is `Spin9`.* -/
def splitSpinEquiv : Spin9 A ≃* splitSpin A 9 :=
  (splitIsometry A).normOneSpinGroupEquiv.trans (MulEquiv.subgroupCongr (splitSpin_eq A 9).symm)

variable {A}

lemma splitSpinEquiv_coe (x : Spin9 A) :
    ((splitSpinEquiv A x).1 : SplitClifford A 9) =
      equivOfIsometry (splitIsometry A) (x.1 : CliffordAlgebra _) := rfl

variable {B : Type u} [CommRing B] (f : A →+* B)

/-- The isometry is compatible with base change, on the Clifford algebras. -/
lemma equivOfIsometry_map (c : CliffordAlgebra (baseChangeForm q9 A)) :
    equivOfIsometry (splitIsometry B) (baseChangeFormMap q9 f.toIntAlgHom c) =
      cliffordMap 9 f (equivOfIsometry (splitIsometry A) c) := by
  induction c using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [baseChangeFormMap_algebraMap, AlgEquiv.commutes, AlgEquiv.commutes, cliffordMap_algebraMap]
    rfl
  | ι m =>
    rw [baseChangeFormMap_ι, equivOfIsometry_apply, equivOfIsometry_apply, map_apply_ι,
      map_apply_ι, cliffordMap_ι]
    rfl
  | mul a b ha hb => simp only [map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- *The isomorphism with the spin group of the atlas is natural.* -/
theorem splitSpinEquiv_map (x : Spin9 A) :
    splitSpinEquiv B (Spin9.map f x) = splitSpinMap 9 f (splitSpinEquiv A x) :=
  Subtype.ext (Units.ext (equivOfIsometry_map f x.1))

end Ring

/-! ## The functors -/

/-- The automorphisms of the split Albert algebra, as a functor on commutative rings. -/
def albertFunctor : CommRingCat.{u} ⥤ GrpCat.{u} where
  obj R := GrpCat.of (F4 R)
  map f := GrpCat.ofHom (F4.map f.hom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext F4.map_id)
  map_comp f g := GrpCat.hom_ext (MonoidHom.ext fun x ↦ (F4.map_map f.hom g.hom x).symm)

/-- The stabilizer of the base point of the plane, as a functor on commutative rings. -/
def stabFunctor : CommRingCat.{u} ⥤ GrpCat.{u} where
  obj R := GrpCat.of (stabE R)
  map f := GrpCat.ofHom (stabMap f.hom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun x ↦ Subtype.ext (F4.map_id x.1))
  map_comp f g := GrpCat.hom_ext (MonoidHom.ext fun x ↦
    Subtype.ext (F4.map_map f.hom g.hom x.1).symm)

/-- The inclusion of the stabilizer. -/
def stabToAlbert : stabFunctor.{u} ⟶ albertFunctor.{u} where
  app R := GrpCat.ofHom (stabE R).subtype

/-- The spin group of the atlas and the stabilizer, over one ring. -/
def splitSpinStabEquiv (A : Type u) [CommRing A] : splitSpin A 9 ≃* stabE A :=
  (splitSpinEquiv A).symm.trans (spinStabEquiv A)

lemma splitSpinStabEquiv_map {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (x : splitSpin A 9) :
    splitSpinStabEquiv B (splitSpinMap 9 f x) = stabMap f (splitSpinStabEquiv A x) := by
  obtain ⟨y, rfl⟩ := (splitSpinEquiv A).surjective x
  simp only [splitSpinStabEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rw [← splitSpinEquiv_map, MulEquiv.symm_apply_apply, spinStabEquiv_map]

lemma splitSpinStabEquiv_comp {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    (splitSpinStabEquiv B).toMonoidHom.comp (splitSpinMap 9 f) =
      (stabMap f).comp (splitSpinStabEquiv A).toMonoidHom :=
  MonoidHom.ext (splitSpinStabEquiv_map f)

/-- *The atlas's `Spin₉` is the stabilizer of the base point of the split octonionic plane*, as
functors from commutative rings to groups. -/
def spinFunctorIsoStab : spinFunctor.{u} 9 ≅ stabFunctor.{u} :=
  NatIso.ofComponents (fun R ↦ (splitSpinStabEquiv R).toGrpIso) fun {R T} f ↦ by
    change GrpCat.ofHom (splitSpinMap 9 f.hom) ≫ GrpCat.ofHom (splitSpinStabEquiv T).toMonoidHom =
      GrpCat.ofHom (splitSpinStabEquiv R).toMonoidHom ≫ GrpCat.ofHom (stabMap f.hom)
    rw [← GrpCat.ofHom_comp, ← GrpCat.ofHom_comp, splitSpinStabEquiv_comp]

/-- The pointed motivic space of the atlas's `Spin₉` is the one of the stabilizer, over every
base. -/
def spinSpaceIsoStab (S : Scheme.{u}) :
    grpSpace S (spinFunctor 9) ≅ grpSpace S stabFunctor :=
  grpSpaceIso S spinFunctorIsoStab

/-- The atlas's `Spin₉` in the automorphisms of the split Albert algebra. -/
def splitSpinToF4 (A : Type u) [CommRing A] : splitSpin A 9 →* F4 A :=
  (stabE A).subtype.comp (splitSpinStabEquiv A).toMonoidHom

/-- It is the map of functors through the stabilizer. -/
lemma spinFunctorIsoStab_hom_app (R : CommRingCat.{u}) :
    (spinFunctorIsoStab.hom ≫ stabToAlbert).app R = GrpCat.ofHom (splitSpinToF4 R) := rfl

lemma splitSpinToF4_splitSpinEquiv {A : Type u} [CommRing A] (x : Spin9 A) :
    splitSpinToF4 A (splitSpinEquiv A x) = spinToF4 A x :=
  congrArg (fun y ↦ (spinStabEquiv A y).1) ((splitSpinEquiv A).symm_apply_apply x)

/-- The image is the stabilizer. -/
theorem range_splitSpinToF4 (A : Type u) [CommRing A] : (splitSpinToF4 A).range = stabE A := by
  rw [← range_spinToF4]
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (splitSpinEquiv A).surjective x
    exact ⟨y, (splitSpinToF4_splitSpinEquiv y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, splitSpinToF4_splitSpinEquiv y⟩

/-! ## The plane as a quotient by the spin group of the atlas -/

/-- *The split octonionic plane is the Nisnevich sheaf quotient of `OP2.F4` by the atlas's
`Spin₉`*, over every scheme `S`: it is a Nisnevich sheaf (`isSheaf_op2Pts`), and a map from `OP2.F4`
to a Nisnevich sheaf that is invariant under right multiplication by `splitSpin _ 9` factors
uniquely through `g ↦ g E`. -/
theorem existsUnique_of_splitSpin_invariant {S : Scheme.{u}} {G : Pts S}
    (hG : Presheaf.IsSheaf (ftNisnevichTopology S) G) (k : f4Pts S ⟶ G)
    (hk : ∀ (V : (SmFtSite S)ᵒᵖ) (g : F4 (Fun V.unop)) (x : splitSpin (Fun V.unop) 9),
      k.app V (g * splitSpinToF4 _ x) = k.app V g) :
    ∃! h : op2Pts S ⟶ G, f4ToPlane S ≫ h = k :=
  existsUnique_of_spin_invariant hG k fun V g x ↦ by
    rw [← splitSpinToF4_splitSpinEquiv]
    exact hk V g _

end OP2

end AtlasOfSpheres

end
