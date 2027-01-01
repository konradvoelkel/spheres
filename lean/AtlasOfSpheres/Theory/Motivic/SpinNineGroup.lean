import AtlasOfSpheres.Theory.Motivic.OctonionicPlaneSheaf
import AtlasOfSpheres.Theory.Motivic.SpinNineClifford
import AtlasOfSpheres.Theory.Motivic.SpinNineExtend
import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.Norm
import TauCeti.RepresentationTheory.Spin.Polarization.Split.Nondegenerate

/-!
# The split octonionic plane as a quotient by the spin group of rank nine

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.
## Main definitions and results

* `Spin9 A`: the spin group of the split form `x₀ x₈ + x₁ x₇ + x₂ x₆ + x₃ x₅ + x₄²` over `A`,
  TauCeti's `CliffordAlgebra.normOneSpinGroup`; `Spin9.map`, its base change.
* `spinStabEquiv A`: *the spin group `Spin9 A` is isomorphic to the stabilizer `stabE A` of the base
  point of the plane in the automorphisms `F4 A` of the split Albert algebra*, for every commutative
  ring `A`. `spinStabEquiv_map`: naturally in `A`.
* `spinSchemeEquiv`: the same for the `A`-points of the group scheme `Spin(q)` of TauCeti
  (`TauCeti.GeneralSpin.spinGroupScheme`) of the split form `q` of rank nine over `ℤ`, with
  `spinSchemeEquiv_map` for the naturality. So *the stabilizer is the group scheme `Spin₉` over
  `ℤ`*.
* `spinToF4 A`: the embedding of `Spin9 A` in `F4 A`, with image the stabilizer
  (`range_spinToF4`).
* `existsUnique_of_spin_invariant`: *the plane is the Nisnevich sheaf quotient of `F4` by `Spin9`*,
  on the smooth, quasi-compact, separated `S`-schemes, for every scheme `S`: every map from `F4` to
  a Nisnevich sheaf that is invariant under right multiplication by `Spin9` factors uniquely through
  the map `g ↦ g E` to the plane.

## Which spin group this is

An element of `Spin9 A` is an even unit `x` of the Clifford algebra over `A` with `x V x⁻¹ = V` for
the space `V` of vectors and `reverse x * x = 1`. The definition is TauCeti's, after B. Conrad's
*Reductive group schemes*, and right in characteristic `2`. That this group scheme is smooth,
connected and simply connected is not proved here, and neither is that `F4` is the split group of
type F₄ (see `SplitAlbertAutomorphisms.lean`).

The atlas's own `splitSpin R 9` (`MotivicSpin.lean`) has the same definition for the same form in
other coordinates; `SpinNineAtlas.lean` proves that the two functors are isomorphic.

## Generality

Every commutative ring and every scheme, `2` invertible or not.

## References

None was read for this file. TauCeti cites B. Conrad for its definition of the group scheme.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite TauCeti CliffordAlgebra
open QuadraticForm (baseChangeForm)
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh

noncomputable section

namespace AtlasOfSpheres.OP2

/-! ## Base change of pairs of octonions -/

section Map

variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)

/-- Base change of a pair. -/
def mapP (w : Pairs A) : Pairs B := (Octonion.map f w.1, Octonion.map f w.2)

lemma mapP_add (w w' : Pairs A) : mapP f (w + w') = mapP f w + mapP f w' :=
  Prod.ext (map_add (Octonion.map f) _ _) (map_add (Octonion.map f) _ _)

lemma mapP_smul (a : A) (w : Pairs A) : mapP f (a • w) = f a • mapP f w :=
  Prod.ext (Octonion.map_smul f _ _) (Octonion.map_smul f _ _)

lemma map_octE (j : Fin 8) : Octonion.map f (octE j) = octE j := by
  refine oct_ext ?_ ?_ (fun i ↦ ?_) fun i ↦ ?_ <;> fin_cases j <;> (try fin_cases i) <;>
    simp [octE]

/-- Linear maps that agree on the pairs defined over `A` are equal. -/
lemma pairs_ext {M : Type*} [AddCommGroup M] [Module B M] {g h : Pairs B →ₗ[B] M}
    (e : ∀ w : Pairs A, g (mapP f w) = h (mapP f w)) : g = h := by
  have e₁ (j) : g (octE j, 0) = h (octE j, 0) := by
    have := e (octE j, 0)
    rwa [show mapP f (octE j, 0) = (octE j, 0) from
      Prod.ext (map_octE f j) (map_zero (Octonion.map f))] at this
  have e₂ (j) : g (0, octE j) = h (0, octE j) := by
    have := e (0, octE j)
    rwa [show mapP f (0, octE j) = (0, octE j) from
      Prod.ext (map_zero (Octonion.map f)) (map_octE f j)] at this
  refine LinearMap.ext fun w ↦ ?_
  have hw : w = ∑ j, normB (octE' j) w.1 • ((octE j, 0) : Pairs B) +
      ∑ j, normB (octE' j) w.2 • ((0, octE j) : Pairs B) := by
    refine Prod.ext ?_ ?_
    · simpa [Prod.fst_sum] using (sum_octE w.1).symm
    · simpa [Prod.snd_sum] using (sum_octE w.2).symm
  rw [hw]
  simp only [map_add, map_sum, map_smul, e₁, e₂]

lemma act_mapP (m : Fin 9 → A) (w : Pairs A) :
    act (v9 (vec (f ∘ m))) (mapP f w) = mapP f (act (v9 (vec m)) w) := by
  have hv : vec (f ∘ m) = (f (vec m).1, Octonion.map f (vec m).2) := by
    refine Prod.ext rfl (oct_ext rfl rfl (fun j ↦ ?_) fun j ↦ ?_) <;> fin_cases j
    exacts [rfl, rfl, rfl, (map_neg f _).symm, (map_neg f _).symm, (map_neg f _).symm]
  rw [act_apply, act_apply, hv]
  simp only [v9_apply, mapP]
  refine Prod.ext ?_ ?_
  · change _ = Octonion.map f (_ - _)
    rw [map_sub, Octonion.map_smul, ← map_mul, conj_map]
  · change _ = Octonion.map f (_ - _)
    rw [map_sub, Octonion.map_smul, map_neg]
    dsimp only
    rw [← map_mul, conj_map]

/-- Base change of the stabilizer. -/
def stabMap : stabE A →* stabE B :=
  ((F4.map f).comp (stabE A).subtype).codRestrict _ fun g ↦ stabE_le_comap f g.2

lemma stabMap_coe (g : stabE A) : (stabMap f g).1 = F4.map f g.1 := rfl

lemma join_map (w : Pairs A) : join (0 : B) 0 (mapP f w) = OP2.map f (join 0 0 w) := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i
  exacts [(map_zero f).symm, (map_zero f).symm, (map_zero f).symm, rfl,
    (map_zero (Octonion.map f)).symm, rfl]

lemma resE_map (g : stabE A) (w : Pairs A) :
    (resE (stabMap f g)).1 (mapP f w) = mapP f ((resE g).1 w) := by
  rw [resE_apply, resE_apply, join_map, stabMap_coe, F4.map_apply]
  rfl

end Map

/-! ## The spin group and the stabilizer -/

/-- The split form of rank nine over the integers. -/
abbrev q9 : QuadraticForm ℤ (Fin 9 → ℤ) := QuadraticForm.splitForm ℤ 9

section Ring

variable (A : Type u) [CommRing A]

/-- *The spin group of the split form of rank nine* with values in `A`. -/
abbrev Spin9 : Type _ := normOneSpinGroup (baseChangeForm q9 A)

lemma q9_eq : baseChangeForm q9 A = QuadraticForm.splitForm A 9 :=
  QuadraticForm.baseChangeForm_splitForm ℤ 9 A

/-- *The spin group is the stabilizer of the base point of the plane*, over every commutative
ring. -/
def spinStabEquiv : Spin9 A ≃* stabE A := (spinVecEquiv (q9_eq A)).trans (stabEquiv A).symm

/-- The spin group, embedded in the automorphisms of the split Albert algebra. -/
def spinToF4 : Spin9 A →* F4 A := (stabE A).subtype.comp (spinStabEquiv A).toMonoidHom

lemma spinToF4_injective : Function.Injective (spinToF4 A) :=
  Subtype.val_injective.comp (spinStabEquiv A).injective

/-- *The image of the spin group is the stabilizer.* -/
theorem range_spinToF4 : (spinToF4 A).range = stabE A := by
  ext g
  constructor
  · rintro ⟨x, rfl⟩
    exact (spinStabEquiv A x).2
  · intro h
    exact ⟨(spinStabEquiv A).symm ⟨g, h⟩,
      congrArg Subtype.val ((spinStabEquiv A).apply_symm_apply ⟨g, h⟩)⟩

variable {A}

lemma resE_spinStabEquiv (x : Spin9 A) :
    resE (spinStabEquiv A x) = spinVecEquiv (q9_eq A) x :=
  (stabEquiv A).apply_symm_apply _

variable {B : Type u} [CommRing B] (f : A →+* B)

/-- The base change of the Clifford algebras is compatible with the action on the pairs. -/
lemma cl_map (c : CliffordAlgebra (baseChangeForm q9 A)) (w : Pairs A) :
    cl (q9_eq B) (baseChangeFormMap q9 f.toIntAlgHom c) (mapP f w) =
      mapP f (cl (q9_eq A) c w) := by
  induction c using CliffordAlgebra.induction generalizing w with
  | algebraMap r =>
    rw [baseChangeFormMap_algebraMap, AlgHom.commutes, AlgHom.commutes,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, mapP_smul]
    rfl
  | ι m =>
    rw [baseChangeFormMap_ι, cl_ι, cl_ι]
    exact act_mapP f m w
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul]
    exact (congrArg _ (hb w)).trans (ha _)
  | add a b ha hb =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb, mapP_add]

/-- The element of the spin group over `B` that corresponds to the base change in `F4` is the base
change in the Clifford algebra. -/
lemma map_eq (x : Spin9 A) :
    Units.map (baseChangeFormMap q9 f.toIntAlgHom : CliffordAlgebra (baseChangeForm q9 A) →*
      CliffordAlgebra (baseChangeForm q9 B)) x.1 =
      ((spinStabEquiv B).symm (stabMap f (spinStabEquiv A x))).1 := by
  set y := (spinStabEquiv B).symm (stabMap f (spinStabEquiv A x)) with hy
  refine Units.ext (cl_injOn_even (q9_eq B)
    (baseChangeFormMap_mem_evenOdd f.toIntAlgHom (even_of_mem x.2)) (even_of_mem y.2)
    (pairs_ext f fun w ↦ ?_))
  refine (cl_map f _ w).trans ?_
  have h₁ : cl (q9_eq A) (x.1 : CliffordAlgebra _) w = (resE (spinStabEquiv A x)).1 w := by
    rw [resE_spinStabEquiv]
    rfl
  have h₂ : cl (q9_eq B) (y.1 : CliffordAlgebra _) (mapP f w) =
      (resE (spinStabEquiv B y)).1 (mapP f w) := by
    rw [resE_spinStabEquiv]
    rfl
  rw [h₁, h₂, hy, MulEquiv.apply_symm_apply, resE_map]

/-- *Base change of the spin group*, by base change of the Clifford algebra. -/
def Spin9.map : Spin9 A →* Spin9 B :=
  ((Units.map (baseChangeFormMap q9 f.toIntAlgHom : CliffordAlgebra (baseChangeForm q9 A) →*
    CliffordAlgebra (baseChangeForm q9 B))).comp (normOneSpinGroup _).subtype).codRestrict _
      fun x ↦ by
        change Units.map _ x.1 ∈ _
        rw [map_eq]
        exact Subtype.property _

/-- *The isomorphism of the spin group with the stabilizer is natural.* -/
theorem spinStabEquiv_map (x : Spin9 A) :
    spinStabEquiv B (Spin9.map f x) = stabMap f (spinStabEquiv A x) := by
  have h : Spin9.map f x = _ := Subtype.ext (map_eq f x)
  rw [h, MulEquiv.apply_symm_apply]

theorem spinToF4_map (x : Spin9 A) : spinToF4 B (Spin9.map f x) = F4.map f (spinToF4 A x) :=
  congrArg Subtype.val (spinStabEquiv_map f x)

end Ring

/-! ## The group scheme over the integers -/

section GroupScheme

lemma q9_nondegenerate : QuadraticForm.IsDiscrNondegenerate q9 :=
  isDiscrNondegenerate_splitForm ℤ 9

variable {N : ℕ} (b : Module.Basis (Fin N) ℤ (CliffordAlgebra q9))

/-- *The points of the group scheme `Spin(q)` over `ℤ`, `q` the split form of rank nine, are the
stabilizer of the base point of the plane*, for every commutative ring `A`. -/
def spinSchemeEquiv (A : Type u) [CommRing A] :
    HopfAlgebra.points (R := ℤ)
      (H := GeneralSpin.spinCoordinateHopfAlgebra q9_nondegenerate b) (CommAlgCat.of ℤ A) ≃*
      stabE A :=
  (GeneralSpin.spinPointsMulEquiv q9_nondegenerate b A).trans (spinStabEquiv A)

/-- The isomorphism is natural in the ring. -/
theorem spinSchemeEquiv_map {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (p : HopfAlgebra.points (R := ℤ)
      (H := GeneralSpin.spinCoordinateHopfAlgebra q9_nondegenerate b) (CommAlgCat.of ℤ A)) :
    spinSchemeEquiv b B (AlgHom.mapValue
      (H := GeneralSpin.spinCoordinateHopfAlgebra q9_nondegenerate b) f.toIntAlgHom p) =
      stabMap f (spinSchemeEquiv b A p) := by
  refine Eq.trans ?_ (spinStabEquiv_map f _)
  refine congrArg (spinStabEquiv B) (Subtype.ext ?_)
  exact GeneralSpin.coe_spinPointsMulEquiv_mapValue q9_nondegenerate b f.toIntAlgHom p

/-- The Clifford algebra of the split form over `ℤ` has a finite basis, so the group scheme
exists. -/
lemma exists_basis : Nonempty (Module.Basis (Fin (2 ^ 9)) ℤ (CliffordAlgebra q9)) :=
  ⟨Module.finBasisOfFinrankEq ℤ _ (by rw [finrank_eq_two_pow, Module.finrank_fin_fun])⟩

end GroupScheme

/-! ## The plane as a quotient by the spin group -/

section Sheaf

variable (S : Scheme.{u})

/-- The presheaf of sets of the automorphisms of the split Albert algebra. -/
def f4Pts : Pts S := f4Pre S ⋙ CategoryTheory.forget GrpCat.{u}

/-- The projection from the automorphisms to the cosets of the stabilizer. -/
def f4ToCosets : f4Pts S ⟶ f4QuotPts S := f4ToQuot S

/-- The map `g ↦ g E` from the automorphisms to the plane. -/
def f4ToPlane : f4Pts S ⟶ op2Pts S := f4ToCosets S ≫ orbitPts S

lemma f4ToPlane_apply (V : (SmFtSite S)ᵒᵖ) (g : F4 (Fun V.unop)) :
    ((f4ToPlane S).app V g).1 = g.1 (pointE (Fun V.unop)) := rfl

variable {S} in
lemma app_map {F G : Pts S} (k : F ⟶ G) {V W : (SmFtSite S)ᵒᵖ} (g : V ⟶ W) (a : F.obj V) :
    k.app W (F.map g a) = G.map g (k.app V a) :=
  ConcreteCategory.congr_hom (k.naturality g) a

variable {S} in
lemma eq_of_mk_eq {G : Pts S} (k : f4Pts S ⟶ G)
    (hk : ∀ (V : (SmFtSite S)ᵒᵖ) (g : F4 (Fun V.unop)) (x : Spin9 (Fun V.unop)),
      k.app V (g * spinToF4 _ x) = k.app V g)
    (V : (SmFtSite S)ᵒᵖ) (a b : F4 (Fun V.unop))
    (h : QuotientGroup.leftRel (stabE (Fun V.unop)) a b) : k.app V a = k.app V b := by
  have h' : a⁻¹ * b ∈ stabE (Fun V.unop) := QuotientGroup.leftRel_apply.1 h
  rw [← range_spinToF4] at h'
  obtain ⟨x, hx⟩ := h'
  have := hk V a x
  rw [hx, mul_inv_cancel_left] at this
  exact this.symm

variable {S} in
/-- A map from `F4` that is invariant under the spin group, on the cosets of the stabilizer. -/
def liftCosets {G : Pts S} (k : f4Pts S ⟶ G)
    (hk : ∀ (V : (SmFtSite S)ᵒᵖ) (g : F4 (Fun V.unop)) (x : Spin9 (Fun V.unop)),
      k.app V (g * spinToF4 _ x) = k.app V g) : f4QuotPts S ⟶ G where
  app V := TypeCat.ofHom (Quotient.lift (fun g : F4 (Fun V.unop) ↦ k.app V g)
    (eq_of_mk_eq k hk V))
  naturality V _ g := typ_ext fun x : F4 (Fun V.unop) ⧸ stabE (Fun V.unop) ↦
    Quotient.inductionOn x fun a ↦ app_map k g a

variable {S} in
/-- *The split octonionic plane is the Nisnevich sheaf quotient `F4 / Spin9`*, over every scheme
`S`: it is a Nisnevich sheaf (`isSheaf_op2Pts`), and a map from `F4` to a Nisnevich sheaf that is
invariant under right multiplication by `Spin9` factors uniquely through `g ↦ g E`. -/
theorem existsUnique_of_spin_invariant {G : Pts S}
    (hG : Presheaf.IsSheaf (ftNisnevichTopology S) G) (k : f4Pts S ⟶ G)
    (hk : ∀ (V : (SmFtSite S)ᵒᵖ) (g : F4 (Fun V.unop)) (x : Spin9 (Fun V.unop)),
      k.app V (g * spinToF4 _ x) = k.app V g) :
    ∃! h : op2Pts S ⟶ G, f4ToPlane S ≫ h = k := by
  let k' := liftCosets k hk
  have hk' : f4ToCosets S ≫ k' = k := rfl
  obtain ⟨h, h₁, h₂⟩ := existsUnique_orbitPts S hG k'
  refine ⟨h, ?_, fun h' e ↦ h₂ h' ?_⟩
  · change (f4ToCosets S ≫ orbitPts S) ≫ h = k
    rw [Category.assoc, h₁, hk']
  · refine NatTrans.ext (funext fun V ↦
      typ_ext fun x : F4 (Fun V.unop) ⧸ stabE (Fun V.unop) ↦ Quotient.inductionOn x fun a ↦ ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e V) a

end Sheaf

end AtlasOfSpheres.OP2

end
