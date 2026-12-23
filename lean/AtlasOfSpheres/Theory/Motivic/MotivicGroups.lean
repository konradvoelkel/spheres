import AtlasOfSpheres.Theory.Motivic.MotivicHomotopySet
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import TauCeti.Algebra.Algebra.AutomorphismGroup
import TauCeti.Algebra.Octonion.BaseChange

/-!
# The split groups `SLₙ`, `Sp₂ₙ` and `G₂` as motivic spaces

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three. A draft of 2026-12-23 for the
motivic groups (`research/motivic-groups.md`); no statement of the atlas uses it yet.

An affine group scheme `G` over `ℤ` is a functor from commutative rings to groups, and the
morphisms of any scheme `U` to `G` are `G(Γ(U, 𝒪_U))`, because `G` is affine. So the pointed
motivic space of `G` over a base `S` is written down from the functor alone, for every `S`:
`U ↦ G(Γ(U, 𝒪_U))` on the smooth `S`-schemes of finite type, constant in the simplicial
direction, pointed at `1` (`groupSpace S G`). Its restriction along `S' ⟶ S` is the same formula,
so "split form over `ℤ`, base-changed to `S`" is built in.

* `slFunctor n`: `R ↦ SLₙ(R)`.
* `spFunctor n`: `R ↦ Sp₂ₙ(R)`, the matrices of size `2n` that preserve the standard alternating
  form. The atlas indexes it by the matrix size `2n`.
* `g2Functor`: `R ↦ Aut(𝕆_R)`, the automorphisms of the split octonions over `R` (TauCeti's Zorn
  vector matrices). A homomorphism `R ⟶ A` acts by extension of scalars
  (`octonionAutMap`, characterized by `octonionAutMap_map`).
* `groupPiGrp S G n w`, `groupPiAb S G n w`: the sheaves `π_{n+1+w, w}` of the space of `G`.
* `spTwoIso`: **`Sp₂ = SL₂`**, as functors, hence as motivic spaces (`spTwoSpaceIso`).

## What is not proved

* That these functors are smooth affine group schemes over `ℤ`, split and semisimple. TauCeti has
  this for the coordinate Hopf algebras of `SLₙ` and `Sp₂ₙ` over every commutative ring (smooth
  and semisimple); the comparison with the functors here is not made. For `Aut(𝕆)` it is quoted in
  [AHW19, Theorem 2.2.1] from Conrad's *Non-split reductive groups over ℤ*.
* That `U ↦ G(Γ(U, 𝒪_U))` is the presheaf represented by `G`: the adjunction of `Γ` and `Spec`.
* Any homotopy sheaf.

## Generality

`groupSpace` takes any functor from commutative rings to groups. The next instances are the simply
connected Chevalley groups of all types (`TauCeti.DynkinType.chevalleyGroup`), which would give
`F₄`, `E₆`, `E₇` and `E₈` at once; their files are not among those the atlas builds today.

## References

* [AHW19] A. Asok, M. Hoyois, M. Wendt, *Generically split octonion algebras and
  `𝔸¹`-homotopy theory*, arXiv:1704.03657v1, Theorems 2.2.1 and 2.2.2: over every commutative ring
  the automorphisms of the split octonion algebra are the Chevalley group of type `G₂`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry TauCeti

noncomputable section

namespace AtlasOfSpheres

/-! ### The space of a group-valued functor on rings -/

/-- A group, pointed at `1`. -/
def grpToPointed : GrpCat.{u} ⥤ Pointed.{u} where
  obj G := ⟨G, 1⟩
  map f := ⟨f, map_one f.hom⟩

variable (S : Scheme.{u})

/-- The global functions `U ↦ Γ(U, 𝒪_U)` on the smooth `S`-schemes of finite type. -/
def functionsFt : (SmFtSite S)ᵒᵖ ⥤ CommRingCat.{u} :=
  (SmFtSite.toSm S ⋙ MorphismProperty.Over.forget _ _ _ ⋙ Over.forget S).op ⋙ Scheme.Γ

/-- The presheaf of groups `U ↦ G(Γ(U, 𝒪_U))` of a group-valued functor `G` on rings. -/
def groupPresheaf (G : CommRingCat.{u} ⥤ GrpCat.{u}) : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u} :=
  functionsFt S ⋙ G

/-- **The pointed motivic space over `S` of a group-valued functor `G` on rings**: the presheaf
`U ↦ G(Γ(U, 𝒪_U))`, simplicially constant and pointed at `1`; functorial in `G`. -/
def groupSpace : (CommRingCat.{u} ⥤ GrpCat.{u}) ⥤ MotSpaceFtOn S :=
  (Functor.whiskeringLeft _ _ _).obj (functionsFt S) ⋙
    (Functor.whiskeringRight _ _ _).obj (grpToPointed ⋙ discretePointedSSet)

/-- The homotopy sheaf of groups `π_{n+1+w, w}` of the space of `G`. -/
abbrev groupPiGrp (G : CommRingCat.{u} ⥤ GrpCat.{u}) (n w : ℕ) :
    Sheaf (smNisnevichTopology S) AddGrpCat.{u} :=
  motivicPiGrp ((groupSpace S).obj G) n w

/-- The homotopy sheaf of abelian groups `π_{n+1+w, w}` of the space of `G`. -/
abbrev groupPiAb (G : CommRingCat.{u} ⥤ GrpCat.{u}) (n w : ℕ) : AbSheafOn S :=
  motivicPiAb ((groupSpace S).obj G) n w

/-! ### The special linear and the symplectic groups -/

/-- The special linear group `R ↦ SLₙ(R)`. -/
def slFunctor (n : ℕ) : CommRingCat.{u} ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Matrix.SpecialLinearGroup (Fin n) R)
  map f := GrpCat.ofHom (Matrix.SpecialLinearGroup.map f.hom)

/-- A ring homomorphism maps symplectic matrices to symplectic matrices. -/
def symplecticMap (n : ℕ) {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A) :
    Matrix.symplecticGroup (Fin n) R →* Matrix.symplecticGroup (Fin n) A where
  toFun M := ⟨M.1.map f, SymplecticGroup.map_mem M.2 f⟩
  map_one' := Subtype.ext (Matrix.map_one f (map_zero f) (map_one f))
  map_mul' _ _ := Subtype.ext Matrix.map_mul

/-- The symplectic group `R ↦ Sp₂ₙ(R)`, of matrices of size `2n`. -/
def spFunctor (n : ℕ) : CommRingCat.{u} ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Matrix.symplecticGroup (Fin n) R)
  map f := GrpCat.ofHom (symplecticMap n f.hom)

/-- The matrices of size two, with rows and columns in `Fin 1 ⊕ Fin 1` or in `Fin 2`. -/
def matrixTwoEquiv (R : Type u) [CommRing R] :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R ≃ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  Matrix.reindexAlgEquiv R R finSumFinEquiv

/-- A matrix of size two is symplectic exactly if its determinant is `1`. -/
lemma mem_symplecticGroup_one_iff {R : Type u} [CommRing R]
    (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) :
    M ∈ Matrix.symplecticGroup (Fin 1) R ↔ (matrixTwoEquiv R M).det = 1 := by
  have hdet : (matrixTwoEquiv R M).det = M.det := Matrix.det_reindexAlgEquiv R R _ M
  have h2 : M.det = M (.inl 0) (.inl 0) * M (.inr 0) (.inr 0) -
      M (.inl 0) (.inr 0) * M (.inr 0) (.inl 0) := by
    rw [← hdet, Matrix.det_fin_two]
    rfl
  rw [hdet, h2, SymplecticGroup.mem_iff, ← Matrix.ext_iff]
  simp only [Sum.forall, Fin.forall_fin_one, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.J, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply,
    Matrix.one_apply_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  constructor
  · rintro ⟨⟨-, h⟩, -⟩
    linear_combination -h
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · ring
    · linear_combination -h
    · linear_combination h
    · ring

/-- Over every ring the symplectic matrices of size two are the matrices of determinant `1`. -/
def spTwoEquiv (R : Type u) [CommRing R] :
    Matrix.symplecticGroup (Fin 1) R ≃* Matrix.SpecialLinearGroup (Fin 2) R where
  toFun M := ⟨matrixTwoEquiv R M.1, (mem_symplecticGroup_one_iff M.1).1 M.2⟩
  invFun M := ⟨(matrixTwoEquiv R).symm M.1, (mem_symplecticGroup_one_iff _).2
    (by rw [AlgEquiv.apply_symm_apply]; exact M.2)⟩
  left_inv M := Subtype.ext ((matrixTwoEquiv R).symm_apply_apply M.1)
  right_inv M := Subtype.ext ((matrixTwoEquiv R).apply_symm_apply M.1)
  map_mul' M N := Subtype.ext (map_mul (matrixTwoEquiv R) M.1 N.1)

/-- **`Sp₂ = SL₂`**, naturally in the ring. -/
def spTwoIso : spFunctor.{u} 1 ≅ slFunctor.{u} 2 :=
  NatIso.ofComponents (fun R ↦ (spTwoEquiv R).toGrpIso) fun _ ↦ rfl

/-- `Sp₂ = SL₂` as pointed motivic spaces over every base. -/
def spTwoSpaceIso : (groupSpace S).obj (spFunctor 1) ≅ (groupSpace S).obj (slFunctor 2) :=
  (groupSpace S).mapIso spTwoIso

/-! ### The split group of type `G₂` -/

/-- The automorphism group of the split octonions over `R`: the split form of `G₂`. -/
abbrev OctonionAut (R : Type u) [CommRing R] : Type u :=
  automorphismGroup R (Octonion R)

section BaseChange

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)

/-- An `A`-linear map on the octonions over `A` is determined by its values on the octonions that
come from `R`. -/
lemma octonion_linearMap_ext {g h : Octonion A →ₗ[A] Octonion A}
    (H : ∀ x : Octonion R, g (Octonion.map f x) = h (Octonion.map f x)) : g = h := by
  algebraize [f]
  exact (Octonion.isBaseChange_baseChangeMap R A).algHom_ext g h H

/-- The octonions over `A` are spanned by those that come from `R`. -/
lemma octonion_induction {P : Octonion A → Prop} (x : Octonion A)
    (map : ∀ y : Octonion R, P (Octonion.map f y)) (smul : ∀ (a : A) x, P x → P (a • x))
    (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  algebraize [f]
  exact (Octonion.isBaseChange_baseChangeMap R A).inductionOn x map smul add

/-- The extension of scalars of a linear map on the octonions over `R`. -/
def octonionExtend (g : Octonion R →ₗ[R] Octonion R) : Octonion A →ₗ[A] Octonion A :=
  letI := f.toAlgebra
  (Octonion.isBaseChange_baseChangeMap R A).lift ((Octonion.baseChangeMap R A).comp g)

/-- The extension of `g` agrees with `g` on the octonions that come from `R`. -/
lemma octonionExtend_map (g : Octonion R →ₗ[R] Octonion R) (x : Octonion R) :
    octonionExtend f g (Octonion.map f x) = Octonion.map f (g x) := by
  algebraize [f]
  exact (Octonion.isBaseChange_baseChangeMap R A).lift_eq _ x

/-- Extension of scalars is compatible with composition. -/
lemma octonionExtend_comp (g h : Octonion R →ₗ[R] Octonion R) :
    octonionExtend f (g.comp h) = (octonionExtend f g).comp (octonionExtend f h) :=
  octonion_linearMap_ext f fun x ↦ by simp [octonionExtend_map]

/-- The extension of the identity is the identity. -/
lemma octonionExtend_id : octonionExtend f LinearMap.id = LinearMap.id :=
  octonion_linearMap_ext f fun x ↦ by simp [octonionExtend_map]

/-- The extension of a multiplicative linear map is multiplicative. -/
lemma octonionExtend_mul {g : Octonion R →ₗ[R] Octonion R} (hg : ∀ x y, g (x * y) = g x * g y)
    (x y : Octonion A) :
    octonionExtend f g (x * y) = octonionExtend f g x * octonionExtend f g y := by
  induction x using octonion_induction f with
  | smul a x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]
  | add x x' hx hx' => simp [add_mul, hx, hx']
  | map x =>
    induction y using octonion_induction f with
    | smul a y hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
    | add y y' hy hy' => simp [mul_add, hy, hy']
    | map y => rw [← map_mul, octonionExtend_map, octonionExtend_map, octonionExtend_map, hg,
        map_mul]

/-- The extension of scalars of an invertible linear map. -/
def octonionExtendEquiv (g : Octonion R ≃ₗ[R] Octonion R) : Octonion A ≃ₗ[A] Octonion A :=
  .ofLinearMap (octonionExtend f g) (octonionExtend f g.symm)
    (by rw [← octonionExtend_comp, LinearEquiv.comp_symm, octonionExtend_id])
    (by rw [← octonionExtend_comp, LinearEquiv.symm_comp, octonionExtend_id])

/-- **An automorphism of the split octonions over `R` extends to one over `A`**, along a ring
homomorphism `R →+* A`; this is a homomorphism of groups. -/
def octonionAutMap : OctonionAut R →* OctonionAut A where
  toFun g := ⟨octonionExtendEquiv f g.1, mem_automorphismGroup_iff_map_mul.2
    (octonionExtend_mul f g.2.2)⟩
  map_one' := Subtype.ext (LinearEquiv.toLinearMap_injective (octonionExtend_id f))
  map_mul' g h := Subtype.ext (LinearEquiv.toLinearMap_injective
    (octonionExtend_comp f g.1.toLinearMap h.1.toLinearMap))

/-- The extended automorphism on the octonions that come from `R`. -/
lemma octonionAutMap_map (g : OctonionAut R) (x : Octonion R) :
    (octonionAutMap f g).1 (Octonion.map f x) = Octonion.map f (g.1 x) :=
  octonionExtend_map f g.1.toLinearMap x

/-- An automorphism over `A` that agrees with `g` on the octonions from `R` is the extension
of `g`. -/
lemma eq_octonionAutMap {g : OctonionAut R} {h : OctonionAut A}
    (H : ∀ x : Octonion R, h.1 (Octonion.map f x) = Octonion.map f (g.1 x)) :
    h = octonionAutMap f g :=
  Subtype.ext (LinearEquiv.toLinearMap_injective (octonion_linearMap_ext f fun x ↦
    (H x).trans (octonionAutMap_map f g x).symm))

end BaseChange

/-- **The split group of type `G₂`**, `R ↦ Aut(𝕆_R)`. -/
def g2Functor : CommRingCat.{u} ⥤ GrpCat.{u} where
  obj R := GrpCat.of (OctonionAut R)
  map f := GrpCat.ofHom (octonionAutMap f.hom)
  map_id R := by
    ext g : 2
    exact (eq_octonionAutMap (RingHom.id R) (g := g) (h := g) fun x ↦ by simp).symm
  map_comp {R A B} f g := by
    ext a : 2
    refine (eq_octonionAutMap (g.hom.comp f.hom) (g := a)
      (h := octonionAutMap g.hom (octonionAutMap f.hom a)) fun x ↦ ?_).symm
    rw [Octonion.map_comp]
    exact (octonionAutMap_map g.hom _ _).trans
      (congrArg (Octonion.map g.hom) (octonionAutMap_map f.hom a x))

end AtlasOfSpheres

end
