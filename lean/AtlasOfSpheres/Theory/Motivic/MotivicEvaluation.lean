import AtlasOfSpheres.Theory.Motivic.MotivicSpin
import AtlasOfSpheres.Theory.Motivic.MotivicStableGroups
import AtlasOfSpheres.Theory.Motivic.MotivicSuspensionSet
import AtlasOfSpheres.Theory.Motivic.SplitClifford

/-!
# The evaluation maps of the split groups

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three. For the maps `eval_msl`, `eval_msp`
and `eval_mspin` of the atlases of the split groups.

## The targets

* `puncturedSpace S i₀`: the pointed space `𝔸ⁿ ∖ 0` over `S`, with coordinates in a finite type `ι`,
  pointed at the basis vector of `i₀`. Its value on `U` is the set of the families `f` of functions
  on `U` whose nonvanishing loci cover `U`. For affine `U` these are the families that generate the
  unit ideal (`iSup_basicOpen_eq_top_iff`).
* `quadricSpace n hn S`: the affine quadric `{v | q v = 1}` of the split form `q` of rank `n`, pointed
  at the vector `x₀ = y₀ = 1`. For `n = 2m` it is `∑ xᵢ yᵢ = 1`, often written `Q₂ₘ₋₁`.

## The maps

* `slEval`, `spEval`: a matrix goes to its first column.
* `spinEval`: an element `u` of `Spinₙ` goes to the vector `u v₀ u⁻¹`, for the base point `v₀`
  (`spinVector`, `mul_ι_spinBase`).

## Identifications with motivic spheres

The atlas records these maps as maps to spheres `S^{p,q}`. The targets here are not equal to our
model of `S^{p,q}`; they are only equivalent to it. `IsPiEquivalence f` says that a map of pointed
spaces is an isomorphism on all homotopy sheaves, and `PiZigzag X Y` is a pair of such maps
`X ← P → Y`. A statement about an evaluation map says that there is such a zigzag to the sphere and
what the composite does.

## What is not proved

* That `𝔸ⁿ ∖ 0` is equivalent to `S^{2n-1,n}`, and the quadric of rank `2m` to `S^{2m-1,m}`. These
  equivalences are part of the statements that use this file.
* That for connected spaces `IsPiEquivalence` is the same as a motivic weak equivalence (Whitehead's
  theorem). For spaces that are not connected it is weaker; both sides are connected in every
  statement that uses it.
* That on the sheaves of groups and on the sheaves of sets a map of spaces induces the same map
  (`motivicPiGrpMap`, `motivicPiSetMap`), along `motivicPiGrpToSetIso`. So `IsPiEquivalence` asks
  for both.
* Any homotopy sheaf.

## Generality

Every base scheme. The quadric is defined for every rank `n ≥ 2` and also in characteristic `2`. For
odd `n` in characteristic `2` it is the singular cone `∑ xᵢ yᵢ = (z + 1)²` and not the smooth quadric
`Spinₙ / Spinₙ₋₁`; a statement for odd `n` has to exclude this. No source was read for this file.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry CliffordAlgebra Matrix

noncomputable section

namespace AtlasOfSpheres

/-! ### The punctured affine space -/

section Punctured

/-- Functions that generate the unit ideal have nonvanishing loci that cover the scheme. -/
lemma iSup_basicOpen_eq_top {ι : Type} [Fintype ι] {X : Scheme.{u}} {f g : ι → Γ(X, ⊤)}
    (h : ∑ i, g i * f i = 1) : ⨆ i, X.basicOpen (f i) = ⊤ := by
  have hs : Ideal.span (Set.range f) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← h]
    exact sum_mem fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  exact (iSup_range (g := fun x ↦ X.basicOpen x)).symm.trans (iSup_basicOpen_of_span_eq_top _ _ hs)

/-- On an affine scheme the nonvanishing loci cover exactly if the functions generate the unit
ideal. -/
lemma iSup_basicOpen_eq_top_iff {ι : Type} [Fintype ι] {X : Scheme.{u}} [IsAffine X]
    (f : ι → Γ(X, ⊤)) : ⨆ i, X.basicOpen (f i) = ⊤ ↔ ∃ g : ι → Γ(X, ⊤), ∑ i, g i * f i = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨g, h⟩ ↦ iSup_basicOpen_eq_top h⟩
  have hs : Ideal.span (Set.range f) = ⊤ := by
    rw [← IsAffineOpen.iSup_basicOpen_eq_self_iff (isAffineOpen_top X)]
    exact (iSup_range' (fun x ↦ X.basicOpen x) f).trans h
  exact Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 hs)

/-- The functor of points of `𝔸ⁿ ∖ 0`, pointed at the basis vector of `i₀`: the families of
functions whose nonvanishing loci cover the scheme. -/
def puncturedPointed {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) : Scheme.{u}ᵒᵖ ⥤ Pointed.{u}
    where
  obj X := ⟨{f : ι → Γ(X.unop, ⊤) // ⨆ i, X.unop.basicOpen (f i) = ⊤}, Pi.single i₀ 1,
    iSup_basicOpen_eq_top (g := Pi.single i₀ 1) (by simp [Pi.single_apply])⟩
  map φ := ⟨fun f ↦ ⟨fun i ↦ φ.unop.appTop (f.1 i), by
      have h := congrArg (fun U ↦ φ.unop ⁻¹ᵁ U) f.2
      simp only [Scheme.Hom.preimage_iSup, Scheme.preimage_basicOpen_top] at h
      exact h⟩,
    Subtype.ext (funext fun i ↦ by
      by_cases h : i = i₀ <;> simp [h])⟩
  map_id X := Pointed.Hom.ext (funext fun f ↦ Subtype.ext (funext fun i ↦ by simp))
  map_comp φ ψ := Pointed.Hom.ext (funext fun f ↦ Subtype.ext (funext fun i ↦
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.Hom.comp_appTop ψ.unop φ.unop))
      (f.1 i)))

/-- *The pointed motivic space `𝔸ⁿ ∖ 0`* over `S`, with coordinates in `ι`, pointed at the basis
vector of `i₀`. -/
def puncturedSpace (S : Scheme.{u}) {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    MotSpaceFtOn S :=
  ((SmFtSite.toSm S ⋙ SmSite.toScheme S).op ⋙ puncturedPointed i₀) ⋙ discretePointedSSet

lemma one_apply_eq_single {ι : Type} [DecidableEq ι] {R : Type u} [CommRing R] (i₀ i : ι) :
    (1 : Matrix ι ι R) i i₀ = (Pi.single i₀ 1 : ι → R) i := by
  rw [Matrix.one_apply, Pi.single_apply]

/-- The first column of an invertible matrix of functions, as a point of `𝔸ⁿ ∖ 0`. -/
def columnPoint {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) (X : Scheme.{u})
    (M N : Matrix ι ι Γ(X, ⊤)) (h : N * M = 1) :
    {f : ι → Γ(X, ⊤) // ⨆ i, X.basicOpen (f i) = ⊤} :=
  ⟨fun i ↦ M i i₀, iSup_basicOpen_eq_top (g := fun i ↦ N i₀ i)
    ((congrFun (congrFun h i₀) i₀).trans (one_apply_eq _))⟩

/-- The first column of invertible matrices of functions, as a map to `𝔸ⁿ ∖ 0`. -/
def columnMap {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) (G : CommRingCat.{u} ⥤ GrpCat.{u})
    (m : ∀ R, G.obj R →* Matrix ι ι R)
    (hm : ∀ {R A : CommRingCat.{u}} (f : R ⟶ A) (g : G.obj R),
      m A ((G.map f).hom g) = (m R g).map f.hom) :
    Scheme.Γ ⋙ grpPointed G ⟶ puncturedPointed.{u} i₀ where
  app X := ⟨fun g : G.obj (Scheme.Γ.obj X) ↦ columnPoint i₀ X.unop (m _ g) (m _ g⁻¹)
      ((map_mul (m _) g⁻¹ g).symm.trans ((congrArg (m _) (inv_mul_cancel g)).trans (map_one _))),
    Subtype.ext (funext fun i ↦ (congrFun (congrFun (map_one (m (Scheme.Γ.obj X))) i) i₀).trans
      (one_apply_eq_single i₀ i))⟩
  naturality _ _ f := Pointed.Hom.ext (funext fun g ↦ Subtype.ext (funext fun i ↦
    congrFun (congrFun (hm (Scheme.Γ.map f) g) i) i₀))

/-- The first column, on the pointed motivic spaces. -/
def columnEval (S : Scheme.{u}) {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (G : CommRingCat.{u} ⥤ GrpCat.{u}) (m : ∀ R, G.obj R →* Matrix ι ι R)
    (hm : ∀ {R A : CommRingCat.{u}} (f : R ⟶ A) (g : G.obj R),
      m A ((G.map f).hom g) = (m R g).map f.hom) :
    grpSpace S G ⟶ puncturedSpace S i₀ :=
  Functor.whiskerRight (Functor.whiskerLeft (SmFtSite.toSm S ⋙ SmSite.toScheme S).op
    (columnMap i₀ G m hm)) discretePointedSSet

/-- *The evaluation `SLₙ → 𝔸ⁿ ∖ 0`*: the first column of a matrix. -/
def slEval (S : Scheme.{u}) (n : ℕ) (hn : 1 ≤ n) :
    grpSpace S (slFunctor (Fin n)) ⟶ puncturedSpace S (⟨0, hn⟩ : Fin n) :=
  columnEval S _ _ (fun _ ↦ SpecialLinearGroup.coeMonoidHom) fun _ _ ↦ rfl

/-- *The evaluation `Sp₂ₘ → 𝔸²ᵐ ∖ 0`*: the first column of a matrix. -/
def spEval (S : Scheme.{u}) (m : ℕ) (hm : 1 ≤ m) :
    grpSpace S (spFunctor (Fin m)) ⟶ puncturedSpace S (.inl ⟨0, hm⟩ : Fin m ⊕ Fin m) :=
  columnEval S _ _ (fun _ ↦ (symplecticGroup (Fin m) _).subtype) fun _ _ ↦ rfl

end Punctured

/-! ### The quadric of a split form -/

section Quadric

variable (R : Type u) [CommRing R] (n : ℕ) (hn : 2 ≤ n)

/-- The vector `x₀ = y₀ = 1` of the split form. -/
def spinBase : SplitModule R n :=
  (Pi.single ⟨0, Nat.div_pos hn two_pos⟩ 1, Pi.single ⟨0, Nat.div_pos hn two_pos⟩ 1, 0)

lemma splitForm_spinBase : splitForm R n (spinBase R n hn) = 1 := by
  simp [splitForm_apply, spinBase, Pi.single_apply]

variable {R} in
lemma splitModuleMap_spinBase {A : Type u} [CommRing A] (f : R →+* A) :
    splitModuleMap n f (spinBase R n hn) = spinBase A n hn := by
  refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
  · by_cases h : i = ⟨0, Nat.div_pos hn two_pos⟩ <;>
      simp [splitModuleMap, spinBase, h]
  · by_cases h : i = ⟨0, Nat.div_pos hn two_pos⟩ <;>
      simp [splitModuleMap, spinBase, h]
  · simp [splitModuleMap, spinBase]

/-- The affine quadric `{v | q v = 1}` of the split form of rank `n`, as a functor of the ring,
pointed at `x₀ = y₀ = 1`. -/
def quadricPointed : CommRingCat.{u} ⥤ Pointed.{u} where
  obj R := ⟨{v : SplitModule R n // splitForm R n v = 1}, spinBase R n hn, splitForm_spinBase _ _ _⟩
  map f := ⟨fun v ↦ ⟨splitModuleMap n f.hom v.1, by rw [splitForm_map, v.2, map_one]⟩,
    Subtype.ext (splitModuleMap_spinBase n hn f.hom)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- *The pointed motivic space of the quadric* `{v | q v = 1}` of the split form of rank `n`. -/
def quadricSpace (S : Scheme.{u}) : MotSpaceFtOn S := (ringSpace S).obj (quadricPointed n hn)

variable {R n}

/-- A vector is determined by its image in the Clifford algebra. -/
lemma ι_split_injective : Function.Injective (ι (splitForm R n)) :=
  CliffordAlgebra.ι_injective_of_projective _

/-- An element of `Spinₙ` moves a vector to exactly one vector. -/
lemma existsUnique_spinVector (u : splitSpin R n) (v : SplitModule R n) :
    ∃! w, ((u : (SplitClifford R n)ˣ) : SplitClifford R n) * ι _ v =
      ι _ w * ((u : (SplitClifford R n)ˣ) : SplitClifford R n) := by
  obtain ⟨w, hw⟩ := u.2.2.1 v
  exact ⟨w, hw, fun w' hw' ↦ ι_split_injective
    ((Units.mul_left_inj u.1).1 (hw'.symm.trans hw))⟩

/-- The vector `u v u⁻¹`. -/
def spinVector (u : splitSpin R n) (v : SplitModule R n) : SplitModule R n :=
  (existsUnique_spinVector u v).choose

/-- The defining property of `spinVector`. -/
lemma mul_ι_spinVector (u : splitSpin R n) (v : SplitModule R n) :
    ((u : (SplitClifford R n)ˣ) : SplitClifford R n) * ι _ v =
      ι _ (spinVector u v) * ((u : (SplitClifford R n)ˣ) : SplitClifford R n) :=
  (existsUnique_spinVector u v).choose_spec.1

lemma eq_spinVector {u : splitSpin R n} {v w : SplitModule R n}
    (h : ((u : (SplitClifford R n)ˣ) : SplitClifford R n) * ι _ v =
      ι _ w * ((u : (SplitClifford R n)ˣ) : SplitClifford R n)) : w = spinVector u v :=
  (existsUnique_spinVector u v).choose_spec.2 _ h

lemma spinVector_one (v : SplitModule R n) : spinVector 1 v = v :=
  (eq_spinVector (by simp)).symm

lemma spinVector_mul (u u' : splitSpin R n) (v : SplitModule R n) :
    spinVector (u * u') v = spinVector u (spinVector u' v) :=
  (eq_spinVector (by
    rw [Subgroup.coe_mul, Units.val_mul, mul_assoc, mul_ι_spinVector, ← mul_assoc,
      mul_ι_spinVector, mul_assoc])).symm

/-- `Spinₙ` preserves the split form. -/
lemma splitForm_spinVector (u : splitSpin R n) (v : SplitModule R n) :
    splitForm R n (spinVector u v) = splitForm R n v := by
  refine CliffordAlgebra.algebraMap_injective_of_projective (splitForm R n)
    ((Units.mul_left_inj u.1).1 ?_)
  rw [← ι_sq_scalar, ← ι_sq_scalar, mul_assoc, ← mul_ι_spinVector, ← mul_assoc, ← mul_ι_spinVector,
    mul_assoc, ι_sq_scalar]
  exact (Algebra.commutes _ _).symm

lemma spinVector_map {A : Type u} [CommRing A] (f : R →+* A) (u : splitSpin R n)
    (v : SplitModule R n) : spinVector (splitSpinMap n f u) (splitModuleMap n f v) =
      splitModuleMap n f (spinVector u v) :=
  (eq_spinVector (by
    have h := congrArg (cliffordMap n f) (mul_ι_spinVector u v)
    rwa [map_mul, map_mul, cliffordMap_ι, cliffordMap_ι] at h)).symm

/-- *The evaluation `Spinₙ → {v | q v = 1}`*: `u ↦ u v₀ u⁻¹`, for the base point `v₀`. -/
def spinEval (S : Scheme.{u}) (n : ℕ) (hn : 2 ≤ n) :
    grpSpace S (spinFunctor n) ⟶ quadricSpace n hn S :=
  (ringSpace S).map
    { app := fun R ↦ ⟨fun u ↦ ⟨spinVector (R := R) (n := n) u (spinBase R n hn),
          (splitForm_spinVector _ _).trans (splitForm_spinBase _ _ _)⟩,
        Subtype.ext (spinVector_one _)⟩
      naturality := fun _ _ f ↦ Pointed.Hom.ext (funext fun u ↦ Subtype.ext
        ((congrArg _ (splitModuleMap_spinBase n hn f.hom).symm).trans (spinVector_map f.hom u _))) }

end Quadric

/-! ### Isomorphisms on homotopy sheaves -/

section Equivalence

variable {S : Scheme.{u}}

/-- The map of the homotopy sheaves of groups `π_{n+1+w,w}` of a map of pointed spaces. -/
def motivicPiGrpMap {X Y : MotSpaceFtOn S} (f : X ⟶ Y) (n w : ℕ) :
    motivicPiGrp X n w ⟶ motivicPiGrp Y n w :=
  (nisSheafify S AddGrpCat.{u}).map
    (Functor.whiskerRight (MotSpaceFtOn.motivicPiPresheafMap f n w) GrpCat.toAddGrp)

/-- The identity of a space induces the identity on the homotopy sheaves. -/
lemma motivicPiGrpMap_id (X : MotSpaceFtOn S) (n w : ℕ) : motivicPiGrpMap (𝟙 X) n w = 𝟙 _ := by
  rw [motivicPiGrpMap, MotSpaceFtOn.motivicPiPresheafMap_id, Functor.whiskerRight_id']
  exact CategoryTheory.Functor.map_id _ _

/-- The map on the homotopy sheaves is compatible with composition. -/
lemma motivicPiGrpMap_comp {X Y Z : MotSpaceFtOn S} (f : X ⟶ Y) (g : Y ⟶ Z) (n w : ℕ) :
    motivicPiGrpMap (f ≫ g) n w = motivicPiGrpMap f n w ≫ motivicPiGrpMap g n w := by
  rw [motivicPiGrpMap, MotSpaceFtOn.motivicPiPresheafMap_comp, Functor.whiskerRight_comp]
  exact CategoryTheory.Functor.map_comp _ _ _

/-- A map of pointed motivic spaces that is an isomorphism on all homotopy sheaves `π_{a,b}`, on the
sheaves of sets for `a ≥ b` and on the sheaves of groups for `a > b`. The second should
follow from the first; this is not proved, so it is a field. -/
structure IsPiEquivalence {X Y : MotSpaceFtOn S} (f : X ⟶ Y) : Prop where
  set : ∀ n w, IsIso (motivicPiSetMap f n w)
  grp : ∀ n w, IsIso (motivicPiGrpMap f n w)

/-- The identity is an isomorphism on all homotopy sheaves. -/
lemma IsPiEquivalence.id (X : MotSpaceFtOn S) : IsPiEquivalence (𝟙 X) where
  set n w := by rw [motivicPiSetMap_id]; infer_instance
  grp n w := by rw [motivicPiGrpMap_id]; infer_instance

/-- An isomorphism of pointed motivic spaces is an isomorphism on all homotopy sheaves. -/
lemma IsPiEquivalence.of_isIso {X Y : MotSpaceFtOn S} (f : X ⟶ Y) [IsIso f] :
    IsPiEquivalence f where
  set n w := ⟨motivicPiSetMap (inv f) n w, by
    rw [← motivicPiSetMap_comp, IsIso.hom_inv_id, motivicPiSetMap_id], by
    rw [← motivicPiSetMap_comp, IsIso.inv_hom_id, motivicPiSetMap_id]⟩
  grp n w := ⟨motivicPiGrpMap (inv f) n w, by
    rw [← motivicPiGrpMap_comp, IsIso.hom_inv_id, motivicPiGrpMap_id], by
    rw [← motivicPiGrpMap_comp, IsIso.inv_hom_id, motivicPiGrpMap_id]⟩

lemma IsPiEquivalence.comp {X Y Z : MotSpaceFtOn S} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsPiEquivalence f) (hg : IsPiEquivalence g) : IsPiEquivalence (f ≫ g) where
  set n w := by
    have := hf.set n w
    have := hg.set n w
    rw [motivicPiSetMap_comp]
    infer_instance
  grp n w := by
    have := hf.grp n w
    have := hg.grp n w
    rw [motivicPiGrpMap_comp]
    infer_instance

/-- An identification of two pointed motivic spaces up to equivalence: maps `X ← mid → Y` that are
isomorphisms on all homotopy sheaves. -/
structure PiZigzag (X Y : MotSpaceFtOn S) where
  /-- The space in the middle. -/
  mid : MotSpaceFtOn S
  /-- The map to the first space. -/
  left : mid ⟶ X
  /-- The map to the second space. -/
  right : mid ⟶ Y
  left_equiv : IsPiEquivalence left
  right_equiv : IsPiEquivalence right

/-- The other direction. -/
def PiZigzag.symm {X Y : MotSpaceFtOn S} (e : PiZigzag X Y) : PiZigzag Y X :=
  ⟨e.mid, e.right, e.left, e.right_equiv, e.left_equiv⟩

/-- An equivalence is an identification. -/
def PiZigzag.ofMap {X Y : MotSpaceFtOn S} {f : X ⟶ Y} (hf : IsPiEquivalence f) : PiZigzag X Y :=
  ⟨X, 𝟙 X, f, .id X, hf⟩

/-- The isomorphism of the homotopy sheaves of sets of an identification. -/
def PiZigzag.piSet {X Y : MotSpaceFtOn S} (e : PiZigzag X Y) (n w : ℕ) :
    motivicPiSet X n w ≅ motivicPiSet Y n w :=
  haveI := e.left_equiv.set n w
  haveI := e.right_equiv.set n w
  (asIso (motivicPiSetMap e.left n w)).symm ≪≫ asIso (motivicPiSetMap e.right n w)

/-- The isomorphism of the homotopy sheaves of groups of an identification. -/
def PiZigzag.piGrp {X Y : MotSpaceFtOn S} (e : PiZigzag X Y) (n w : ℕ) :
    motivicPiGrp X n w ≅ motivicPiGrp Y n w :=
  haveI := e.left_equiv.grp n w
  haveI := e.right_equiv.grp n w
  (asIso (motivicPiGrpMap e.left n w)).symm ≪≫ asIso (motivicPiGrpMap e.right n w)

end Equivalence

end AtlasOfSpheres

end
