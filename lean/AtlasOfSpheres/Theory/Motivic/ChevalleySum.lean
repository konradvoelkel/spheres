import AtlasOfSpheres.Theory.Motivic.ChevalleyCompare
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Two Chevalley data of the same type give the same group

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

## Main definitions and results

* `dsum D E hD hE`: the direct sum of two Chevalley data `D`, `E` of the same type whose weights
  span the weight lattice: the sum of the representations with the sum of the lattices.
* `coe_sr_dsum`: its simple root elements are block matrices with the root elements of `D` and `E`.
* `fstP`, `sndP`: so every point of its group is a block matrix, and the two blocks are points of
  the groups of `D` and `E`.
* `dataEquiv D E hD hE A`: *the groups of `D` and `E` are isomorphic over every commutative ring*,
  because both projections are isomorphisms (`bijective_of_root`); `dataEquiv_map`: naturally in the
  ring; `dataEquiv_sr`: by the isomorphism that is the identity on the simple root subgroups.

## Generality

Every valid Dynkin type, both data with weight lattice `⊤`, every commutative ring.

## References

None was read for this file. That the group does not depend on the faithful representation and the
lattice, as long as the weights span the same lattice, is classical.
-/

universe u

open TauCeti TauCeti.DynkinType TauCeti.DynkinType.ChevalleyDatum TauCeti.UniversalEnvelopingAlgebra
  Matrix

noncomputable section

namespace AtlasOfSpheres.Chevalley

variable {t : DynkinType} {ht : t.Valid}

/-! ## Divided powers in coordinates -/

section Divided

variable (D : ChevalleyDatum t ht)

/-- The represented simple root operator. -/
def rop (k : Fin t.rank ⊕ Fin t.rank) : Module.End ℚ D.carrier :=
  D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).rootGenerator k))

lemma rop_mem (k : Fin t.rank ⊕ Fin t.rank) (n : ℕ) {v : D.carrier} (hv : v ∈ D.lattice) :
    Associative.dividedPower n (rop D k) v ∈ D.lattice :=
  dividedPower_apply_mem_of_kostantForm_apply_mem _ _ _ D.representation_mem_lattice k n hv

/-- The integral matrix of a divided power of a simple root operator. -/
def dmat (k : Fin t.rank ⊕ Fin t.rank) (n : ℕ) : Matrix (Fin D.dim) (Fin D.dim) ℤ :=
  fun r s ↦ D.basis.repr ⟨_, rop_mem D k n (D.basis s).2⟩ r

lemma sum_dmat (k : Fin t.rank ⊕ Fin t.rank) (n : ℕ) (s : Fin D.dim) :
    Associative.dividedPower n (rop D k) (D.basis s) =
      ∑ r, dmat D k n r s • (D.basis r : D.carrier) := by
  have h := congrArg Subtype.val (D.basis.sum_repr ⟨_, rop_mem D k n (D.basis s).2⟩)
  rw [AddSubgroup.val_finsetSum] at h
  exact h.symm

lemma rop_nil (k : Fin t.rank ⊕ Fin t.rank) : IsNilpotent (rop D k) :=
  D.isNilpotent_representation_rootGenerator k

/-- The matrix of a simple root element, from integral matrices of the divided powers. -/
lemma coe_sr_eq {A : Type*} [CommRing A] (k : Fin t.rank ⊕ Fin t.rank) (d : ℕ)
    (hd : nilpotencyClass (rop D k) ≤ d) (X : ℕ → Matrix (Fin D.dim) (Fin D.dim) ℤ)
    (hX : ∀ n < d, ∀ s, Associative.dividedPower n (rop D k) (D.basis s) =
      ∑ r, X n r s • (D.basis r : D.carrier)) (a : Multiplicative A) :
    ((sr D A k a : GL (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) =
      ∑ n ∈ Finset.range d, a.toAdd ^ n • (X n).map (Int.cast : ℤ → A) := by
  have key := kostantRootSubgroupMatrix_eq_sum (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
    D.representation D.lattice D.representation_mem_lattice k (rop_nil D k) D.basis d X hd
    (fun n hn s ↦ Subtype.ext (by
      rw [AddSubgroup.val_finsetSum]
      exact hX n hn s))
    ((AdditiveGroup.gaPointsMulEquiv (R := ℤ) (A := A)).symm a)
  rw [MulEquiv.apply_symm_apply] at key
  rw [← key]
  rcases k with i | i
  · exact congrArg Units.val (D.coe_rootSubgroupPoints_simpleIndex i A a)
  · exact congrArg Units.val (D.coe_rootSubgroupPoints_reflectionPerm_simpleIndex i A a)

end Divided

/-! ## The direct sum -/

section Sum

variable (D E : ChevalleyDatum t ht) (hD : D.weightLattice = ⊤) (hE : E.weightLattice = ⊤)

/-- The basis of the sum of the lattices. -/
def sumBasis : Module.Basis (Fin (D.dim + E.dim)) ℤ (D.lattice.prod E.lattice) :=
  ((D.basis.prod E.basis).map (AddSubgroup.prodEquiv D.lattice E.lattice).symm.toIntLinearEquiv
    ).reindex finSumFinEquiv

lemma sumBasis_inl (s : Fin D.dim) :
    (sumBasis D E (finSumFinEquiv (.inl s)) : D.carrier × E.carrier) =
      ((D.basis s : D.carrier), 0) := by
  rw [sumBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply]
  refine Prod.ext ?_ ?_
  · exact congrArg Subtype.val (D.basis.prod_apply_inl_fst E.basis s)
  · exact congrArg Subtype.val (D.basis.prod_apply_inl_snd E.basis s)

lemma sumBasis_inr (s : Fin E.dim) :
    (sumBasis D E (finSumFinEquiv (.inr s)) : D.carrier × E.carrier) =
      (0, (E.basis s : E.carrier)) := by
  rw [sumBasis, Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.map_apply]
  refine Prod.ext ?_ ?_
  · exact congrArg Subtype.val (D.basis.prod_apply_inr_fst E.basis s)
  · exact congrArg Subtype.val (D.basis.prod_apply_inr_snd E.basis s)

/-- The sum of the representations. -/
def sumRep : _root_.UniversalEnvelopingAlgebra ℚ (t.lieAlgebra ht) →ₐ[ℚ]
    Module.End ℚ (D.carrier × E.carrier) :=
  (LinearMap.prodMapAlgHom ℚ D.carrier E.carrier).comp (D.representation.prod E.representation)

lemma sumRep_apply (x) (v : D.carrier × E.carrier) :
    sumRep D E x v = (D.representation x v.1, E.representation x v.2) := rfl

include hD in
lemma span_sum : Submodule.span ℤ (Set.range
    (Sum.elim D.weight E.weight ∘ (finSumFinEquiv (m := D.dim) (n := E.dim)).symm)) = ⊤ := by
  refine top_unique (hD.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨j, rfl⟩
  exact ⟨finSumFinEquiv (.inl j), by rw [Function.comp_apply, Equiv.symm_apply_apply]; rfl⟩

/-- *The direct sum of two Chevalley data* whose weights span the weight lattice. -/
def dsum : ChevalleyDatum t ht where
  carrier := D.carrier × E.carrier
  representation := sumRep D E
  injective_representation_ι x y h := D.injective_representation_ι (LinearMap.ext fun v ↦
    congrArg Prod.fst (LinearMap.congr_fun h (v, 0)))
  lattice := D.lattice.prod E.lattice
  representation_mem_lattice u hu m hm :=
    ⟨D.representation_mem_lattice u hu m.1 hm.1, E.representation_mem_lattice u hu m.2 hm.2⟩
  span_lattice_eq_top := by
    refine top_unique fun v _ ↦ ?_
    have h₁ : LinearMap.inl ℚ D.carrier E.carrier v.1 ∈
        Submodule.span ℚ (D.lattice.prod E.lattice : Set (D.carrier × E.carrier)) := by
      have : v.1 ∈ Submodule.span ℚ (D.lattice : Set D.carrier) :=
        D.span_lattice_eq_top ▸ Submodule.mem_top
      refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span _ this)
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨hw, E.lattice.zero_mem⟩
    have h₂ : LinearMap.inr ℚ D.carrier E.carrier v.2 ∈
        Submodule.span ℚ (D.lattice.prod E.lattice : Set (D.carrier × E.carrier)) := by
      have : v.2 ∈ Submodule.span ℚ (E.lattice : Set E.carrier) :=
        E.span_lattice_eq_top ▸ Submodule.mem_top
      refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span _ this)
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨D.lattice.zero_mem, hw⟩
    have := add_mem h₁ h₂
    rwa [LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] at this
  dim := D.dim + E.dim
  basis := sumBasis D E
  weight := Sum.elim D.weight E.weight ∘ finSumFinEquiv.symm
  isCartanWeightVector_basis j := by
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    rcases j with j | j
    · intro i
      rw [sumBasis_inl, sumRep_apply, Prod.smul_mk, smul_zero, map_zero]
      exact congrArg (·, 0) (D.isCartanWeightVector_basis j i)
    · intro i
      rw [sumBasis_inr, sumRep_apply, Prod.smul_mk, smul_zero, map_zero]
      exact congrArg (0, ·) (E.isCartanWeightVector_basis j i)
  weightLatticeBasis := (Pi.basisFun ℤ (Fin t.rank)).map
    (LinearEquiv.ofTop _ (span_sum D E hD)).symm

lemma dsum_weightLattice : (dsum D E hD).weightLattice = ⊤ := span_sum D E hD

lemma dividedPower_dsum (k : Fin t.rank ⊕ Fin t.rank) (n : ℕ) (v : D.carrier × E.carrier) :
    Associative.dividedPower n (rop (dsum D E hD) k) v =
      (Associative.dividedPower n (rop D k) v.1, Associative.dividedPower n (rop E k) v.2) := by
  have h (F : ChevalleyDatum t ht) : Associative.dividedPower n (rop F k) =
      F.representation (Associative.dividedPower n (_root_.UniversalEnvelopingAlgebra.ι ℚ
        ((t.lieBasis ht).rootGenerator k))) :=
    (Associative.map_dividedPower F.representation n _).symm
  rw [h, h, h]
  rfl

/-- The block matrix with two given invertible blocks. -/
def blk (A : Type*) [CommRing A] (m n : ℕ) : GL (Fin m) A × GL (Fin n) A →* GL (Fin (m + n)) A where
  toFun g := ⟨(fromBlocks g.1.1 0 0 g.2.1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm,
    (fromBlocks g.1⁻¹.1 0 0 g.2⁻¹.1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm,
    by simp [submatrix_mul_equiv, fromBlocks_multiply, ← Units.val_mul, -coe_units_inv],
    by simp [submatrix_mul_equiv, fromBlocks_multiply, ← Units.val_mul, -coe_units_inv]⟩
  map_one' := Units.ext (by simp)
  map_mul' g h := Units.ext (by simp [submatrix_mul_equiv, fromBlocks_multiply])

lemma blk_injective (A : Type*) [CommRing A] (m n : ℕ) : Function.Injective (blk A m n) := by
  intro g h e
  have e' := congrArg (fun x : GL (Fin (m + n)) A ↦ x.1.submatrix finSumFinEquiv finSumFinEquiv) e
  have k (g : GL (Fin m) A × GL (Fin n) A) :
      (blk A m n g).1.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks g.1.1 0 0 g.2.1 := by
    change (Matrix.submatrix _ _ _).submatrix _ _ = _
    rw [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  simp only [k] at e'
  obtain ⟨h₁, -, -, h₂⟩ := fromBlocks_inj.1 e'
  exact Prod.ext (Units.ext h₁) (Units.ext h₂)

lemma map_blk {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (m n : ℕ) (g) :
    GeneralLinearGroup.map f (blk A m n g) =
      blk B m n (GeneralLinearGroup.map f g.1, GeneralLinearGroup.map f g.2) := by
  refine Units.ext ?_
  change ((fromBlocks g.1.1 0 0 g.2.1).submatrix _ _).map f = (fromBlocks _ 0 0 _).submatrix _ _
  rw [← submatrix_map, fromBlocks_map, Matrix.map_zero _ (map_zero f),
    Matrix.map_zero _ (map_zero f)]
  rfl

/-- A block matrix after an injective ring homomorphism is one before. -/
lemma mem_range_blk {A B : Type*} [CommRing A] [CommRing B] {f : A →+* B}
    (hf : Function.Injective f) {m n : ℕ} {g : GL (Fin (m + n)) A}
    (h : GeneralLinearGroup.map f g ∈ (blk B m n).range) : g ∈ (blk A m n).range := by
  obtain ⟨x, hx⟩ := h
  have z (g : GL (Fin (m + n)) A) (x) (hx : blk B m n x = GeneralLinearGroup.map f g) :
      g.1 = (fromBlocks (g.1.submatrix (finSumFinEquiv ∘ .inl) (finSumFinEquiv ∘ .inl)) 0 0
        (g.1.submatrix (finSumFinEquiv ∘ .inr) (finSumFinEquiv ∘ .inr))).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    have h := congrArg (fun y : GL (Fin (m + n)) B ↦ y.1 i j) hx
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    have h' : fromBlocks x.1.1 0 0 x.2.1 i j = f (g.1 (finSumFinEquiv i) (finSumFinEquiv j)) := by
      rw [← GeneralLinearGroup.map_apply, ← h]
      change _ = fromBlocks x.1.1 0 0 x.2.1 _ _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · exact hf (h'.symm.trans (map_zero f).symm)
    · exact hf (h'.symm.trans (map_zero f).symm)
    · rfl
  have hx' : blk B m n x⁻¹ = GeneralLinearGroup.map f g⁻¹ := by rw [map_inv, map_inv, hx]
  have e₁ := z g x hx
  have e₂ := z g⁻¹ x⁻¹ hx'
  have m₁ := g.mul_inv
  have m₂ := g.inv_mul
  rw [e₁, e₂, submatrix_mul_equiv, fromBlocks_multiply] at m₁
  rw [e₁, e₂, submatrix_mul_equiv, fromBlocks_multiply] at m₂
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at m₁ m₂
  have o : ∀ {M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) A},
      M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm = 1 → M = fromBlocks 1 0 0 1 := by
    intro M h
    have := congrArg (fun N : Matrix _ _ A ↦ N.submatrix finSumFinEquiv finSumFinEquiv) h
    simpa [submatrix_submatrix] using this
  obtain ⟨a₁, -, -, a₂⟩ := fromBlocks_inj.1 (o m₁)
  obtain ⟨b₁, -, -, b₂⟩ := fromBlocks_inj.1 (o m₂)
  exact ⟨(⟨_, _, a₁, b₁⟩, ⟨_, _, a₂, b₂⟩), Units.ext e₁.symm⟩

lemma coe_sr_dsum (A : Type*) [CommRing A] (k : Fin t.rank ⊕ Fin t.rank) (a : Multiplicative A) :
    ((sr (dsum D E hD) A k a).1 : GL (Fin (D.dim + E.dim)) A) =
      blk A D.dim E.dim ((sr D A k a : GL (Fin D.dim) A), (sr E A k a : GL (Fin E.dim) A)) := by
  let d := max (nilpotencyClass (rop (dsum D E hD) k))
    (max (nilpotencyClass (rop D k)) (nilpotencyClass (rop E k)))
  let X (n : ℕ) : Matrix (Fin (D.dim + E.dim)) (Fin (D.dim + E.dim)) ℤ :=
    (fromBlocks (dmat D k n) 0 0 (dmat E k n)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  refine Units.ext ((coe_sr_eq (dsum D E hD) k d (le_max_left _ _) X (fun n _ s ↦ ?_) a).trans ?_)
  · obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective s
    have hs (F : Fin (D.dim + E.dim) → D.carrier × E.carrier) :
        ∑ r, F r = ∑ r, F (finSumFinEquiv (.inl r)) + ∑ r, F (finSumFinEquiv (.inr r)) := by
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    change Associative.dividedPower n (rop (dsum D E hD) k)
      (sumBasis D E (finSumFinEquiv s) : D.carrier × E.carrier) =
        ∑ r, X n r (finSumFinEquiv s) • (sumBasis D E r : D.carrier × E.carrier)
    rw [dividedPower_dsum, hs]
    simp only [X, submatrix_apply, Equiv.symm_apply_apply, sumBasis_inl, sumBasis_inr]
    rcases s with s | s
    · simp only [sumBasis_inl, fromBlocks_apply₁₁, fromBlocks_apply₂₁, map_zero, sum_dmat,
        Prod.smul_mk, smul_zero]
      exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
    · simp only [sumBasis_inr, fromBlocks_apply₁₂, fromBlocks_apply₂₂, map_zero, sum_dmat,
        Prod.smul_mk, smul_zero]
      exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  · change (∑ n ∈ Finset.range d, a.toAdd ^ n • ((X n).map (Int.cast : ℤ → A) :
      Matrix (Fin (D.dim + E.dim)) (Fin (D.dim + E.dim)) A)) =
        (fromBlocks _ 0 0 _).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    rw [coe_sr_eq D k d ((le_max_left _ _).trans (le_max_right _ _)) _ (fun n _ ↦ sum_dmat D k n) a,
      coe_sr_eq E k d ((le_max_right _ _).trans (le_max_right _ _)) _ (fun n _ ↦ sum_dmat E k n) a]
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.sum_apply]
    rcases i with i | i <;> rcases j with j | j <;>
      simp [X, Matrix.sum_apply]

/-- The block matrices whose blocks are points. -/
def blkPts (A : Type*) [CommRing A] : Subgroup (GL (Fin (D.dim + E.dim)) A) :=
  ((D.points A).prod (E.points A)).map (blk A D.dim E.dim)

lemma points_dsum_le (A : Type u) [CommRing A] : (dsum D E hD).points A ≤ blkPts D E A := by
  have h₀ := universalPoint_mem (dsum D E hD) (dsum_weightLattice D E hD)
    (fun A _ ↦ blkPts D E A)
    (fun A B _ _ f hf g hg ↦ by
      obtain ⟨x, hx, e⟩ := hg
      obtain ⟨y, hy⟩ := mem_range_blk hf ⟨x, e⟩
      have e' : blk _ D.dim E.dim x =
          GeneralLinearGroup.map f (blk _ D.dim E.dim y) := e.trans (congrArg _ hy.symm)
      rw [blk_injective _ _ _ (e'.trans (map_blk f _ _ y))] at hx
      exact ⟨y, ⟨mem_points_of_map D hf hx.1, mem_points_of_map E hf hx.2⟩, hy⟩)
    (fun A _ k a ↦ ⟨_, ⟨(sr D A k a).2, (sr E A k a).2⟩, (coe_sr_dsum D E hD A k a).symm⟩)
  intro g hg
  obtain ⟨x, hx, e⟩ := h₀
  let φ := (dsum D E hD).evalRingHom ⟨g, hg⟩
  have h₁ : GeneralLinearGroup.map φ ((dsum D E hD).universalPoint).1 = g :=
    (coe_pmap _ φ _).symm.trans (congrArg Subtype.val (pmap_eval (dsum D E hD) ⟨g, hg⟩))
  exact ⟨(GeneralLinearGroup.map φ x.1, GeneralLinearGroup.map φ x.2),
    ⟨map_mem_points D φ hx.1, map_mem_points E φ hx.2⟩,
    (map_blk φ _ _ x).symm.trans ((congrArg (GeneralLinearGroup.map φ) e).trans h₁)⟩

/-- The pair of the blocks of a point. -/
def pairP (A : Type u) [CommRing A] : (dsum D E hD).points A →* D.points A × E.points A :=
  ((D.points A).prodEquiv (E.points A)).toMonoidHom.comp
    ((((D.points A).prod (E.points A)).equivMapOfInjective _
      (blk_injective A D.dim E.dim)).symm.toMonoidHom.comp
        (Subgroup.inclusion (points_dsum_le D E hD A)))

lemma pairP_eq {A : Type u} [CommRing A] {g : (dsum D E hD).points A} {x : D.points A}
    {y : E.points A} (h : blk A D.dim E.dim (x, y) = (g.1 : GL (Fin (D.dim + E.dim)) A)) :
    pairP D E hD A g = (x, y) := by
  have e : ((D.points A).prod (E.points A)).equivMapOfInjective _ (blk_injective A D.dim E.dim)
      ⟨(x, y), x.2, y.2⟩ = Subgroup.inclusion (points_dsum_le D E hD A) g := Subtype.ext h
  exact congrArg ((D.points A).prodEquiv (E.points A))
    ((MulEquiv.symm_apply_eq (((D.points A).prod (E.points A)).equivMapOfInjective _
      (blk_injective A D.dim E.dim))).2 e.symm)

lemma blk_pairP {A : Type u} [CommRing A] (g : (dsum D E hD).points A) :
    blk A D.dim E.dim ((pairP D E hD A g).1, (pairP D E hD A g).2) =
      (g.1 : GL (Fin (D.dim + E.dim)) A) := by
  obtain ⟨⟨x, y⟩, h, e⟩ := points_dsum_le D E hD A g.2
  rw [pairP_eq D E hD (x := ⟨x, h.1⟩) (y := ⟨y, h.2⟩) e]
  exact e

lemma pairP_map {A : Type u} {B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (g : (dsum D E hD).points A) : pairP D E hD B (pmap _ f g) =
      (pmap D f (pairP D E hD A g).1, pmap E f (pairP D E hD A g).2) := by
  refine pairP_eq D E hD ?_
  rw [coe_pmap, coe_pmap]
  exact (map_blk f _ _ _).symm.trans ((congrArg (GeneralLinearGroup.map f)
    (blk_pairP D E hD g)).trans (coe_pmap (dsum D E hD) f g).symm)

lemma pairP_sr {A : Type u} [CommRing A] (k) (a : Multiplicative A) :
    pairP D E hD A (sr _ A k a) = (sr D A k a, sr E A k a) :=
  pairP_eq D E hD (coe_sr_dsum D E hD A k a).symm

/-- The group of the sum is the group of the first datum. -/
def fstE (A : Type u) [CommRing A] : (dsum D E hD).points A ≃* D.points A :=
  MulEquiv.ofBijective ((MonoidHom.fst _ _).comp (pairP D E hD A))
    (bijective_of_root _ D (dsum_weightLattice D E hD) hD
      (fun A _ ↦ (MonoidHom.fst _ _).comp (pairP D E hD A))
      (fun _ _ _ _ f g ↦ congrArg Prod.fst (pairP_map D E hD f g))
      (fun _ _ k a ↦ congrArg Prod.fst (pairP_sr D E hD k a)) _
      fun _ _ f g ↦ congrArg Prod.fst (pairP_map D E hD f g))

include hE in
lemma snd_bijective (A : Type u) [CommRing A] :
    Function.Bijective ((MonoidHom.snd _ _).comp (pairP D E hD A)) :=
  bijective_of_root _ E (dsum_weightLattice D E hD) hE
    (fun A _ ↦ (MonoidHom.snd _ _).comp (pairP D E hD A))
    (fun _ _ _ _ f g ↦ congrArg Prod.snd (pairP_map D E hD f g))
    (fun _ _ k a ↦ congrArg Prod.snd (pairP_sr D E hD k a)) _
    fun _ _ f g ↦ congrArg Prod.snd (pairP_map D E hD f g)

/-- The group of the sum is the group of the second datum. -/
def sndE (A : Type u) [CommRing A] : (dsum D E hD).points A ≃* E.points A :=
  MulEquiv.ofBijective _ (snd_bijective D E hD hE A)

/-- *The groups of two Chevalley data of the same type with full weight lattice are isomorphic*,
over every commutative ring. -/
def dataEquiv (A : Type u) [CommRing A] : D.points A ≃* E.points A :=
  (fstE D E hD A).symm.trans (sndE D E hD hE A)

lemma dataEquiv_eq {A : Type u} [CommRing A] (g : (dsum D E hD).points A) :
    dataEquiv D E hD hE A (pairP D E hD A g).1 = (pairP D E hD A g).2 :=
  congrArg (sndE D E hD hE A) ((fstE D E hD A).symm_apply_apply g)

/-- The isomorphism is natural in the ring. -/
theorem dataEquiv_map {A : Type u} {B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (x : D.points A) : dataEquiv D E hD hE B (pmap D f x) = pmap E f (dataEquiv D E hD hE A x) := by
  obtain ⟨g, rfl⟩ := (fstE D E hD A).surjective x
  have h := dataEquiv_eq D E hD hE (pmap _ f g)
  rw [pairP_map] at h
  exact h.trans (congrArg (pmap E f) (dataEquiv_eq D E hD hE g).symm)

/-- The isomorphism is the identity on the simple root subgroups. -/
theorem dataEquiv_sr {A : Type u} [CommRing A] (k) (a : Multiplicative A) :
    dataEquiv D E hD hE A (sr D A k a) = sr E A k a := by
  have h := dataEquiv_eq D E hD hE (sr _ A k a)
  rwa [pairP_sr] at h

end Sum

end AtlasOfSpheres.Chevalley
