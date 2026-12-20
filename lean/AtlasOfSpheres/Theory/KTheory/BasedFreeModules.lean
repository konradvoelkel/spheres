import AtlasOfSpheres.Theory.KTheory.GrothendieckWittHigher
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Homology.Homotopy

/-!
# Free modules with a coded basis

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`BasedFree R`: the free `R`-modules of finite rank with a basis indexed by a coded finite set, with
matrices as morphisms. It is equivalent to the category of finite free modules, and it has two
equalities that modules have only up to isomorphism: base change along `φ : R → R'`
(`BasedFree.baseChange`, apply `φ` to the entries) is strictly functorial and commutes strictly with
the dual (`BasedFree.baseChangeHom`). The presheaves `GW^{[n]}` of `HermitianKSpectrum.lean` are
functors for this reason.

The code of the basis is an inductive type, so that direct sums (`BasedFree.sum`) and duals are
given by formulas.
-/

open CategoryTheory Limits Opposite

namespace AtlasOfSpheres

universe u

/-- Codes of finite sets: the empty set, a point, disjoint unions. -/
inductive BasisCode : Type
  | empty : BasisCode
  | point : BasisCode
  | sum : BasisCode → BasisCode → BasisCode

namespace BasisCode

/-- The finite set of a code. -/
def El : BasisCode → Type
  | empty => Empty
  | point => Unit
  | sum a b => El a ⊕ El b

/-- The set of a code is finite. -/
instance instFintypeEl : ∀ a : BasisCode, Fintype a.El
  | empty => inferInstanceAs (Fintype Empty)
  | point => inferInstanceAs (Fintype Unit)
  | sum a b => @instFintypeSum _ _ (instFintypeEl a) (instFintypeEl b)

/-- The set of a code has decidable equality. -/
instance instDecidableEqEl : ∀ a : BasisCode, DecidableEq a.El
  | empty => inferInstanceAs (DecidableEq Empty)
  | point => inferInstanceAs (DecidableEq Unit)
  | sum a b => @instDecidableEqSum _ _ (instDecidableEqEl a) (instDecidableEqEl b)

end BasisCode

/-- **The based free modules of finite rank** over `R`: an object is a code of its basis. -/
def BasedFree (_R : Type u) : Type :=
  BasisCode

namespace BasedFree

/-- The basis. -/
def El {R : Type u} (a : BasedFree R) : Type :=
  BasisCode.El a

/-- The basis is finite. -/
instance {R : Type u} (a : BasedFree R) : Fintype a.El :=
  BasisCode.instFintypeEl a

/-- The basis has decidable equality. -/
instance {R : Type u} (a : BasedFree R) : DecidableEq a.El :=
  BasisCode.instDecidableEqEl a

variable (R : Type u) [CommRing R]

/-- Based free modules with matrices as morphisms; composition is the product of matrices. -/
instance : Category.{u} (BasedFree R) where
  Hom a b := Matrix a.El b.El R
  id a := (1 : Matrix a.El a.El R)
  comp {a b c} (f : Matrix a.El b.El R) (g : Matrix b.El c.El R) := f * g
  id_comp f := Matrix.one_mul f
  comp_id f := Matrix.mul_one f
  assoc f g h := Matrix.mul_assoc f g h

variable {R}

/-- The matrix of a morphism. -/
def toMat {a b : BasedFree R} (f : a ⟶ b) : Matrix a.El b.El R :=
  f

/-- The morphism of a matrix. -/
def ofMat {a b : BasedFree R} (f : Matrix a.El b.El R) : a ⟶ b :=
  f

/-- Morphisms add as matrices. -/
instance instAddCommGroupHom (a b : BasedFree R) : AddCommGroup (a ⟶ b) :=
  inferInstanceAs (AddCommGroup (Matrix a.El b.El R))

/-- Morphisms form an `R`-module, as matrices. -/
instance (a b : BasedFree R) : Module R (a ⟶ b) :=
  inferInstanceAs (Module R (Matrix a.El b.El R))

/-- Composition is additive in the first variable (distributivity of the matrix product). -/
theorem add_comp_aux {a b c : BasedFree R} (f f' : a ⟶ b) (g : b ⟶ c) :
    (f + f') ≫ g = f ≫ g + f' ≫ g :=
  Matrix.add_mul (show Matrix a.El b.El R from f) (show Matrix a.El b.El R from f')
    (show Matrix b.El c.El R from g)

/-- Composition is additive in the second variable (distributivity of the matrix product). -/
theorem comp_add_aux {a b c : BasedFree R} (f : a ⟶ b) (g g' : b ⟶ c) :
    f ≫ (g + g') = f ≫ g + f ≫ g' :=
  Matrix.mul_add (show Matrix a.El b.El R from f) (show Matrix b.El c.El R from g)
    (show Matrix b.El c.El R from g')

/-- Based free modules form a preadditive category. -/
instance : Preadditive (BasedFree R) where
  homGroup a b := instAddCommGroupHom a b
  add_comp _ _ _ f f' g := add_comp_aux f f' g
  comp_add _ _ _ f g g' := comp_add_aux f g g'

/-- Based free modules form an `R`-linear category. -/
instance : Linear R (BasedFree R) where
  smul_comp _ _ _ r f g := Matrix.smul_mul r f g
  comp_smul _ _ _ f r g := Matrix.mul_smul f r g

/-- The module of rank zero. -/
def zero (R : Type u) : BasedFree R :=
  BasisCode.empty

/-- The module of rank one. -/
def one (R : Type u) : BasedFree R :=
  BasisCode.point

/-- The module of rank zero is a zero object. -/
theorem isZero_zero : IsZero (zero R) where
  unique_to _ := ⟨⟨⟨(0 : _ ⟶ _)⟩, fun _ ↦ Matrix.ext fun i ↦ (show Empty from i).elim⟩⟩
  unique_from _ := ⟨⟨⟨(0 : _ ⟶ _)⟩, fun _ ↦ Matrix.ext fun _ i ↦ (show Empty from i).elim⟩⟩

/-! ## Direct sums -/

/-- The direct sum, with the disjoint union as basis. -/
def sum (a b : BasedFree R) : BasedFree R :=
  BasisCode.sum a b

/-- The morphism of a block matrix. -/
def blk {a b c d : BasedFree R} (f : a ⟶ c) (g : a ⟶ d) (h : b ⟶ c) (k : b ⟶ d) :
    sum a b ⟶ sum c d :=
  Matrix.fromBlocks f g h k

variable {a b c d a' b' c' d' : BasedFree R}

/-- Block matrices multiply blockwise. -/
@[simp]
theorem blk_comp (f : a ⟶ c) (g : a ⟶ d) (h : b ⟶ c) (k : b ⟶ d)
    (f' : c ⟶ a') (g' : c ⟶ b') (h' : d ⟶ a') (k' : d ⟶ b') :
    blk f g h k ≫ blk f' g' h' k' =
      blk (f ≫ f' + g ≫ h') (f ≫ g' + g ≫ k') (h ≫ f' + k ≫ h') (h ≫ g' + k ≫ k') :=
  Matrix.fromBlocks_multiply f g h k f' g' h' k'

/-- Block matrices add blockwise. -/
theorem blk_add (f f' : a ⟶ c) (g g' : a ⟶ d) (h h' : b ⟶ c) (k k' : b ⟶ d) :
    blk f g h k + blk f' g' h' k' = blk (f + f') (g + g') (h + h') (k + k') :=
  Matrix.fromBlocks_add f g h k f' g' h' k'

/-- The negative of a block matrix is blockwise. -/
theorem blk_neg (f : a ⟶ c) (g : a ⟶ d) (h : b ⟶ c) (k : b ⟶ d) :
    -blk f g h k = blk (-f) (-g) (-h) (-k) :=
  Matrix.fromBlocks_neg f g h k

/-- A sign `±1` times a block matrix is blockwise. -/
theorem blk_units_smul (ε : ℤˣ) (f : a ⟶ c) (g : a ⟶ d) (h : b ⟶ c) (k : b ⟶ d) :
    ε • blk f g h k = blk (ε • f) (ε • g) (ε • h) (ε • k) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · simp [blk_neg]

/-- The identity of a direct sum is the block identity matrix. -/
theorem blk_one : blk (𝟙 a) 0 0 (𝟙 b) = 𝟙 (sum a b) :=
  Matrix.fromBlocks_one (l := a.El) (m := b.El) (α := R)

/-- The block matrix with zero blocks is zero. -/
theorem blk_zero : blk (0 : a ⟶ c) (0 : a ⟶ d) (0 : b ⟶ c) (0 : b ⟶ d) = 0 :=
  Matrix.fromBlocks_zero

/-- The direct sum of two zero objects is a zero object. -/
theorem isZero_sum (ha : IsZero a) (hb : IsZero b) : IsZero (sum a b) := by
  rw [IsZero.iff_id_eq_zero] at ha hb ⊢
  rw [← blk_one, ha, hb, blk_zero]

/-- The first inclusion. -/
def inl : a ⟶ sum a b :=
  Matrix.fromCols (1 : Matrix a.El a.El R) (0 : Matrix a.El b.El R)

/-- The second inclusion. -/
def inr : b ⟶ sum a b :=
  Matrix.fromCols (0 : Matrix b.El a.El R) (1 : Matrix b.El b.El R)

/-- The first projection. -/
def fst : sum a b ⟶ a :=
  Matrix.fromRows (1 : Matrix a.El a.El R) (0 : Matrix b.El a.El R)

/-- The second projection. -/
def snd : sum a b ⟶ b :=
  Matrix.fromRows (0 : Matrix a.El b.El R) (1 : Matrix b.El b.El R)

/-- `inl ≫ fst = 𝟙`. -/
theorem inl_fst : (inl : a ⟶ sum a b) ≫ fst = 𝟙 a := by
  change Matrix.fromCols (1 : Matrix a.El a.El R) (0 : Matrix a.El b.El R) *
    Matrix.fromRows (1 : Matrix a.El a.El R) (0 : Matrix b.El a.El R) = (1 : Matrix a.El a.El R)
  simp [Matrix.fromCols_mul_fromRows]

/-- `inl ≫ snd = 0`. -/
theorem inl_snd : (inl : a ⟶ sum a b) ≫ snd = 0 := by
  change Matrix.fromCols (1 : Matrix a.El a.El R) (0 : Matrix a.El b.El R) *
    Matrix.fromRows (0 : Matrix a.El b.El R) (1 : Matrix b.El b.El R) = (0 : Matrix a.El b.El R)
  simp [Matrix.fromCols_mul_fromRows]

/-- `inr ≫ fst = 0`. -/
theorem inr_fst : (inr : b ⟶ sum a b) ≫ fst = 0 := by
  change Matrix.fromCols (0 : Matrix b.El a.El R) (1 : Matrix b.El b.El R) *
    Matrix.fromRows (1 : Matrix a.El a.El R) (0 : Matrix b.El a.El R) = (0 : Matrix b.El a.El R)
  simp [Matrix.fromCols_mul_fromRows]

/-- `inr ≫ snd = 𝟙`. -/
theorem inr_snd : (inr : b ⟶ sum a b) ≫ snd = 𝟙 b := by
  change Matrix.fromCols (0 : Matrix b.El a.El R) (1 : Matrix b.El b.El R) *
    Matrix.fromRows (0 : Matrix a.El b.El R) (1 : Matrix b.El b.El R) = (1 : Matrix b.El b.El R)
  simp [Matrix.fromCols_mul_fromRows]

/-- `fst ≫ inl` is the projection onto the first summand, in block form. -/
theorem fst_inl : (fst : sum a b ⟶ a) ≫ inl = blk (𝟙 a) (0 : a ⟶ b) (0 : b ⟶ a) (0 : b ⟶ b) := by
  change Matrix.fromRows (1 : Matrix a.El a.El R) (0 : Matrix b.El a.El R) *
    Matrix.fromCols (1 : Matrix a.El a.El R) (0 : Matrix a.El b.El R) =
      Matrix.fromBlocks (1 : Matrix a.El a.El R) 0 0 (0 : Matrix b.El b.El R)
  ext (i | i) (j | j) <;> simp

/-- `snd ≫ inr` is the projection onto the second summand, in block form. -/
theorem snd_inr : (snd : sum a b ⟶ b) ≫ inr = blk (0 : a ⟶ a) (0 : a ⟶ b) (0 : b ⟶ a) (𝟙 b) := by
  change Matrix.fromRows (0 : Matrix a.El b.El R) (1 : Matrix b.El b.El R) *
    Matrix.fromCols (0 : Matrix b.El a.El R) (1 : Matrix b.El b.El R) =
      Matrix.fromBlocks (0 : Matrix a.El a.El R) 0 0 (1 : Matrix b.El b.El R)
  ext (i | i) (j | j) <;> simp

/-- The direct sum with `inl`, `inr`, `fst`, `snd` is a biproduct. -/
instance : HasBinaryBiproducts (BasedFree R) where
  has_binary_biproduct a b := hasBinaryBiproduct_of_total
    { pt := sum a b, fst := fst, snd := snd, inl := inl, inr := inr
      inl_fst := inl_fst, inl_snd := inl_snd, inr_fst := inr_fst, inr_snd := inr_snd } (by
        change fst ≫ inl + snd ≫ inr = 𝟙 _
        rw [fst_inl, snd_inr, blk_add, ← blk_one]
        simp)

/-! ## The duality -/

/-- The transposed matrix. -/
def tr (f : a ⟶ b) : b ⟶ a :=
  Matrix.transpose (show Matrix a.El b.El R from f)

/-- The transpose reverses composition: `(f g)ᵀ = gᵀ fᵀ`. -/
theorem tr_comp (f : a ⟶ b) (g : b ⟶ c) : tr (f ≫ g) = tr g ≫ tr f :=
  Matrix.transpose_mul _ _

/-- The transpose of the identity is the identity. -/
theorem tr_id : tr (𝟙 a) = 𝟙 a :=
  Matrix.transpose_one (n := a.El) (α := R)

/-- The transpose of a block matrix exchanges the off-diagonal blocks and transposes each block. -/
theorem tr_blk (f : a ⟶ c) (g : a ⟶ d) (h : b ⟶ c) (k : b ⟶ d) :
    tr (blk f g h k) = blk (tr f) (tr h) (tr g) (tr k) :=
  Matrix.fromBlocks_transpose f g h k

/-- The duality `a ↦ Hom(a, R)`, with the dual basis: the transposed matrices. -/
def dualFunctor (R : Type u) [CommRing R] : (BasedFree R)ᵒᵖ ⥤ BasedFree R where
  obj a := a.unop
  map f := tr f.unop
  map_id _ := tr_id
  map_comp _ _ := tr_comp _ _

/-- The duality is additive. -/
instance : (dualFunctor R).Additive where
  map_add := rfl

/-- **The based free modules with the duality `Hom(-, R)`**; the double dual is the identity. -/
def duality (R : Type u) [CommRing R] : DualityData (BasedFree R) where
  D := dualFunctor R
  η := NatIso.ofComponents (fun a ↦ Iso.refl a) fun f ↦ by
    change f ≫ 𝟙 _ = 𝟙 _ ≫ tr (tr f)
    rw [Category.comp_id, Category.id_comp]
    rfl
  triangle a := by
    change 𝟙 a ≫ tr (𝟙 a) = 𝟙 a
    rw [tr_id, Category.comp_id]

/-! ## Base change -/

variable {R' : Type u} [CommRing R'] {R'' : Type u} [CommRing R'']

/-- **Base change along `φ : R → R'`**: the same basis, `φ` on the entries. -/
def baseChange (φ : R →+* R') : BasedFree R ⥤ BasedFree R' where
  obj a := a
  map {a b} f := Matrix.map (show Matrix a.El b.El R from f) φ
  map_id a := show Matrix.map (1 : Matrix (El (R := R) a) (El (R := R) a) R) φ =
    (1 : Matrix (El (R := R) a) (El (R := R) a) R') from
      Matrix.map_one φ φ.map_zero φ.map_one
  map_comp _ _ := Matrix.map_mul

/-- Base change is additive. -/
instance (φ : R →+* R') : (baseChange φ).Additive where
  map_add := Matrix.map_add φ φ.map_add _ _

/-- Base change of a block matrix is blockwise. -/
theorem baseChange_blk (φ : R →+* R') (f : a ⟶ c) (g : a ⟶ d) (h : b ⟶ c) (k : b ⟶ d) :
    (baseChange φ).map (blk f g h k) = blk ((baseChange φ).map f) ((baseChange φ).map g)
      ((baseChange φ).map h) ((baseChange φ).map k) :=
  Matrix.fromBlocks_map f g h k φ

/-- Base change of `s f` is `φ(s)` times the base change of `f`. -/
theorem baseChange_smul (φ : R →+* R') (s : R) (f : a ⟶ b) :
    (baseChange φ).map (s • f) = φ s • (baseChange φ).map f :=
  Matrix.ext fun _ _ ↦ φ.map_mul _ _

/-- Base change commutes with the duality, strictly. -/
def baseChangeHom (φ : R →+* R') : DualityData.Hom (duality R) (duality R') where
  F := baseChange φ
  φ := NatIso.ofComponents (fun a ↦ Iso.refl _) fun f ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    rfl
  compat a := by
    change 𝟙 _ ≫ tr (𝟙 _) = (baseChange φ).map (𝟙 _) ≫ 𝟙 _
    rw [tr_id, CategoryTheory.Functor.map_id]

end BasedFree
end AtlasOfSpheres
