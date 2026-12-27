import AtlasOfSpheres.Theory.Motivic.MotivicSpin
import AtlasOfSpheres.Theory.Motivic.MotivicStableGroups

/-!
# The stable split spin group

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three. For the map `stab_mspin` of the
atlases of the split groups.

* `splitPad`: a vector of the split form of rank `n`, extended by zero to a vector of rank `n'`. It
  needs `n / 2 ≤ n' / 2` and `n % 2 ≤ n' % 2`: the hyperbolic planes go to the first planes, the
  line of an odd form goes to the line.
* `spinExtend`: the homomorphism of functors `Spinₙ → Spinₙ'` that it induces, over every
  commutative ring.
* `spinStableFunctor`: the functor `R ↦ Spin(R) = ⋃ Spin₂ₘ₊₁(R)`, the colimit along the inclusions
  `Spin₂ₘ₊₁ → Spin₂ₘ₊₃`.
* `spinToStable`: the inclusions `Spinₙ → Spin` for every `n`, on the pointed motivic spaces.

## Main results

* `spinExtend_ι`: the image of an element of `Spinₙ` moves the vectors of rank `n` as before, and
  `spinExtend_commute`: it fixes the vectors orthogonal to them.
* `spinExtend_comp`: the inclusions compose.
* `spinExtend_toStable`: the maps to the stable group are compatible with all these inclusions.

## What is not proved

* Anything about the inclusion `Spin₂ₘ₊₁ → Spin₂ₘ₊₂`, which is not of the form above: the line goes
  to the diagonal of the new plane, and in characteristic `2` the diagonal is its own orthogonal
  complement. If `2` is invertible, the composite with `Spin₂ₘ₊₂ → Spin₂ₘ₊₃` differs from
  `spinExtend` by an isometry of the form of rank `2m + 3`, hence by an automorphism of the target.
  So the union does not depend on the choice, and neither does the question whether a map into it is
  bijective or surjective on homotopy sheaves. This is our argument in words, not in Lean. In
  characteristic `2` there is no such isometry (the line is orthogonal to everything, the diagonal
  is not), and we do not claim that the two unions agree. The statements on `stab_mspin` assume that
  the characteristic is not `2`.
* That the maps `Spin₂ₘ₊₁ → Spin₂ₘ₊₃` are injective, so that the colimit is a union.
* Any homotopy sheaf of the stable group, and the stable range.

## Generality

Every commutative ring, also in characteristic `2`. No source was read for this file.
-/

universe u

open CategoryTheory Limits CliffordAlgebra

noncomputable section

namespace AtlasOfSpheres

/-! ### Extension by zero -/

section Pad

variable {R A : Type u} [CommRing R] [CommRing A]

/-- A family extended by zero to a longer one, or cut to a shorter one. -/
def pad (a b : ℕ) (x : Fin a → R) : Fin b → R :=
  fun i ↦ if h : i.1 < a then x ⟨i.1, h⟩ else 0

lemma pad_add (a b : ℕ) (x y : Fin a → R) : pad a b (x + y) = pad a b x + pad a b y := by
  ext i
  by_cases h : i.1 < a <;> simp [pad, h]

lemma pad_smul (a b : ℕ) (r : R) (x : Fin a → R) : pad a b (r • x) = r • pad a b x := by
  ext i
  by_cases h : i.1 < a <;> simp [pad, h]

lemma pad_map (a b : ℕ) (f : R →+* A) (x : Fin a → R) : pad a b (f ∘ x) = f ∘ pad a b x := by
  ext i
  by_cases h : i.1 < a <;> simp [pad, h]

lemma pad_pad {a b c : ℕ} (h : a ≤ b) (x : Fin a → R) : pad b c (pad a b x) = pad a c x := by
  ext i
  by_cases ha : i.1 < a
  · simp [pad, ha, ha.trans_le h]
  · by_cases hb : i.1 < b <;> simp [pad, ha, hb]

lemma pad_self (a : ℕ) (x : Fin a → R) : pad a a x = x := by
  ext i
  simp [pad]

/-- The sum of products splits into the part from the short families and the rest. -/
lemma sum_pad {a b : ℕ} (h : a ≤ b) (x y : Fin a → R) (x' y' : Fin b → R) (hx : pad b a x' = 0)
    (hy : pad b a y' = 0) : ∑ i, (pad a b x + x') i * (pad a b y + y') i =
      ∑ i, x i * y i + ∑ i, x' i * y' i := by
  have hs : ∑ i, x i * y i = ∑ i, pad a b x i * pad a b y i :=
    Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _
      (fun i hi ↦ by
        have : ¬ i.1 < a := fun hi' ↦ hi ⟨⟨i.1, hi'⟩, rfl⟩
        simp [pad, this])
      fun i ↦ by simp [pad]
  rw [hs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i.1 < a
  · have h₁ : x' i = 0 := by simpa [pad] using congrFun hx ⟨i.1, hi⟩
    have h₂ : y' i = 0 := by simpa [pad] using congrFun hy ⟨i.1, hi⟩
    simp [h₁, h₂]
  · simp [pad, hi]

end Pad

section Extend

variable (R : Type u) [CommRing R] (n n' : ℕ)

/-- A vector of the split form of rank `n`, extended by zero (or cut) to one of rank `n'`. -/
def splitPad : SplitModule R n →ₗ[R] SplitModule R n' where
  toFun v := (pad _ _ v.1, pad _ _ v.2.1, pad _ _ v.2.2)
  map_add' v w := by simp [pad_add]
  map_smul' r v := by simp [pad_smul]

variable {n n'}

/-- The inclusions `Spinₙ → Spinₙ'` of this file exist for these ranks. -/
def PadLE (n n' : ℕ) : Prop := n / 2 ≤ n' / 2 ∧ n % 2 ≤ n' % 2

lemma PadLE.trans {n n' n'' : ℕ} (h : PadLE n n') (h' : PadLE n' n'') : PadLE n n'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

lemma PadLE.odd {m m' : ℕ} (h : m ≤ m') : PadLE (2 * m + 1) (2 * m' + 1) :=
  ⟨by omega, by omega⟩

/-- Every `Spinₙ` has an inclusion into the one of rank `2 ⌊n/2⌋ + 1`, which is `n` or `n + 1`. -/
lemma PadLE.toOdd (n : ℕ) : PadLE n (2 * (n / 2) + 1) := ⟨by omega, by omega⟩

variable {R}

/-- The split form on a vector of rank `n` plus one whose first coordinates are `0`. -/
lemma splitForm_pad_add (h : PadLE n n') (v : SplitModule R n) {w : SplitModule R n'}
    (hw : splitPad R n' n w = 0) :
    splitForm R n' (splitPad R n n' v + w) = splitForm R n v + splitForm R n' w := by
  have h₁ : pad _ _ w.1 = 0 := congrArg Prod.fst hw
  have h₂ : pad _ _ w.2.1 = 0 := congrArg (fun x ↦ x.2.1) hw
  have h₃ : pad _ _ w.2.2 = 0 := congrArg (fun x ↦ x.2.2) hw
  rw [splitForm_apply, splitForm_apply, splitForm_apply]
  refine (congrArg₂ (· + ·) (sum_pad h.1 v.1 v.2.1 w.1 w.2.1 h₁ h₂)
    (sum_pad h.2 v.2.2 v.2.2 w.2.2 w.2.2 h₃ h₃)).trans ?_
  ring

/-- The extension by zero is an isometry. -/
lemma splitForm_pad (h : PadLE n n') (v : SplitModule R n) :
    splitForm R n' (splitPad R n n' v) = splitForm R n v := by
  simpa using splitForm_pad_add h v (w := 0) (map_zero _)

/-- The extended vectors are orthogonal to those whose first coordinates are `0`. -/
lemma polar_splitPad (h : PadLE n n') (v : SplitModule R n) {w : SplitModule R n'}
    (hw : splitPad R n' n w = 0) :
    QuadraticMap.polar (splitForm R n') (splitPad R n n' v) w = 0 := by
  rw [QuadraticMap.polar, splitForm_pad_add h v hw, splitForm_pad h]
  ring

lemma splitPad_splitPad {n'' : ℕ} (h : PadLE n n') (v : SplitModule R n) :
    splitPad R n' n'' (splitPad R n n' v) = splitPad R n n'' v :=
  Prod.ext (pad_pad h.1 _) (Prod.ext (pad_pad h.1 _) (pad_pad h.2 _))

lemma splitPad_self (v : SplitModule R n) : splitPad R n n v = v :=
  Prod.ext (pad_self _ _) (Prod.ext (pad_self _ _) (pad_self _ _))

/-- The map of Clifford algebras of the extension by zero. -/
def cliffordExtend (h : PadLE n n') : SplitClifford R n →ₐ[R] SplitClifford R n' :=
  CliffordAlgebra.map ⟨splitPad R n n', splitForm_pad h⟩

@[simp] lemma cliffordExtend_ι (h : PadLE n n') (v : SplitModule R n) :
    cliffordExtend h (ι _ v) = ι _ (splitPad R n n' v) :=
  map_apply_ι _ v

lemma cliffordExtend_reverse (h : PadLE n n') (x : SplitClifford R n) :
    cliffordExtend h (reverse x) = reverse (cliffordExtend h x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp only [reverse.commutes, AlgHom.commutes]
  | ι v => simp only [reverse_ι, cliffordExtend_ι]
  | mul a b ha hb => simp only [reverse.map_mul, map_mul, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

lemma cliffordExtend_even (h : PadLE n n') {x : SplitClifford R n}
    (hx : x ∈ evenOdd (splitForm R n) 0) : cliffordExtend h x ∈ evenOdd (splitForm R n') 0 := by
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact SetLike.algebraMap_mem_graded _ _
  | add _ _ _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | ι_mul_ι_mul v w x hx ih =>
    rw [map_mul, map_mul, cliffordExtend_ι, cliffordExtend_ι]
    simpa using SetLike.GradedMul.mul_mem (A := evenOdd (splitForm R n'))
      (ι_mul_ι_mem_evenOdd_zero _ _ _) ih

/-- The image of an even element commutes with the vectors orthogonal to the smaller space. -/
lemma cliffordExtend_commute (h : PadLE n n') {x : SplitClifford R n}
    (hx : x ∈ evenOdd (splitForm R n) 0) {w : SplitModule R n'} (hw : splitPad R n' n w = 0) :
    Commute (cliffordExtend h x) (ι _ w) := by
  have key (v) : ι (splitForm R n') (splitPad R n n' v) * ι _ w =
      -(ι _ w * ι _ (splitPad R n n' v)) := by
    rw [eq_neg_iff_add_eq_zero, ι_mul_ι_add_swap, polar_splitPad h v hw, map_zero]
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact Algebra.commutes r _
  | add _ _ _ _ hx hy =>
    rw [map_add]
    exact hx.add_left hy
  | ι_mul_ι_mul v v' x hx ih =>
    rw [map_mul, map_mul, cliffordExtend_ι, cliffordExtend_ι]
    refine Commute.mul_left ?_ ih
    rw [Commute, SemiconjBy, mul_assoc, key, mul_neg, ← mul_assoc, key, neg_mul, neg_neg, mul_assoc]

/-- Every vector is an extended one plus one orthogonal to the smaller space. -/
lemma splitPad_sub (h : PadLE n n') (v : SplitModule R n') :
    splitPad R n' n (v - splitPad R n n' (splitPad R n' n v)) = 0 := by
  rw [map_sub, splitPad_splitPad h, splitPad_self, sub_self]

/-- The inclusion `Spinₙ(R) → Spinₙ'(R)`. -/
def splitSpinExtend (h : PadLE n n') : splitSpin R n →* splitSpin R n' :=
  ((Units.map (cliffordExtend h).toMonoidHom).comp (splitSpin R n).subtype).codRestrict _ <| by
    rintro ⟨a, ha, ha₁, ha₂, ha₃⟩
    refine ⟨cliffordExtend_even h ha, fun v ↦ ?_, fun v ↦ ?_, ?_⟩
    · obtain ⟨w, hw⟩ := ha₁ (splitPad R n' n v)
      refine ⟨splitPad R n n' w + (v - splitPad R n n' (splitPad R n' n v)), ?_⟩
      have h₁ := congrArg (cliffordExtend h) hw
      have h₂ := (cliffordExtend_commute h ha (splitPad_sub h v)).eq
      rw [map_mul, map_mul, cliffordExtend_ι, cliffordExtend_ι] at h₁
      conv_lhs => rw [← add_sub_cancel (splitPad R n n' (splitPad R n' n v)) v]
      rw [map_add, map_add, mul_add, add_mul]
      exact congrArg₂ (· + ·) h₁ h₂
    · obtain ⟨w, hw⟩ := ha₂ (splitPad R n' n v)
      refine ⟨splitPad R n n' w + (v - splitPad R n n' (splitPad R n' n v)), ?_⟩
      have h₁ := congrArg (cliffordExtend h) hw
      have h₂ := (cliffordExtend_commute h ha (splitPad_sub h v)).eq
      rw [map_mul, map_mul, cliffordExtend_ι, cliffordExtend_ι] at h₁
      conv_lhs => rw [← add_sub_cancel (splitPad R n n' (splitPad R n' n v)) v]
      rw [map_add, map_add, mul_add, add_mul]
      exact congrArg₂ (· + ·) h₁ h₂.symm
    · have := congrArg (cliffordExtend h) ha₃
      rwa [map_mul, map_one, cliffordExtend_reverse] at this

lemma coe_splitSpinExtend (h : PadLE n n') (u : splitSpin R n) :
    ((splitSpinExtend h u : (SplitClifford R n')ˣ) : SplitClifford R n') =
      cliffordExtend h ((u : (SplitClifford R n)ˣ) : SplitClifford R n) := rfl

/-- The image of an element of `Spinₙ` moves the vectors of rank `n` as before. -/
lemma spinExtend_ι (h : PadLE n n') (u : splitSpin R n) {v w : SplitModule R n}
    (hw : ((u : (SplitClifford R n)ˣ) : SplitClifford R n) * ι _ v =
      ι _ w * ((u : (SplitClifford R n)ˣ) : SplitClifford R n)) :
    ((splitSpinExtend h u : (SplitClifford R n')ˣ) : SplitClifford R n') *
        ι _ (splitPad R n n' v) =
      ι _ (splitPad R n n' w) *
        ((splitSpinExtend h u : (SplitClifford R n')ˣ) : SplitClifford R n') := by
  rw [coe_splitSpinExtend]
  simpa only [map_mul, cliffordExtend_ι] using congrArg (cliffordExtend h) hw

/-- The image of an element of `Spinₙ` fixes the vectors whose first coordinates are `0`. -/
lemma spinExtend_commute (h : PadLE n n') (u : splitSpin R n) {w : SplitModule R n'}
    (hw : splitPad R n' n w = 0) :
    Commute ((splitSpinExtend h u : (SplitClifford R n')ˣ) : SplitClifford R n') (ι _ w) :=
  cliffordExtend_commute h u.2.1 hw

variable {A : Type u} [CommRing A]

lemma splitPad_map (f : R →+* A) (v : SplitModule R n) :
    splitPad A n n' (splitModuleMap n f v) = splitModuleMap n' f (splitPad R n n' v) :=
  Prod.ext (pad_map _ _ f _) (Prod.ext (pad_map _ _ f _) (pad_map _ _ f _))

lemma cliffordExtend_map (h : PadLE n n') (f : R →+* A) (x : SplitClifford R n) :
    cliffordExtend h (cliffordMap n f x) = cliffordMap n' f (cliffordExtend h x) :=
  DFunLike.congr_fun (clifford_ringHom_ext n
    (g := (cliffordExtend (R := A) h).toRingHom.comp (cliffordMap n f))
    (h := (cliffordMap n' f).comp (cliffordExtend (R := R) h).toRingHom)
    (fun r ↦ by
      change cliffordExtend h (cliffordMap n f (algebraMap R _ r)) =
        cliffordMap n' f (cliffordExtend h (algebraMap R _ r))
      rw [cliffordMap_algebraMap, AlgHom.commutes, AlgHom.commutes, cliffordMap_algebraMap])
    fun v ↦ by
      change cliffordExtend h (cliffordMap n f (ι _ v)) =
        cliffordMap n' f (cliffordExtend h (ι _ v))
      rw [cliffordMap_ι, cliffordExtend_ι, cliffordExtend_ι, cliffordMap_ι, splitPad_map]) x

lemma cliffordExtend_comp {n'' : ℕ} (h : PadLE n n') (h' : PadLE n' n'') (x : SplitClifford R n) :
    cliffordExtend h' (cliffordExtend h x) = cliffordExtend (h.trans h') x := by
  refine DFunLike.congr_fun (f := (cliffordExtend h').comp (cliffordExtend h)) ?_ x
  refine CliffordAlgebra.hom_ext (LinearMap.ext fun v ↦ ?_)
  change cliffordExtend h' (cliffordExtend h (ι _ v)) = cliffordExtend (h.trans h') (ι _ v)
  rw [cliffordExtend_ι, cliffordExtend_ι, cliffordExtend_ι, splitPad_splitPad h]

lemma cliffordExtend_self (h : PadLE n n) (x : SplitClifford R n) : cliffordExtend h x = x := by
  refine DFunLike.congr_fun (g := AlgHom.id R _) ?_ x
  refine CliffordAlgebra.hom_ext (LinearMap.ext fun v ↦ ?_)
  change cliffordExtend h (ι _ v) = ι _ v
  rw [cliffordExtend_ι, splitPad_self]

end Extend

/-! ### The functors -/

variable {n n' n'' : ℕ}

/-- *The inclusion `Spinₙ → Spinₙ'`* of split groups, as functors on commutative rings. -/
def spinExtend (h : PadLE n n') : spinFunctor.{u} n ⟶ spinFunctor.{u} n' where
  app R := GrpCat.ofHom (splitSpinExtend h)
  naturality _ _ f := by
    ext u : 2
    exact Subtype.ext (Units.ext (cliffordExtend_map h f.hom _))

/-- The inclusions compose. -/
lemma spinExtend_comp (h : PadLE n n') (h' : PadLE n' n'') :
    spinExtend.{u} h ≫ spinExtend h' = spinExtend (h.trans h') := by
  ext R u : 4
  exact Subtype.ext (Units.ext (cliffordExtend_comp h h' _))

lemma spinExtend_self (h : PadLE n n) : spinExtend.{u} h = 𝟙 _ := by
  ext R u : 4
  exact Subtype.ext (Units.ext (cliffordExtend_self h _))

/-- The inclusion `Spin₂ₘ₊₁ → Spin₂ₘ₊₃`. -/
def spinStep (m : ℕ) : spinFunctor.{u} (2 * m + 1) ⟶ spinFunctor.{u} (2 * (m + 1) + 1) :=
  spinExtend (.odd m.le_succ)

/-- *The stable split spin group* `R ↦ Spin(R) = ⋃ Spin₂ₘ₊₁(R)`. -/
def spinStableFunctor : CommRingCat.{u} ⥤ GrpCat.{u} :=
  colimit (Functor.ofSequence spinStep.{u})

/-- The inclusion `Spin₂ₘ₊₁ → Spin` into the stable group. -/
def spinOddToStable (m : ℕ) : spinFunctor.{u} (2 * m + 1) ⟶ spinStableFunctor.{u} :=
  colimit.ι (Functor.ofSequence spinStep.{u}) m

/-- The inclusion `Spinₙ → Spin` into the stable group, through `Spin₂ₘ₊₁` with `m = n / 2`. -/
def spinToStableHom (n : ℕ) : spinFunctor.{u} n ⟶ spinStableFunctor.{u} :=
  spinExtend (.toOdd n) ≫ spinOddToStable (n / 2)

/-- The inclusions of the groups of odd rank are compatible. -/
lemma spinExtend_odd_toStable {m m' : ℕ} (h : m ≤ m') :
    spinExtend (.odd h) ≫ spinOddToStable.{u} m' = spinOddToStable m := by
  induction m', h using Nat.le_induction with
  | base => rw [spinExtend_self, Category.id_comp]
  | succ k hk ih =>
    have w : spinExtend (.odd k.le_succ) ≫ spinOddToStable.{u} (k + 1) = spinOddToStable k := by
      have w := colimit.w (Functor.ofSequence spinStep.{u}) (homOfLE (Nat.le_succ k))
      rwa [Functor.ofSequence_map_homOfLE_succ] at w
    rw [← spinExtend_comp (.odd hk) (.odd k.le_succ), Category.assoc, w, ih]

/-- The inclusions into the stable group are compatible with `Spinₙ → Spinₙ'`. -/
lemma spinExtend_toStableHom (h : PadLE n n') :
    spinExtend.{u} h ≫ spinToStableHom n' = spinToStableHom n := by
  rw [spinToStableHom, spinToStableHom, ← spinExtend_odd_toStable h.1,
    ← Category.assoc, ← Category.assoc, spinExtend_comp, spinExtend_comp]

/-- The inclusion `Spinₙ → Spin` of pointed motivic spaces. -/
def spinToStable (S : AlgebraicGeometry.Scheme.{u}) (n : ℕ) :
    grpSpace S (spinFunctor n) ⟶ grpSpace S spinStableFunctor :=
  grpSpaceMap S (spinToStableHom n)

/-- Maps of group-valued functors compose on the pointed motivic spaces. -/
lemma grpSpaceMap_comp (S : AlgebraicGeometry.Scheme.{u}) {G H K : CommRingCat.{u} ⥤ GrpCat.{u}}
    (f : G ⟶ H) (g : H ⟶ K) : grpSpaceMap S f ≫ grpSpaceMap S g = grpSpaceMap S (f ≫ g) :=
  ((ringSpace S).map_comp _ _).symm

/-- The inclusions into `Spin` are compatible with `Spinₙ → Spinₙ'`. -/
lemma spinExtend_toStable (S : AlgebraicGeometry.Scheme.{u}) (h : PadLE n n') :
    grpSpaceMap S (spinExtend h) ≫ spinToStable S n' = spinToStable S n :=
  (grpSpaceMap_comp S _ _).trans (congrArg (grpSpaceMap S) (spinExtend_toStableHom h))

end AtlasOfSpheres

end
