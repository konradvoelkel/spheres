import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.List.Sublists
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# Conditional: a group from its last page, for many cells at once

*Conditional.* The general part for the unstable groups. A *cell* is a finite group `G` with the
last page of a spectral sequence that converges to it: a decreasing filtration, the orders of its
layers, and multiplication by $`2` on the layers, `h0`. Nothing here is about spheres.

A class on the last page is *killed by* $`2^k` if it has a representative $`x` with $`2^k x = 0`
(`Page.killed`). Such classes are obtained in three ways, all proved here:

* *from the degrees*: $`h_0^k` of the class is zero, and every class of filtration at least
  $`f + k + 1` is $`h_0^k` of a class above $`f` (`Page.mem_killed_of_absorbed`);
* *from a map*: a homomorphism takes representatives to representatives (`Page.map_mem_killed`);
* *sums*, as the killed classes form a group.

`Page.nonempty_addEquiv` then gives the group: if chains $`c, h_0 c, \ldots, h_0^{k-1} c` of
classes form a basis of all layers, and each $`c` is killed by $`2^k`, the group is the product of
the $`\mathbb{Z}/2^k`. A *hidden extension* is exactly a failure of the last condition.

## Classes as numbers

A layer of dimension $`d` is $`\mathbb{F}_2^d`, and a class is written as a natural number, its
binary digits being the coordinates (`vec`). So the data of a cell is a list of layers, each a list
of the images under `h0` of its basis classes (`Cell`), and all conditions on the data are decidable.

## Main definitions

* `Cell`: the data of a cell; `Cell.dim`, `Cell.h0`, `Cell.pow`.
* `Page`: the hypothesis that a group has this last page.
* `Page.killed`: the classes killed by $`2^k`.
* `Tower`, `Cell.Fits`: chains that form a basis.

## Generality

The prime is $`2`, and the filtration is indexed by $`\mathbb{N}`. Hidden extensions could be
allowed in the chains, by giving each multiple its own filtration; no cell needs that here, so it
is not done.
-/

namespace AtlasOfSpheres.Conditional.Cells

/-! ## Classes as numbers -/

/-- The vector with the binary digits of `m` as coordinates. -/
def vec (d m : ℕ) : Fin d → ZMod 2 := fun i ↦ if m.testBit i then 1 else 0

@[simp] lemma vec_zero (d : ℕ) : vec d 0 = 0 := by
  funext i
  simp [vec]

lemma vec_xor (d a b : ℕ) : vec d (a ^^^ b) = vec d a + vec d b := by
  funext i
  simp only [vec, Pi.add_apply, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

/-- The sum of the classes `cols[i]` over the binary digits `i` of `m`. -/
def apply : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, m => (if m.testBit 0 then c else 0) ^^^ apply cs (m / 2)

/-- The linear map with the columns `cols`. -/
def linear (d e : ℕ) (cols : List ℕ) : (Fin d → ZMod 2) →+ (Fin e → ZMod 2) where
  toFun v := ∑ i, v i • vec e (cols.getD i 0)
  map_zero' := by simp
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]

lemma linear_vec (e : ℕ) : ∀ (cols : List ℕ) (m : ℕ),
    linear cols.length e cols (vec cols.length m) = vec e (apply cols m)
  | [], m => by simp [linear, apply]
  | c :: cs, m => by
    have ih := linear_vec e cs (m / 2)
    simp only [linear, AddMonoidHom.coe_mk, ZeroHom.coe_mk, List.length_cons] at ih ⊢
    rw [Fin.sum_univ_succ, apply, vec_xor, ← ih]
    congr 1
    · cases h : m.testBit 0 <;> simp [vec, h]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [vec, Nat.testBit_succ]

/-! ## The data of a cell -/

/-- *The last page of a cell*: for each filtration the images under `h0` of its basis classes, as
classes of the next filtration. -/
structure Cell where
  /-- The layers, from filtration `0`. -/
  layers : List (List ℕ)

namespace Cell

variable (C : Cell)

/-- The dimension of the layer of filtration `f`. -/
def dim (f : ℕ) : ℕ := (C.layers.getD f []).length

/-- Multiplication by $`2` from filtration `f`, on classes as vectors. -/
def h0 (f : ℕ) : (Fin (C.dim f) → ZMod 2) →+ (Fin (C.dim (f + 1)) → ZMod 2) :=
  linear (C.dim f) (C.dim (f + 1)) (C.layers.getD f [])

/-- Multiplication by $`2^k` from filtration `f`, on classes as vectors. -/
def iter (f : ℕ) : (k : ℕ) → (Fin (C.dim f) → ZMod 2) →+ (Fin (C.dim (f + k)) → ZMod 2)
  | 0 => AddMonoidHom.id _
  | k + 1 => (C.h0 (f + k)).comp (iter f k)

/-- Multiplication by $`2^k` from filtration `f`, on classes as numbers. -/
def pow (f : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | k + 1, m => apply (C.layers.getD (f + k) []) (pow f k m)

lemma h0_vec (f m : ℕ) :
    C.h0 f (vec (C.dim f) m) = vec (C.dim (f + 1)) (apply (C.layers.getD f []) m) :=
  linear_vec _ _ _

lemma iter_vec (f m : ℕ) : ∀ k, C.iter f k (vec (C.dim f) m) = vec (C.dim (f + k)) (C.pow f k m)
  | 0 => rfl
  | k + 1 => by
    show C.h0 (f + k) (C.iter f k (vec (C.dim f) m)) =
      vec (C.dim (f + k + 1)) (apply (C.layers.getD (f + k) []) (C.pow f k m))
    rw [iter_vec f m k]
    exact C.h0_vec _ _

/-- The sum of all dimensions. -/
def total : ℕ := (C.layers.map List.length).sum

lemma dim_eq_zero {f : ℕ} (h : C.layers.length ≤ f) : C.dim f = 0 := by
  simp [dim, List.getElem?_eq_none h]

lemma sum_dim : ∑ f ∈ Finset.range C.layers.length, C.dim f = C.total := by
  obtain ⟨l⟩ := C
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.length_cons, Finset.sum_range_succ']
    simp only [dim, total, List.getD_cons_succ, List.getD_cons_zero, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih, add_comm]

end Cell

/-! ## The hypothesis -/

/-- *The group `G` has the last page `C`*: convergence, and multiplication by $`2`. -/
structure Page (G : Type*) [AddCommGroup G] (C : Cell) where
  /-- The filtration. -/
  stage : ℕ → AddSubgroup G
  /-- It decreases. -/
  anti : Antitone stage
  /-- It begins with the whole group. -/
  stage_zero : stage 0 = ⊤
  /-- It ends with zero. -/
  stage_top : stage C.layers.length = ⊥
  /-- The class of an element of filtration `f` on the last page. -/
  symb : ∀ f, stage f →+ (Fin (C.dim f) → ZMod 2)
  /-- Each class has a representative. -/
  surj : ∀ f, Function.Surjective (symb f)
  /-- The elements of class zero are those of higher filtration. -/
  symb_eq_zero : ∀ f (x : stage f), symb f x = 0 ↔ (x : G) ∈ stage (f + 1)
  /-- $`2` raises the filtration. -/
  two_mem : ∀ f, ∀ x ∈ stage f, 2 • x ∈ stage (f + 1)
  /-- On classes it is `h0`. -/
  symb_two : ∀ f (x : stage f),
    symb (f + 1) ⟨2 • (x : G), two_mem f x x.2⟩ = C.h0 f (symb f x)

namespace Page

variable {G : Type*} [AddCommGroup G] {C : Cell} (P : Page G C)

/-- $`2^k x` has filtration $`f + k`, and its class is $`h_0^k` of that of `x`. -/
lemma pow_nsmul (f : ℕ) (x : P.stage f) : ∀ k, ∃ h : 2 ^ k • (x : G) ∈ P.stage (f + k),
    P.symb (f + k) ⟨_, h⟩ = C.iter f k (P.symb f x)
  | 0 => by
    have h : 2 ^ 0 • (x : G) = x := by rw [pow_zero, one_nsmul]
    exact ⟨show 2 ^ 0 • (x : G) ∈ P.stage f by rw [h]; exact x.2,
      congrArg (P.symb f) (Subtype.ext h)⟩
  | k + 1 => by
    obtain ⟨h, e⟩ := pow_nsmul f x k
    have h2 : 2 ^ (k + 1) • (x : G) = 2 • 2 ^ k • (x : G) := by rw [pow_succ', mul_nsmul']
    refine ⟨h2 ▸ P.two_mem _ _ h, ?_⟩
    show P.symb (f + k + 1) ⟨2 ^ (k + 1) • (x : G), _⟩ = C.h0 (f + k) (C.iter f k (P.symb f x))
    rw [← e, ← P.symb_two]
    exact congrArg (P.symb (f + k + 1)) (Subtype.ext h2)

/-- *The classes of filtration `f` killed by* $`2^k`: those with a representative `x` such that
$`2^k x = 0`. -/
def killed (k f : ℕ) : AddSubgroup (Fin (C.dim f) → ZMod 2) where
  carrier := {c | ∃ x : P.stage f, 2 ^ k • (x : G) = 0 ∧ P.symb f x = c}
  zero_mem' := ⟨0, by simp, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, by simp [hx, hy], map_add _ _ _⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, by simp [hx], map_neg _ _⟩

/-- *A map takes killed classes to killed classes.* What is assumed of the map `φ` is only what it
does to filtration `f`: it goes to filtration `g`, and on classes it is `T`. -/
theorem map_mem_killed {G' : Type*} [AddCommGroup G'] {C' : Cell} {P' : Page G' C'} {k f g : ℕ}
    (φ : G' →+ G) (h : ∀ x ∈ P'.stage f, φ x ∈ P.stage g)
    (T : (Fin (C'.dim f) → ZMod 2) →+ (Fin (C.dim g) → ZMod 2))
    (hT : ∀ x : P'.stage f, P.symb g ⟨φ x, h x x.2⟩ = T (P'.symb f x))
    {c : Fin (C'.dim f) → ZMod 2} (hc : c ∈ P'.killed k f) : T c ∈ P.killed k g := by
  obtain ⟨x, hx, rfl⟩ := hc
  exact ⟨⟨φ x, h x x.2⟩, by simp [← map_nsmul, hx], hT x⟩

/-- Every element of filtration at least $`f + k + 1` is $`2^k` times one of filtration above `f`,
if each of these layers is $`h_0^k` of a layer above `f`. -/
lemma exists_pow_nsmul {f k : ℕ}
    (h : ∀ e, f < e → Function.Surjective (C.iter e k)) :
    ∀ n g, C.layers.length ≤ g + n → f + k < g →
      ∀ t ∈ P.stage g, ∃ y ∈ P.stage (f + 1), 2 ^ k • y = t := by
  intro n
  induction n with
  | zero =>
    intro g hg _ t ht
    have h0 : t = 0 := by
      have := P.anti (show C.layers.length ≤ g by lia) ht
      rwa [P.stage_top, AddSubgroup.mem_bot] at this
    exact ⟨0, zero_mem _, by simp [h0]⟩
  | succ n ih =>
    intro g hg hfg t ht
    obtain ⟨e, rfl⟩ : ∃ e, g = e + k := ⟨g - k, by lia⟩
    obtain ⟨b, hb⟩ := h e (by lia) (P.symb (e + k) ⟨t, ht⟩)
    obtain ⟨y, rfl⟩ := P.surj e b
    obtain ⟨hy, ey⟩ := P.pow_nsmul e y k
    have ht' : t - 2 ^ k • (y : G) ∈ P.stage (e + k + 1) := by
      refine (P.symb_eq_zero (e + k) (⟨t, ht⟩ - ⟨_, hy⟩)).1 ?_
      rw [map_sub, ey, hb, sub_self]
    obtain ⟨z, hz, ez⟩ := ih (e + k + 1) (by lia) (by lia) _ ht'
    exact ⟨z + y, add_mem hz (P.anti (show f + 1 ≤ e by lia) y.2), by
      rw [nsmul_add, ez, sub_add_cancel]⟩

/-- *From the degrees*: a class with $`h_0^k = 0` is killed by $`2^k` if every layer of filtration
at least $`f + k + 1` is $`h_0^k` of one above `f`. -/
theorem mem_killed_of_absorbed {f k : ℕ} {c : Fin (C.dim f) → ZMod 2} (hc : C.iter f k c = 0)
    (h : ∀ e, f < e → Function.Surjective (C.iter e k)) : c ∈ P.killed k f := by
  obtain ⟨x, rfl⟩ := P.surj f c
  obtain ⟨hx, ex⟩ := P.pow_nsmul f x k
  have h1 : 2 ^ k • (x : G) ∈ P.stage (f + k + 1) := (P.symb_eq_zero _ _).1 (ex.trans hc)
  obtain ⟨y, hy, ey⟩ := P.exists_pow_nsmul h C.layers.length (f + k + 1) (by lia) (by lia) _ h1
  have hyf : y ∈ P.stage f := P.anti (Nat.le_succ f) hy
  refine ⟨x - ⟨y, hyf⟩, by simp [nsmul_sub, ey], ?_⟩
  rw [map_sub, (P.symb_eq_zero f ⟨y, hyf⟩).2 hy, sub_zero]

/-! ### The order -/

include P

lemma card_stage (f : ℕ) : Nat.card (P.stage f) = 2 ^ C.dim f * Nat.card (P.stage (f + 1)) := by
  have hker : Nat.card (P.symb f).ker = Nat.card (P.stage (f + 1)) :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1, (P.symb_eq_zero f x.1).1 x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, P.anti (Nat.le_succ f) x.2⟩, (P.symb_eq_zero f _).2 x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (P.symb f).ker, hker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ (P.surj f)).toEquiv]
  simp

/-- *The order* is $`2` to the sum of the dimensions of the layers. -/
theorem card_eq : Nat.card G = 2 ^ C.total := by
  have key : ∀ n, Nat.card (P.stage 0) =
      2 ^ (∑ f ∈ Finset.range n, C.dim f) * Nat.card (P.stage n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [ih, P.card_stage n, Finset.sum_range_succ, pow_add, mul_assoc]
  have h := key C.layers.length
  rw [P.stage_top, AddSubgroup.card_bot, mul_one, C.sum_dim, P.stage_zero,
    AddSubgroup.card_top] at h
  exact h

lemma finite : Finite G :=
  Nat.finite_of_card_ne_zero (by rw [P.card_eq]; exact (Nat.two_pow_pos _).ne')

end Page

/-! ## The group -/

/-- A chain $`c, h_0 c, \ldots, h_0^{k-1} c`: it gives a summand $`\mathbb{Z}/2^k`. -/
structure Tower where
  /-- The filtration of `c`. -/
  filtration : ℕ
  /-- The length of the chain. -/
  length : ℕ
  /-- The class `c`. -/
  gen : ℕ

namespace Cell

variable (C : Cell) (T : List Tower)

/-- The numbers of the chains that have a class in filtration `h`. -/
def meeting (T : List Tower) (h : ℕ) : List (Fin T.length) :=
  (List.finRange T.length).filter
    fun i ↦ decide ((T.get i).filtration ≤ h ∧ h < (T.get i).filtration + (T.get i).length)

/-- *The chains form a basis of all layers*: there are as many classes as the dimensions add up
to, and no sum of some of the classes of one layer is zero. -/
structure Fits : Prop where
  /-- The lengths add up to the dimensions. -/
  total : (T.map Tower.length).sum = C.total
  /-- Independence in each layer. -/
  independent : ∀ h < C.layers.length, ∀ s ∈ (meeting T h).sublists, s ≠ [] →
    (s.map fun i ↦ vec (C.dim h)
      (C.pow (T.get i).filtration (h - (T.get i).filtration) (T.get i).gen)).sum ≠ 0
  /-- Every chain lies in the layers. -/
  lt : ∀ t ∈ T, t.filtration + t.length ≤ C.layers.length

end Cell

namespace Page

variable {G : Type*} [AddCommGroup G] {C : Cell} (P : Page G C)

/-- `pow_nsmul` with a name for the filtration of the multiple. -/
lemma pow_nsmul_of_eq {f m k h : ℕ} (x : P.stage f) (hx : P.symb f x = vec (C.dim f) m)
    (e : h = f + k) :
    ∃ hm : 2 ^ k • (x : G) ∈ P.stage h, P.symb h ⟨_, hm⟩ = vec (C.dim h) (C.pow f k m) := by
  subst e
  obtain ⟨hm, em⟩ := P.pow_nsmul f x k
  exact ⟨hm, by rw [em, hx, C.iter_vec]⟩

/-- *The group*: if the chains of `T` form a basis of all layers, and the first class of each
chain is killed by $`2` to the length of the chain, then the group is the product of the cyclic
groups of these orders. -/
theorem nonempty_addEquiv (P : Page G C) (T : List Tower) (hT : C.Fits T)
    (hk : ∀ t ∈ T, vec (C.dim t.filtration) t.gen ∈ P.killed t.length t.filtration) :
    Nonempty (G ≃+ ∀ i : Fin T.length, ZMod (2 ^ (T.get i).length)) := by
  have hrep : ∀ i : Fin T.length, ∃ x : P.stage (T.get i).filtration,
      2 ^ (T.get i).length • (x : G) = 0 ∧
        P.symb _ x = vec (C.dim (T.get i).filtration) (T.get i).gen :=
    fun i ↦ hk _ (List.get_mem T i)
  choose x hx0 hx using hrep
  let φ : ∀ i, ZMod (2 ^ (T.get i).length) →+ G := fun i ↦
    ZMod.lift _ ⟨zmultiplesHom G (x i : G), by
      rw [zmultiplesHom_apply, natCast_zsmul, hx0]⟩
  have hφ : ∀ i a, φ i a = a.val • (x i : G) := fun i a ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Int.cast_natCast]
    rw [ZMod.lift_coe, zmultiplesHom_apply, natCast_zsmul]
  let Φ : (∀ i : Fin T.length, ZMod (2 ^ (T.get i).length)) →+ G :=
    AddMonoidHom.mk' (fun a ↦ ∑ i, φ i (a i)) fun a b ↦ by
      simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  have hΦ : ∀ a, Φ a = ∑ i, (a i).val • (x i : G) := fun a ↦ by
    change ∑ i, φ i (a i) = _
    exact Finset.sum_congr rfl fun i _ ↦ hφ i (a i)
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra h0
    -- the two-adic valuations of the coefficients that are not zero
    have hval : ∀ i, a i ≠ 0 → ∃ v u, v < (T.get i).length ∧ (a i).val = 2 ^ v * (2 * u + 1) := by
      intro i hi
      have hpos : (a i).val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
      obtain ⟨v, m, hm, e⟩ := Nat.exists_eq_two_pow_mul_odd hpos
      obtain ⟨u, rfl⟩ := hm
      refine ⟨v, u, ?_, e⟩
      have h1 : 2 ^ v < 2 ^ (T.get i).length :=
        lt_of_le_of_lt (e ▸ Nat.le_mul_of_pos_right _ (by lia)) (ZMod.val_lt (a i))
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h1
    choose! v u hv hu using hval
    let S : Finset (Fin T.length) := {i | a i ≠ 0}
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
      exact ⟨i, by simpa [S] using hi⟩
    -- the lowest filtration that occurs
    obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image (fun i ↦ (T.get i).filtration + v i) hS
    set h := (T.get i₀).filtration + v i₀ with hh
    have hi₀a : a i₀ ≠ 0 := by simpa [S] using hi₀
    have hN : h < C.layers.length :=
      lt_of_lt_of_le (Nat.add_lt_add_left (hv i₀ hi₀a) _) (hT.lt _ (List.get_mem T i₀))
    let s := (List.finRange T.length).filter
      fun i ↦ decide (a i ≠ 0 ∧ (T.get i).filtration + v i = h)
    have hmem : ∀ i, i ∈ s ↔ a i ≠ 0 ∧ (T.get i).filtration + v i = h := by simp [s]
    have hsub : s.Sublist (Cell.meeting T h) := by
      refine List.monotone_filter_right _ fun i hi ↦ ?_
      obtain ⟨hi, e⟩ := of_decide_eq_true hi
      have := hv i hi
      exact decide_eq_true (by lia)
    refine hT.independent h hN s (List.mem_sublists.2 hsub)
      (List.ne_nil_of_mem ((hmem i₀).2 ⟨hi₀a, rfl⟩)) ?_
    -- the sum of the leading terms has filtration above `h`
    have hmv : ∀ i ∈ s, h = (T.get i).filtration + v i := fun i hi ↦ ((hmem i).1 hi).2.symm
    let y : Fin T.length → P.stage h := fun i ↦
      if hi : i ∈ s then
        ⟨_, (P.pow_nsmul_of_eq (x i) (hx i) (hmv i hi)).1⟩
      else 0
    have hy : ∀ i ∈ s, (y i : G) = 2 ^ v i • (x i : G) ∧ P.symb h (y i) = vec (C.dim h)
        (C.pow (T.get i).filtration (h - (T.get i).filtration) (T.get i).gen) := by
      intro i hi
      have hyi : y i = ⟨_, (P.pow_nsmul_of_eq (x i) (hx i) (hmv i hi)).1⟩ := dite_eq_left hi
      rw [hyi]
      refine ⟨rfl, ?_⟩
      rw [show h - (T.get i).filtration = v i by have := hmv i hi; lia]
      exact (P.pow_nsmul_of_eq (x i) (hx i) (hmv i hi)).2
    have hrest : ∀ i, (a i).val • (x i : G) - (if i ∈ s then 2 ^ v i • (x i : G) else 0) ∈
        P.stage (h + 1) := by
      intro i
      by_cases hi : a i = 0
      · simp [hi, hmem]
      obtain ⟨hm1, _⟩ := P.pow_nsmul_of_eq (k := v i + 1)
        (h := (T.get i).filtration + (v i + 1)) (x i) (hx i) rfl
      have hle : h ≤ (T.get i).filtration + v i := hmin i (by simpa [S] using hi)
      have hodd : (a i).val • (x i : G) =
          2 ^ v i • (x i : G) + u i • 2 ^ (v i + 1) • (x i : G) := by
        rw [hu i hi, smul_smul, ← add_nsmul]
        congr 1
        rw [pow_succ]
        ring
      have h2 : u i • 2 ^ (v i + 1) • (x i : G) ∈ P.stage (h + 1) :=
        nsmul_mem (P.anti (by lia) hm1) _
      rw [hodd]
      split_ifs with hs
      · rwa [add_sub_cancel_left]
      · have hlt : h < (T.get i).filtration + v i :=
          lt_of_le_of_ne hle fun e ↦ hs ((hmem i).2 ⟨hi, e.symm⟩)
        obtain ⟨hm0, _⟩ := P.pow_nsmul_of_eq (k := v i)
          (h := (T.get i).filtration + v i) (x i) (hx i) rfl
        rw [sub_zero]
        exact add_mem (P.anti (by lia) hm0) h2
    have hsum : ((s.map y).sum : G) ∈ P.stage (h + 1) := by
      have hnd : s.Nodup := (List.nodup_finRange _).filter _
      have e1 : ((s.map y).sum : G) = ∑ i, if i ∈ s then 2 ^ v i • (x i : G) else 0 :=
        calc ((s.map y).sum : G) = (s.map fun i ↦ 2 ^ v i • (x i : G)).sum := by
              rw [← AddSubgroup.subtype_apply, map_list_sum, List.map_map]
              exact congrArg _ (List.map_congr_left fun i hi ↦ (hy i hi).1)
          _ = ∑ i ∈ s.toFinset, 2 ^ v i • (x i : G) := (List.sum_toFinset _ hnd).symm
          _ = ∑ i, if i ∈ s then 2 ^ v i • (x i : G) else 0 := by
              rw [← Finset.sum_filter]
              exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
      have e2 : ∑ i, ((a i).val • (x i : G) - if i ∈ s then 2 ^ v i • (x i : G) else 0) =
          -((s.map y).sum : G) := by
        rw [Finset.sum_sub_distrib, ← e1, ← hΦ, ha, zero_sub]
      have := sum_mem (t := Finset.univ) fun i _ ↦ hrest i
      rwa [e2, neg_mem_iff] at this
    have h3 := (P.symb_eq_zero h (s.map y).sum).2 hsum
    rw [map_list_sum, List.map_map] at h3
    exact (congrArg List.sum (List.map_congr_left fun i hi ↦ (hy i hi).2.symm)).trans h3
  have := P.finite
  have hcard : Nat.card (∀ i : Fin T.length, ZMod (2 ^ (T.get i).length)) = Nat.card G := by
    rw [Nat.card_pi, P.card_eq, ← hT.total]
    simp only [Nat.card_zmod]
    rw [Finset.prod_pow_eq_pow_sum, ← List.sum_ofFn]
    congr 1
    exact congrArg List.sum ((List.ofFn_getElem_eq_map T Tower.length))
  exact ⟨(AddEquiv.ofBijective Φ (hinj.bijective_of_nat_card_le hcard.ge)).symm⟩

/-! ### From a known group -/

lemma killed_le_ker (k f : ℕ) : P.killed k f ≤ (C.iter f k).ker := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨h, e⟩ := P.pow_nsmul f x k
  rw [AddMonoidHom.mem_ker, ← e, show (⟨_, h⟩ : P.stage (f + k)) = 0 from Subtype.ext hx,
    map_zero]

/-- The elements killed by $`2^k`, filtration by filtration. -/
lemma card_torsion (k : ℕ) :
    Nat.card (nsmulAddMonoidHom (2 ^ k) : G →+ G).ker =
      ∏ f ∈ Finset.range C.layers.length, Nat.card (P.killed k f) := by
  set T : AddSubgroup G := (nsmulAddMonoidHom (2 ^ k)).ker with hT
  have hmem : ∀ x, x ∈ T ↔ 2 ^ k • x = 0 := fun x ↦ by simp [hT]
  have step : ∀ f, Nat.card (T ⊓ P.stage f : AddSubgroup G) =
      Nat.card (P.killed k f) * Nat.card (T ⊓ P.stage (f + 1) : AddSubgroup G) := by
    intro f
    let s : (T ⊓ P.stage f : AddSubgroup G) →+ (Fin (C.dim f) → ZMod 2) :=
      (P.symb f).comp (AddSubgroup.inclusion inf_le_right)
    have hr : s.range = P.killed k f := by
      ext c
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨_, (hmem _).1 x.2.1, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, (hmem _).2 hx, x.2⟩, rfl⟩
    have hk : Nat.card s.ker = Nat.card (T ⊓ P.stage (f + 1) : AddSubgroup G) :=
      Nat.card_congr
        { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, (P.symb_eq_zero f _).1 x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, x.2.1, P.anti (Nat.le_succ f) x.2.2⟩,
            (P.symb_eq_zero f _).2 x.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup s.ker, hk,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange s).toEquiv, hr]
  have key : ∀ n, Nat.card (T ⊓ P.stage 0 : AddSubgroup G) =
      (∏ f ∈ Finset.range n, Nat.card (P.killed k f)) *
        Nat.card (T ⊓ P.stage n : AddSubgroup G) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [ih, step n, Finset.prod_range_succ, mul_assoc]
  have h := key C.layers.length
  rw [P.stage_top, inf_bot_eq, AddSubgroup.card_bot, mul_one, P.stage_zero, inf_top_eq] at h
  exact h

/-- *From a known group*: if the group is the product of the $`\mathbb{Z}/2^{e_i}`, and the order
of its elements killed by $`2^k` is as large as the last page allows, then every class with
$`h_0^k = 0` is killed by $`2^k`. -/
theorem mem_killed_of_group {ι : Type} [Fintype ι] {e : ι → ℕ}
    (hG : Nonempty (G ≃+ ∀ i, ZMod (2 ^ e i))) {k : ℕ}
    (hc : ∏ i, 2 ^ min (e i) k =
      ∏ f ∈ Finset.range C.layers.length, Nat.card (C.iter f k).ker)
    {f : ℕ} (hf : f < C.layers.length) {c : Fin (C.dim f) → ZMod 2} (h : C.iter f k c = 0) :
    c ∈ P.killed k f := by
  obtain ⟨φ⟩ := hG
  have hT : Nat.card (nsmulAddMonoidHom (2 ^ k) : G →+ G).ker = ∏ i, 2 ^ min (e i) k := by
    have e1 : (nsmulAddMonoidHom (2 ^ k) : G →+ G).ker ≃
        ∀ i, (nsmulAddMonoidHom (2 ^ k) : ZMod (2 ^ e i) →+ ZMod (2 ^ e i)).ker :=
      (φ.toEquiv.subtypeEquiv fun x ↦ by
          simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
          change _ ↔ ∀ i, 2 ^ k • φ x i = 0
          rw [← φ.map_eq_zero_iff, map_nsmul, funext_iff]
          rfl).trans (Equiv.subtypePiEquivPi (p := fun i (a : ZMod (2 ^ e i)) ↦
            a ∈ (nsmulAddMonoidHom (2 ^ k) : ZMod (2 ^ e i) →+ ZMod (2 ^ e i)).ker))
    rw [Nat.card_congr e1, Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod]
    rcases le_total (e i) k with h | h
    · rw [min_eq_left h, Nat.gcd_eq_left (pow_dvd_pow 2 h)]
    · rw [min_eq_right h, Nat.gcd_eq_right (pow_dvd_pow 2 h)]
  have hfin : ∀ g, Nat.card (P.killed k g) ≤ Nat.card (C.iter g k).ker := fun g ↦
    Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective (P.killed_le_ker k g))
  have hprod : ∏ g ∈ Finset.range C.layers.length, Nat.card (P.killed k g) =
      ∏ g ∈ Finset.range C.layers.length, Nat.card (C.iter g k).ker := by
    rw [← P.card_torsion, hT, hc]
  have heq : Nat.card (P.killed k f) = Nat.card (C.iter f k).ker := by
    refine le_antisymm (hfin f) (le_of_not_gt fun hlt ↦ hprod.not_lt ?_)
    exact Finset.prod_lt_prod₀ (fun g _ ↦ Nat.card_pos (α := P.killed k g)) (fun g _ ↦ hfin g)
      ⟨f, Finset.mem_range.2 hf, hlt⟩
  have := AddSubgroup.eq_of_le_of_card_ge (P.killed_le_ker k f) heq.ge
  rw [this]
  exact h

end Page

end AtlasOfSpheres.Conditional.Cells
