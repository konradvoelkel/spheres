import AtlasOfSpheres.Theory.MilnorWitt.MilnorWittForms
import AtlasOfSpheres.Theory.MilnorWitt.MilnorWittGrading
import AtlasOfSpheres.Theory.Morel.FundamentalIdealSections
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Signature

/-!
# `I¹ = K₁ᴹᵂ/h` for fields

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `F` be a field in which `2` is invertible. The map $`K^{MW}_*(F) \to W(F)`, $`\eta \mapsto 1`,
$`[a] \mapsto \langle a\rangle - 1`, sends $`K^{MW}_1(F)` onto the fundamental ideal `I(F)`
(`MilnorWittK.map_toWitt_degree`). The file proves what its kernel is:

* *the kernel is $`h \cdot K^{MW}_1(F)`* (`toWitt_eq_zero_iff`), so
  $`K^{MW}_1(F)/h \cong I(F)` (`degreeOneModHypEquiv`);
* it consists of the single symbols $`[b^2]`, `b` a unit (`toWitt_eq_zero_iff_exists_sq`);
* on $`K^{MW}_1` it is also the kernel of $`\eta` (`eta_mul_eq_zero_iff`).

## The argument

One inclusion is $`\eta h = 0`. For the other, `⟨a⟩ ↦ [a]` defines an additive map from the
Grothendieck–Witt group to $`K^{MW}_*(F)/h K^{MW}_1(F)` (`formSymHom`): for isometric binary forms
$`\langle a, b\rangle \cong \langle c, d\rangle` one has $`[a] + [b] \equiv [c] + [d]`, by Witt's
chain theorem. It undoes $`x \mapsto \eta x` from $`K^{MW}_1` to $`K^{MW}_0 = GW(F)`, because the
symbols `[a]` generate $`K^{MW}_1` additively (`degree_one_eq_closure_sym`) and
$`\eta [a] = \langle a\rangle - \langle 1\rangle`.

Neither the Milnor conjecture nor any theorem on residues is used.

## Generality

Every field in which `2` is invertible (TauCeti has the rings of forms only then). For every field
the statement is that of Morel's manuscript with the Witt ring of symmetric bilinear forms.

## References

* F. Morel, _`𝔸¹`-algebraic topology over a field_, Corollary 2.47: $`K^W_1(F) \cong I(F)`, where
  $`K^W_* = K^{MW}_*/h`; locator as recorded in `research/lean-plan.md` §3.2.
* F. Morel, _Sur les puissances de l'idéal fondamental de l'anneau de Witt_, Comment. Math. Helv.
  79 (2004), Theorem 2.4 with Remark 5.2: the same in all degrees, characteristic $`\neq 2`.

The proof here is our own.
-/

universe u

open TauCeti QuadraticMap

noncomputable section

namespace AtlasOfSpheres

namespace MilnorWittK

/-! ## The symbols generate `K₁ᴹᵂ` -/

section Ring

variable (R : Type*) [CommRing R]

/-- *The symbols `[a]` generate the group $`K^{MW}_1(R)`*: a monomial with a factor $`\eta` is a
sum of shorter ones, since $`\eta[a][b] = [ab] - [a] - [b]`. -/
theorem degree_one_eq_closure_sym :
    degree R 1 = AddSubgroup.closure (Set.range (sym : Rˣ → MilnorWittK R)) := by
  refine le_antisymm ((AddSubgroup.closure_le _).2 ?_)
    ((AddSubgroup.closure_le _).2 (Set.range_subset_iff.2 sym_mem_degree))
  have key : ∀ (m : ℕ) (l : List Rˣ), l.length = m + 1 →
      eta R ^ m * (l.map sym).prod ∈ AddSubgroup.closure (Set.range (sym : Rˣ → MilnorWittK R)) := by
    intro m
    induction m with
    | zero =>
      intro l hl
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hl
      simpa using AddSubgroup.subset_closure (Set.mem_range_self a)
    | succ m ih =>
      rintro (_ | ⟨a, _ | ⟨b, l⟩⟩) hl
      · simp at hl
      · simp at hl
      have h : eta R * sym a * sym b = sym (a * b) - sym a - sym b := by
        rw [sym_mul]; abel
      have e : eta R ^ (m + 1) * ((a :: b :: l).map sym).prod =
          eta R ^ m * (((a * b) :: l).map sym).prod - eta R ^ m * ((a :: l).map sym).prod -
            eta R ^ m * ((b :: l).map sym).prod := by
        simp only [List.map_cons, List.prod_cons]
        rw [pow_succ, mul_assoc, ← mul_assoc (eta R), ← mul_assoc (eta R * sym a), h, sub_mul,
          sub_mul, mul_sub, mul_sub]
      rw [e]
      simp only [List.length_cons] at hl
      exact sub_mem (sub_mem (ih _ (by simp only [List.length_cons]; omega))
        (ih _ (by simp only [List.length_cons]; omega)))
        (ih _ (by simp only [List.length_cons]; omega))
  rintro x ⟨m, l, h, rfl⟩
  exact key m l (by omega)

end Ring

/-! ## The multiples of `h` in degree one -/

section Field

variable {F : Type*} [Field F]

variable (F) in
/-- The subgroup $`h \cdot K^{MW}_1(F)` of the Milnor–Witt K-theory of `F`. -/
def hypMulOne : AddSubgroup (MilnorWittK F) :=
  (degree F 1).map (AddMonoidHom.mulLeft (hyp F))

/-- `h x` has degree one if `x` has. -/
theorem hyp_mul_mem_degree {x : MilnorWittK F} (hx : x ∈ degree F 1) : hyp F * x ∈ degree F 1 := by
  have h : hyp F ∈ degree F 0 := add_mem one_mem_degree (form_mem_degree (-1))
  have := mul_mem_degree h hx
  rwa [zero_add] at this

/-- `h x` lies in $`h \cdot K^{MW}_1(F)` for `x` of degree one. -/
theorem hyp_mul_mem_hypMulOne {x : MilnorWittK F} (hx : x ∈ degree F 1) :
    hyp F * x ∈ hypMulOne F :=
  ⟨x, hx, rfl⟩

/-- *$`[c^2] = h[c]`.* -/
theorem sym_mul_self_eq_hyp_mul (c : Fˣ) : sym (c * c) = hyp F * sym c := by
  rw [sym_mul, mul_assoc, sym_mul_self', hyp, form]
  noncomm_ring

/-- $`[a c^2] \equiv [a]` modulo `h`. -/
theorem sym_mul_sq_sub_mem (a c : Fˣ) : sym (a * (c * c)) - sym a ∈ hypMulOne F := by
  have e : sym (a * (c * c)) - sym a = hyp F * (form a * sym c) := by
    rw [sym_mul_eq_add_form_mul, add_sub_cancel_left, sym_mul_self_eq_hyp_mul, ← mul_assoc,
      form_mul_comm, mul_assoc]
  rw [e]
  refine hyp_mul_mem_hypMulOne ?_
  simpa using mul_mem_degree (form_mem_degree a) (sym_mem_degree c)

/-- $`[a] \equiv [b]` modulo `h` when `ab` is a square. -/
theorem sym_sub_mem_of_isSquare_mul {a b : Fˣ} (h : IsSquare (a * b)) :
    sym a - sym b ∈ hypMulOne F := by
  obtain ⟨r, hr⟩ := h
  have e : a = b * ((r * b⁻¹) * (r * b⁻¹)) := by
    have hr' : (a : F) * b = r * r := by simpa using congrArg Units.val hr
    have hb : (b : F) ≠ 0 := b.ne_zero
    ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
    linear_combination hr'
  rw [e]
  exact sym_mul_sq_sub_mem b _

/-- *$`[a] + [b] = [s] + [ab/s]` for `a + b = s`*, from the Steinberg relation: an equality in
$`K^{MW}_1(F)`, not only modulo `h`. -/
theorem sym_add_sym {a b s : Fˣ} (hs : (a : F) + b = s) :
    sym a + sym b = sym s + sym (a * b / s) := by
  have h : ((a / s : Fˣ) : F) + (b / s : Fˣ) = 1 := by
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, ← add_div, hs, div_self s.ne_zero]
  have key : sym (a / s) + sym (b / s) = sym (a / s * (b / s)) := by
    rw [sym_mul, mul_assoc, sym_mul_sym_of_add_eq_one h, mul_zero, add_zero]
  have ha : sym a = sym s + form s * sym (a / s) := by
    rw [← sym_mul_eq_add_form_mul, mul_div_cancel]
  have hb : sym b = sym s + form s * sym (b / s) := by
    rw [← sym_mul_eq_add_form_mul, mul_div_cancel]
  have hc : sym (a * b / s) = sym s + form s * sym (a / s * (b / s)) := by
    rw [← sym_mul_eq_add_form_mul]
    congr 1
    rw [div_mul_div_comm, mul_div_assoc', mul_comm s (a * b), mul_div_mul_right_eq_div]
  rw [ha, hb, hc, ← key, mul_add]
  abel

end Field

/-! ## The map from the Grothendieck–Witt group to `K₁ᴹᵂ/h` -/

section Forms

variable {F : Type u} [Field F] [Invertible (2 : F)]

/-- The class of `[a]` modulo $`h \cdot K^{MW}_1(F)`. -/
def symClass (a : Fˣ) : MilnorWittK F ⧸ hypMulOne F := QuotientAddGroup.mk (sym a)

omit [Invertible (2 : F)] in
/-- Units whose product is a square have the same class. -/
theorem symClass_eq_of_isSquare_mul {a b : Fˣ} (h : IsSquare (a * b)) :
    symClass a = symClass b :=
  QuotientAddGroup.eq_iff_sub_mem.2 (sym_sub_mem_of_isSquare_mul h)

omit [Invertible (2 : F)] in
/-- If the binary form `⟨a, b⟩` represents `e`, then $`[a] + [b] \equiv [e] + [abe]` modulo `h`. -/
theorem symClass_add_of_mem_unitValueSet {a b e : Fˣ}
    (h : e ∈ unitValueSet (weightedSumSquares F ![(a : F), (b : F)])) :
    symClass a + symClass b = symClass e + symClass (a * b * e) := by
  obtain ⟨v, hv⟩ := h
  rw [weightedSumSquares_apply, Fin.sum_univ_two] at hv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at hv
  have square : ∀ c d x : Fˣ, (e : Fˣ) = c * (x * x) →
      symClass c + symClass d = symClass e + symClass (c * d * e) := by
    intro c d x he
    have h1 : symClass e = symClass c := symClass_eq_of_isSquare_mul
      ⟨c * x, by rw [he, mul_comm _ c, ← mul_assoc, mul_mul_mul_comm]⟩
    have h2 : symClass (c * d * e) = symClass d := symClass_eq_of_isSquare_mul
      ⟨c * d * x, by rw [he]; ext; simp only [Units.val_mul]; ring⟩
    rw [h1, h2]
  by_cases hx : v 0 = 0
  · have hy : v 1 ≠ 0 := by
      rintro hy
      rw [hx, hy] at hv
      exact e.ne_zero (by rw [← hv]; ring)
    have := square b a (Units.mk0 _ hy) (by ext; rw [← hv, hx]; simp)
    rwa [add_comm, mul_comm b a] at this
  by_cases hy : v 1 = 0
  · exact square a b (Units.mk0 _ hx) (by ext; rw [← hv, hy]; simp)
  have key := sym_add_sym (a := a * (Units.mk0 _ hx * Units.mk0 _ hx))
    (b := b * (Units.mk0 _ hy * Units.mk0 _ hy)) (s := e) (by simpa using hv)
  have key' := congrArg (QuotientAddGroup.mk' (hypMulOne F)) key
  simp only [map_add, QuotientAddGroup.mk'_apply] at key'
  change symClass _ + symClass _ = symClass _ + symClass _ at key'
  have ha : symClass (a * (Units.mk0 _ hx * Units.mk0 _ hx)) = symClass a :=
    symClass_eq_of_isSquare_mul ⟨a * Units.mk0 _ hx, by ext; simp only [Units.val_mul]; ring⟩
  have hb : symClass (b * (Units.mk0 _ hy * Units.mk0 _ hy)) = symClass b :=
    symClass_eq_of_isSquare_mul ⟨b * Units.mk0 _ hy, by ext; simp only [Units.val_mul]; ring⟩
  rw [ha, hb] at key'
  rw [key']
  congr 1
  refine symClass_eq_of_isSquare_mul ⟨a * b * Units.mk0 _ hx * Units.mk0 _ hy, ?_⟩
  rw [div_mul_eq_mul_div, div_eq_iff_eq_mul]
  ext
  simp only [Units.val_mul]
  ring

/-- Isometric binary forms have the same sum of classes. -/
theorem symClass_add_of_equivalent {a b c d : Fˣ}
    (h : (weightedSumSquares F ![(a : F), (b : F)]).Equivalent
      (weightedSumSquares F ![(c : F), (d : F)])) :
    symClass a + symClass b = symClass c + symClass d := by
  obtain ⟨⟨t, ht⟩, e, he, he'⟩ := (equivalent_binary_iff a b c d).1 h
  rw [symClass_add_of_mem_unitValueSet he, symClass_add_of_mem_unitValueSet he']
  congr 1
  refine symClass_eq_of_isSquare_mul ⟨t * e, ?_⟩
  rw [mul_mul_mul_comm, ht, mul_mul_mul_comm]

/-- The sum of the classes `[aᵢ]` of a diagonal form. -/
def symSum (p : RegularFormPresentation F) : MilnorWittK F ⧸ hypMulOne F :=
  ∑ i, symClass (p.2 i)

omit [Invertible (2 : F)] in
/-- Permuting the entries of a diagonal form does not change the sum. -/
theorem symSum_of_permutationStep {n : ℕ} {w w' : Fin n → Fˣ} (h : PermutationStep w w') :
    symSum ⟨n, w⟩ = symSum ⟨n, w'⟩ := by
  obtain ⟨σ, hσ⟩ := h
  exact (Fintype.sum_equiv σ (fun i ↦ symClass (w' i)) (fun i ↦ symClass (w i))
    fun i ↦ by rw [hσ]).symm

/-- Replacing two entries of a diagonal form by an isometric pair does not change the sum. -/
theorem symSum_of_binaryStep {n : ℕ} {w w' : Fin n → Fˣ} (h : BinaryStep w w') :
    symSum ⟨n, w⟩ = symSum ⟨n, w'⟩ := by
  obtain ⟨i, j, hij, hrest, hbin⟩ := h
  have key : ∀ g : Fin n → MilnorWittK F ⧸ hypMulOne F, ∑ k, g k =
      g i + (g j + ∑ k ∈ (Finset.univ.erase i).erase j, g k) := fun g ↦ by
    rw [Finset.add_sum_erase _ g (by simp [hij.symm]), Finset.add_sum_erase _ g (by simp)]
  change ∑ k, symClass (w k) = ∑ k, symClass (w' k)
  rw [key, key, ← add_assoc, ← add_assoc, symClass_add_of_equivalent hbin]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_erase, Finset.mem_erase] at hk
  rw [hrest k hk.2.1 hk.1]

/-- *The sum of the classes `[aᵢ]` depends only on the isometry class of the form*, by Witt's
chain theorem. -/
def symClassHom : RegularFormClass F →+ MilnorWittK F ⧸ hypMulOne F where
  toFun := RegularFormClass.liftDiagonal symSum symSum_of_permutationStep
    symSum_of_binaryStep fun a b h ↦ by
      change ∑ _i : Fin 1, symClass a = ∑ _i : Fin 1, symClass b
      rw [symClass_eq_of_isSquare_mul h]
  map_zero' := by
    rw [RegularFormClass.zero_def, RegularFormClass.liftDiagonal_mk]
    exact Finset.sum_empty
  map_add' x y := by
    induction x, y using Quotient.inductionOn₂ with
    | _ p q =>
      rw [RegularFormClass.mk_add_mk, RegularFormClass.liftDiagonal_mk,
        RegularFormClass.liftDiagonal_mk, RegularFormClass.liftDiagonal_mk]
      change ∑ i : Fin (p.1 + q.1), symClass (Fin.append p.2 q.2 i) = _
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      rfl

/-- The form `⟨a⟩` of rank one goes to the class of `[a]`. -/
@[simp]
theorem symClassHom_line (a : Fˣ) : symClassHom (line a) = symClass a := by
  change ∑ _i : Fin 1, symClass a = symClass a
  simp

/-- *The map $`GW(F) \to K^{MW}_*(F)/h K^{MW}_1(F)`*, $`\langle a\rangle \mapsto [a]`. -/
def formSymHom : WittGrothendieckRing F →+ MilnorWittK F ⧸ hypMulOne F :=
  (Algebra.GrothendieckAddGroup.lift symClassHom).comp
    (WittGrothendieckRing.equivGrothendieck (K := F)).toAddMonoidHom

/-- `formSymHom` on the class of a form. -/
@[simp]
theorem formSymHom_toWittGrothendieck (x : RegularFormClass F) :
    formSymHom (toWittGrothendieck x) = symClassHom x := by
  change Algebra.GrothendieckAddGroup.lift symClassHom
    (WittGrothendieckRing.equivGrothendieck (toWittGrothendieck x)) = _
  rw [toWittGrothendieck_apply, Algebra.GrothendieckAddGroup.lift_apply_of]

/-- *For `x` of degree one, $`\eta x` is the image of a class of $`GW(F)` which `formSymHom` sends
back to the class of `x`.* -/
theorem exists_gwToMW_eq_eta_mul {x : MilnorWittK F} (hx : x ∈ degree F 1) :
    ∃ z : WittGrothendieckRing F, gwToMW z = eta F * x ∧
      formSymHom z = QuotientAddGroup.mk x := by
  rw [degree_one_eq_closure_sym] at hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    refine ⟨toWittGrothendieck (line a) - toWittGrothendieck (line 1), ?_, ?_⟩
    · rw [map_sub, gwToMW_toWittGrothendieck, gwToMW_toWittGrothendieck, formClassHom_line,
        formClassHom_line, form_one, eta_mul_sym]
    · rw [map_sub, formSymHom_toWittGrothendieck, formSymHom_toWittGrothendieck,
        symClassHom_line, symClassHom_line, symClass, symClass, sym_one,
        QuotientAddGroup.mk_zero, sub_zero]
  | zero => exact ⟨0, by rw [map_zero, mul_zero], by rw [map_zero, QuotientAddGroup.mk_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨z, h₁, h₂⟩ := hx
    obtain ⟨w, h₃, h₄⟩ := hy
    exact ⟨z + w, by rw [map_add, h₁, h₃, mul_add],
      by rw [map_add, h₂, h₄, QuotientAddGroup.mk_add]⟩
  | neg x _ hx =>
    obtain ⟨z, h₁, h₂⟩ := hx
    exact ⟨-z, by rw [map_neg, h₁, mul_neg], by rw [map_neg, h₂, QuotientAddGroup.mk_neg]⟩

/-! ## The kernel -/

/-- *On $`K^{MW}_1(F)` the kernel of $`\eta` is $`h \cdot K^{MW}_1(F)`.* -/
theorem eta_mul_eq_zero_iff {x : MilnorWittK F} (hx : x ∈ degree F 1) :
    eta F * x = 0 ↔ ∃ y ∈ degree F 1, x = hyp F * y := by
  constructor
  · intro h
    obtain ⟨z, h₁, h₂⟩ := exists_gwToMW_eq_eta_mul hx
    obtain rfl : z = 0 := gwToMW_injective (h₁.trans (h.trans (map_zero _).symm))
    rw [map_zero] at h₂
    obtain ⟨y, hy, e⟩ := (QuotientAddGroup.eq_zero_iff _).1 h₂.symm
    exact ⟨y, hy, e.symm⟩
  · rintro ⟨y, -, rfl⟩
    rw [← mul_assoc, eta_mul_hyp, zero_mul]

/-- On $`K^{MW}_1(F)` the class in the Witt ring vanishes exactly when $`\eta x` does. -/
theorem toWitt_eq_zero_iff_eta_mul {x : MilnorWittK F} (hx : x ∈ degree F 1) :
    toWitt x = 0 ↔ eta F * x = 0 := by
  obtain ⟨z, h₁, -⟩ := exists_gwToMW_eq_eta_mul hx
  have hw : toWitt (gwToMW z) = toWitt x := by rw [h₁, map_mul, toWitt_eta, one_mul]
  have hr : WittGrothendieckRing.rank z = 0 := by
    rw [← rank_gwToMW, h₁, map_mul, rank_eta, zero_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← hw, h₁, h, map_zero]⟩
  rw [← hw, toWitt_gwToMW] at h
  obtain ⟨m, rfl⟩ := mem_hyperbolicIdeal_iff.1 (WittRing.mk_eq_zero_iff_mem.1 h)
  rw [map_zsmul, WittGrothendieckRing.rank_toWittGrothendieck, rank_hyperbolicClass,
    smul_eq_mul] at hr
  obtain rfl : m = 0 := by omega
  rw [← h₁, zero_smul, map_zero]

/-- *`I¹ = K₁ᴹᵂ/h` for a field*: a class of $`K^{MW}_1(F)` vanishes in the Witt ring if and only
if it is `h` times a class of degree one. -/
theorem toWitt_eq_zero_iff {x : MilnorWittK F} (hx : x ∈ degree F 1) :
    toWitt x = 0 ↔ ∃ y ∈ degree F 1, x = hyp F * y :=
  (toWitt_eq_zero_iff_eta_mul hx).trans (eta_mul_eq_zero_iff hx)

/-- *The kernel consists of the single symbols $`[b^2]`*: every multiple of `h` in degree one is
one, because $`h[a] = [a^2]` and $`[a^2] + [c^2] = [(ac)^2]`. -/
theorem toWitt_eq_zero_iff_exists_sq {x : MilnorWittK F} (hx : x ∈ degree F 1) :
    toWitt x = 0 ↔ ∃ b : Fˣ, x = sym (b * b) := by
  rw [toWitt_eq_zero_iff hx]
  refine ⟨?_, fun ⟨b, e⟩ ↦ ⟨sym b, sym_mem_degree b, e.trans (sym_mul_self_eq_hyp_mul b)⟩⟩
  rintro ⟨y, hy, rfl⟩
  have add : ∀ b c : Fˣ, sym (b * b) + sym (c * c) = sym (b * c * (b * c)) := fun b c ↦ by
    have h : eta F * sym (b * b) * sym (c * c) = 0 := by
      rw [sym_mul_self_eq_hyp_mul, ← mul_assoc (eta F), eta_mul_hyp, zero_mul, zero_mul]
    rw [mul_mul_mul_comm, sym_mul (b * b), h, add_zero]
  clear hx
  rw [degree_one_eq_closure_sym] at hy
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact ⟨a, (sym_mul_self_eq_hyp_mul a).symm⟩
  | zero => exact ⟨1, by rw [mul_zero, mul_one, sym_one]⟩
  | add y z _ _ hy hz =>
    obtain ⟨b, hb⟩ := hy
    obtain ⟨c, hc⟩ := hz
    exact ⟨b * c, by rw [mul_add, hb, hc, add]⟩
  | neg y _ hy =>
    obtain ⟨b, hb⟩ := hy
    refine ⟨b⁻¹, ?_⟩
    have h := add b b⁻¹
    rw [mul_inv_cancel, one_mul, sym_one] at h
    rw [mul_neg, hb]
    exact neg_eq_of_add_eq_zero_right h

/-! ## The isomorphism -/

variable (F) in
/-- The map $`K^{MW}_1(F) \to I(F)`, $`[a] \mapsto \langle a\rangle - 1`. -/
def degreeOneToIdeal : degree F 1 →+ (fundamentalIdeal F).toAddSubgroup :=
  ((toWitt (F := F)).toAddMonoidHom.comp (degree F 1).subtype).codRestrict _ fun x ↦ by
    have h : toWitt (x : MilnorWittK F) ∈ (degree F (1 : ℕ)).map (toWitt (F := F)).toAddMonoidHom :=
      ⟨x, x.2, rfl⟩
    rw [map_toWitt_degree, pow_one] at h
    exact h

/-- `K^{MW}_1(F) → I(F)` is surjective. -/
theorem degreeOneToIdeal_surjective : Function.Surjective (degreeOneToIdeal F) := by
  rintro ⟨w, hw⟩
  have h : w ∈ (fundamentalIdeal F ^ 1).toAddSubgroup := by rwa [pow_one]
  rw [← map_toWitt_degree] at h
  obtain ⟨x, hx, e⟩ := h
  exact ⟨⟨x, by simpa using hx⟩, Subtype.ext e⟩

variable (F) in
/-- Multiplication by `h` on $`K^{MW}_1(F)`. -/
def hypMul : degree F 1 →+ degree F 1 where
  toFun x := ⟨hyp F * x, hyp_mul_mem_degree x.2⟩
  map_zero' := Subtype.ext (mul_zero _)
  map_add' x y := Subtype.ext (mul_add _ (x : MilnorWittK F) y)

/-- *The sequence $`K^{MW}_1(F) \xrightarrow{h} K^{MW}_1(F) \to I(F) \to 0` is exact.* -/
theorem ker_degreeOneToIdeal : (degreeOneToIdeal F).ker = (hypMul F).range := by
  ext x
  have h : x ∈ (degreeOneToIdeal F).ker ↔ toWitt (x : MilnorWittK F) = 0 := by
    rw [AddMonoidHom.mem_ker, ← Subtype.val_inj]
    rfl
  rw [h, toWitt_eq_zero_iff x.2]
  constructor
  · rintro ⟨y, hy, e⟩
    exact ⟨⟨y, hy⟩, Subtype.ext e.symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, y.2, rfl⟩

variable (F) in
/-- *$`K^{MW}_1(F)/h \cong I(F)`*, $`[a] \mapsto \langle a\rangle - 1`. -/
def degreeOneModHypEquiv :
    degree F 1 ⧸ (hypMul F).range ≃+ (fundamentalIdeal F).toAddSubgroup :=
  (QuotientAddGroup.quotientAddEquivOfEq ker_degreeOneToIdeal.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ degreeOneToIdeal_surjective)

/-- The isomorphism sends the class of `x` to its class in the Witt ring. -/
@[simp]
theorem coe_degreeOneModHypEquiv (x : degree F 1) :
    (degreeOneModHypEquiv F (QuotientAddGroup.mk x) : WittRing F) =
      toWitt (x : MilnorWittK F) := rfl

end Forms

/-- The statements are not about zero groups: over an ordered field, such as $`\mathbb{Q}`, the
image of $`[-1]` in the Witt ring is not zero, as its signature is $`-2`. -/
theorem toWitt_sym_neg_one_ne_zero (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Invertible (2 : K)] : toWitt (sym (-1 : Kˣ)) ≠ 0 := by
  intro h
  have h' := congrArg WittRing.signature h
  have e : toWitt (sym (-1 : Kˣ)) = wittClass (line (-1)) - 1 := by
    rw [← toWitt_form, form, map_add, map_one, map_mul, toWitt_eta, one_mul, add_sub_cancel_left]
  have s : RegularFormClass.signature (line (-1 : Kˣ)) = -1 := by
    rw [line, RegularFormClass.signature_mk_rankOne, ite_eq_right (by simp)]
  rw [e, map_sub, map_one, map_zero, WittRing.signature_wittClass, s] at h'
  omega

end MilnorWittK

end AtlasOfSpheres
