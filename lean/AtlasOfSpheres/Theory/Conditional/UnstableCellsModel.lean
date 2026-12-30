import AtlasOfSpheres.Theory.Conditional.UnstableCertificate
import Mathlib.Algebra.Module.ZMod

/-!
# A model of the hypotheses on many cells

The hypotheses `World.Hypotheses` do not contradict each other if `World.checkModel` answers yes.
The model takes for each cell the group that a basis of its last page by chains gives, without
hidden extensions (`split`): there a class is killed by $`2^k` exactly if $`h_0^k` of it is zero
(`mem_killed_split`). What has to be checked is that the maps exist on these groups: a map is given
by the images of the generators (`MapData`), and they must have the right order and do on the two
layers what the data say.

The model is not the spheres. It shows only that no set of hypotheses is empty.

## Main definitions

* `Split`: the group of a list of chains.
* `split`: its last page is the cell.
* `World.Model`: the chains and the values of the maps.
-/

namespace AtlasOfSpheres.Conditional.Cells

/-- The product of the cyclic groups of the lengths of the chains. -/
abbrev Split (T : List Tower) : Type := ∀ i : Fin T.length, ZMod (2 ^ (T.get i).length)

/-- The binary digit at position `e` of a multiple of $`2^e` in $`\mathbb{Z}/2^k`. -/
def digit {k : ℕ} (e : ℕ) (a : ZMod (2 ^ k)) : ZMod 2 := (a.val / 2 ^ e : ℕ)

lemma digit_nsmul {k e : ℕ} (he : e < k) (u : ZMod (2 ^ k)) :
    digit e (2 ^ e • u) = (u.val : ZMod 2) := by
  have h1 : (2 ^ e • u).val = 2 ^ e * (u.val % 2 ^ (k - e)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val u]
    have hk : 2 ^ k = 2 ^ e * 2 ^ (k - e) := by
      rw [← pow_add]
      congr 1
      lia
    rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.val_natCast]
    exact (congrArg (2 ^ e * u.val % ·) hk).trans (Nat.mul_mod_mul_left _ _ _)
  rw [digit, h1, Nat.mul_div_cancel_left _ (Nat.two_pow_pos e), ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by lia))

lemma cast_val_add {k : ℕ} (hk : 0 < k) (u v : ZMod (2 ^ k)) :
    ((u + v).val : ZMod 2) = u.val + v.val := by
  rw [ZMod.val_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self 2 hk.ne')

lemma digit_add {k e : ℕ} (he : e < k) {a b : ZMod (2 ^ k)}
    (ha : a ∈ (nsmulAddMonoidHom (2 ^ e) : ZMod (2 ^ k) →+ _).range)
    (hb : b ∈ (nsmulAddMonoidHom (2 ^ e) : ZMod (2 ^ k) →+ _).range) :
    digit e (a + b) = digit e a + digit e b := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  simp only [nsmulAddMonoidHom_apply]
  rw [← nsmul_add, digit_nsmul he, digit_nsmul he, digit_nsmul he, cast_val_add (by lia)]

section

variable (C : Cell) (T : List Tower)

/-- The chain number `i` has a class in filtration `f`. -/
def Meets (f : ℕ) (i : Fin T.length) : Prop :=
  (T.get i).filtration ≤ f ∧ f < (T.get i).filtration + (T.get i).length

instance (f : ℕ) : DecidablePred (Meets T f) := fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- The class of the chain number `i` in filtration `f`. -/
def elt (f : ℕ) (i : Fin T.length) : Fin (C.dim f) → ZMod 2 :=
  vec (C.dim f) (C.pow (T.get i).filtration (f - (T.get i).filtration) (T.get i).gen)

/-- The elements of filtration `f`. -/
def splitStage (f : ℕ) : AddSubgroup (Split T) :=
  AddSubgroup.pi Set.univ fun i ↦
    (nsmulAddMonoidHom (2 ^ (f - (T.get i).filtration)) : ZMod (2 ^ (T.get i).length) →+ _).range

lemma mem_splitStage {f : ℕ} {a : Split T} :
    a ∈ splitStage T f ↔ ∀ i, ∃ u, 2 ^ (f - (T.get i).filtration) • u = a i := by
  simp [splitStage, AddSubgroup.mem_pi]

/-- The class of an element of filtration `f`. -/
def splitSymb (f : ℕ) : splitStage T f →+ (Fin (C.dim f) → ZMod 2) :=
  AddMonoidHom.mk'
    (fun a ↦ ∑ i, if Meets T f i then
      digit (f - (T.get i).filtration) (a.1 i) • elt C T f i else 0)
    fun a b ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · have he : f - (T.get i).filtration < (T.get i).length := by
          obtain ⟨h1, h2⟩ := h
          lia
        have ha := a.2 i (Set.mem_univ _)
        have hb := b.2 i (Set.mem_univ _)
        rw [show (a + b).1 i = a.1 i + b.1 i from rfl, digit_add he ha hb, add_smul]
      · rw [add_zero]

lemma splitSymb_apply (f : ℕ) (a : splitStage T f) :
    splitSymb C T f a = ∑ i, if Meets T f i then
      digit (f - (T.get i).filtration) (a.1 i) • elt C T f i else 0 := rfl

variable {C T}

/-- The classes of the chains in one filtration are independent. -/
lemma eq_zero_of_sum_eq_zero (hT : C.Fits T) {f : ℕ} (c : Fin T.length → ZMod 2)
    (hc : ∀ i, ¬Meets T f i → c i = 0) (h : ∑ i, c i • elt C T f i = 0) : c = 0 := by
  by_contra h0
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 h0
  have hm₀ : Meets T f i₀ := by_contra fun h ↦ hi₀ (hc _ h)
  have hf : f < C.layers.length :=
    lt_of_lt_of_le hm₀.2 (hT.lt _ (List.get_mem T i₀))
  have h01 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  let s := (List.finRange T.length).filter fun i ↦ decide (c i ≠ 0)
  have hs : s.Sublist (Cell.meeting T f) := by
    refine List.monotone_filter_right _ fun i hi ↦ ?_
    exact decide_eq_true (by_contra fun h ↦ of_decide_eq_true hi (hc i h))
  have hmem : i₀ ∈ s := by simpa [s] using hi₀
  refine hT.independent f hf s (List.mem_sublists.2 hs) (List.ne_nil_of_mem hmem) ?_
  have hnd : s.Nodup := (List.nodup_finRange _).filter _
  rw [← List.sum_toFinset _ hnd]
  refine Eq.trans ?_ h
  have hsf : s.toFinset = Finset.univ.filter fun i ↦ c i ≠ 0 := by ext; simp [s]
  rw [hsf, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rw [h01 _ hi, one_smul, elt]
  · rw [not_not.1 hi, zero_smul]

/-- There are as many chains in a filtration as its dimension. -/
lemma card_meets (hT : C.Fits T) (f : ℕ) :
    (Finset.univ.filter (Meets T f)).card = C.dim f := by
  classical
  have hle : ∀ g, (Finset.univ.filter (Meets T g)).card ≤ C.dim g := by
    intro g
    let F : (↥(Finset.univ.filter (Meets T g)) → ZMod 2) → (Fin (C.dim g) → ZMod 2) :=
      fun c ↦ ∑ i, c i • elt C T g i.1
    have hF : Function.Injective F := by
      intro a b hab
      let d : Fin T.length → ZMod 2 := fun i ↦
        if h : i ∈ Finset.univ.filter (Meets T g) then a ⟨i, h⟩ - b ⟨i, h⟩ else 0
      have hd : d = 0 := by
        refine eq_zero_of_sum_eq_zero hT d (fun i hi ↦ dite_eq_right (by simpa using hi)) ?_
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (Meets T g)))
          (fun i _ hi ↦ by rw [show d i = 0 from dite_eq_right hi, zero_smul]),
          ← Finset.sum_attach]
        have : ∀ i : ↥(Finset.univ.filter (Meets T g)), d i.1 = a i - b i := fun i ↦
          dite_eq_left i.2
        simp only [this, sub_smul, Finset.sum_sub_distrib]
        exact sub_eq_zero.2 hab
      funext i
      have h1 := congrFun hd i.1
      rw [show d i.1 = a i - b i from dite_eq_left i.2] at h1
      exact sub_eq_zero.1 h1
    have := Fintype.card_le_of_injective F hF
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe, Fintype.card_fin] at this
    exact (Nat.pow_le_pow_iff_right one_lt_two).1 this
  have hsum : ∑ g ∈ Finset.range C.layers.length, (Finset.univ.filter (Meets T g)).card =
      ∑ g ∈ Finset.range C.layers.length, C.dim g := by
    rw [C.sum_dim, ← hT.total, ← Fin.sum_univ_fun_getElem]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := hT.lt _ (List.get_mem T i)
    rw [← Finset.card_filter]
    have : (Finset.range C.layers.length).filter (fun g ↦ Meets T g i) =
        Finset.Ico (T.get i).filtration ((T.get i).filtration + (T.get i).length) := by
      ext g
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      unfold Meets
      generalize T.get i = s at hi ⊢
      lia
    rw [this, Nat.card_Ico, Nat.add_sub_cancel_left]
    rfl
  by_cases hf : f < C.layers.length
  · exact (Finset.sum_eq_sum_iff_of_le fun g _ ↦ hle g).1 hsum f (Finset.mem_range.2 hf)
  · have := hle f
    rw [C.dim_eq_zero (by lia)] at this ⊢
    lia

/-- Every class is a sum of classes of chains. -/
lemma exists_sum_eq (hT : C.Fits T) (f : ℕ) (v : Fin (C.dim f) → ZMod 2) :
    ∃ c : Fin T.length → ZMod 2, (∀ i, ¬Meets T f i → c i = 0) ∧ ∑ i, c i • elt C T f i = v := by
  classical
  let F : (↥(Finset.univ.filter (Meets T f)) → ZMod 2) → (Fin (C.dim f) → ZMod 2) :=
    fun c ↦ ∑ i, c i • elt C T f i.1
  let ext (a : ↥(Finset.univ.filter (Meets T f)) → ZMod 2) : Fin T.length → ZMod 2 := fun i ↦
    if h : i ∈ Finset.univ.filter (Meets T f) then a ⟨i, h⟩ else 0
  have hsum : ∀ a, ∑ i, ext a i • elt C T f i = F a := by
    intro a
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (Meets T f)))
      (fun i _ hi ↦ by rw [show ext a i = 0 from dite_eq_right hi, zero_smul]),
      ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [show ext a i.1 = a i from dite_eq_left i.2]
  have hz : ∀ a, ∀ i, ¬Meets T f i → ext a i = 0 := fun a i hi ↦
    dite_eq_right (by simpa using hi)
  have hF : Function.Injective F := by
    intro a b hab
    have hd : ext a - ext b = 0 := by
      refine eq_zero_of_sum_eq_zero (f := f) hT _ (fun i hi ↦ by simp [hz a i hi, hz b i hi]) ?_
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hsum]
      exact sub_eq_zero.2 hab
    funext i
    have h1 := congrFun (sub_eq_zero.1 hd) i.1
    rwa [show ext a i.1 = a i from dite_eq_left i.2,
      show ext b i.1 = b i from dite_eq_left i.2] at h1
  have hbij : Function.Bijective F := by
    refine (Fintype.bijective_iff_injective_and_card F).2 ⟨hF, ?_⟩
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe, Fintype.card_fin, card_meets hT]
  obtain ⟨a, rfl⟩ := hbij.surjective v
  exact ⟨ext a, hz a, hsum a⟩

variable (C T) in
/-- The element with the digits `c` in filtration `f`. -/
def lift (f : ℕ) (c : Fin T.length → ZMod 2) : Split T := fun i ↦
  2 ^ (f - (T.get i).filtration) • ((c i).val : ZMod (2 ^ (T.get i).length))

lemma lift_mem (f : ℕ) (c : Fin T.length → ZMod 2) : lift T f c ∈ splitStage T f :=
  (mem_splitStage T).2 fun _ ↦ ⟨_, rfl⟩

lemma splitSymb_lift (f : ℕ) (c : Fin T.length → ZMod 2) (hc : ∀ i, ¬Meets T f i → c i = 0) :
    splitSymb C T f ⟨_, lift_mem f c⟩ = ∑ i, c i • elt C T f i := by
  rw [splitSymb_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · have he : f - (T.get i).filtration < (T.get i).length := by
      obtain ⟨h1, h2⟩ := h
      lia
    have h2 : (c i).val < 2 ^ (T.get i).length :=
      lt_of_lt_of_le (ZMod.val_lt (c i)) (by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ _ := Nat.pow_le_pow_right two_pos (by lia))
    rw [show (⟨_, lift_mem f c⟩ : splitStage T f).1 i = lift T f c i from rfl, lift,
      digit_nsmul he, ZMod.val_natCast_of_lt h2, ZMod.natCast_zmod_val]
  · rw [hc i h, zero_smul]

/-- An element of filtration `f` whose digits vanish has filtration `f + 1`. -/
lemma mem_splitStage_succ_of_digits {f : ℕ} {a : Split T} (ha : a ∈ splitStage T f)
    (h : ∀ i, Meets T f i → digit (f - (T.get i).filtration) (a i) = 0) :
    a ∈ splitStage T (f + 1) := by
  refine (mem_splitStage T).2 fun i ↦ ?_
  obtain ⟨u, hu⟩ := (mem_splitStage T).1 ha i
  by_cases h1 : f < (T.get i).filtration
  · rw [show f + 1 - (T.get i).filtration = 0 by lia]
    exact ⟨a i, by rw [pow_zero, one_nsmul]⟩
  by_cases h2 : f < (T.get i).filtration + (T.get i).length
  · have he : f - (T.get i).filtration < (T.get i).length := by lia
    have h3 := h i ⟨by lia, h2⟩
    rw [← hu, digit_nsmul he, ZMod.natCast_eq_zero_iff_even] at h3
    obtain ⟨m, hm⟩ := h3
    refine ⟨(m : ZMod (2 ^ (T.get i).length)), ?_⟩
    rw [show f + 1 - (T.get i).filtration = f - (T.get i).filtration + 1 by lia, ← hu, pow_succ,
      mul_nsmul]
    rw [smul_comm]
    refine congrArg (fun x : ZMod (2 ^ (T.get i).length) ↦ 2 ^ (f - (T.get i).filtration) • x) ?_
    rw [two_nsmul, ← Nat.cast_add, ← hm, ZMod.natCast_zmod_val]
  · have h0 : a i = 0 := by
      rw [← hu, nsmul_eq_mul, show (2 ^ (f - (T.get i).filtration) : ℕ) =
        2 ^ (T.get i).length * 2 ^ (f - (T.get i).filtration - (T.get i).length) by
          rw [← pow_add]; congr 1; lia,
        Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
    exact ⟨0, by rw [nsmul_zero, h0]⟩

/-- *The split group has the last page of the cell*, if the chains form a basis and end where they
say. -/
noncomputable def split (hT : C.Fits T)
    (hz : ∀ t ∈ T, vec (C.dim (t.filtration + t.length)) (C.pow t.filtration t.length t.gen) = 0) :
    Page (Split T) C where
  stage := splitStage T
  anti f g h a ha := (mem_splitStage T).2 fun i ↦ by
    obtain ⟨u, hu⟩ := (mem_splitStage T).1 ha i
    refine ⟨2 ^ (g - (T.get i).filtration - (f - (T.get i).filtration)) • u, ?_⟩
    rw [smul_smul, ← pow_add, ← hu]
    congr 2
    lia
  stage_zero := eq_top_iff.2 fun a _ ↦ (mem_splitStage T).2 fun i ↦
    ⟨a i, by rw [Nat.zero_sub, pow_zero, one_nsmul]⟩
  stage_top := eq_bot_iff.2 fun a ha ↦ by
    rw [AddSubgroup.mem_bot]
    funext i
    obtain ⟨u, hu⟩ := (mem_splitStage T).1 ha i
    have := hT.lt _ (List.get_mem T i)
    rw [Pi.zero_apply, ← hu, nsmul_eq_mul,
      show (2 ^ (C.layers.length - (T.get i).filtration) : ℕ) = 2 ^ (T.get i).length *
        2 ^ (C.layers.length - (T.get i).filtration - (T.get i).length) by
        rw [← pow_add]; congr 1; lia,
      Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
  symb := splitSymb C T
  surj f v := by
    obtain ⟨c, hc, rfl⟩ := exists_sum_eq hT f v
    exact ⟨_, splitSymb_lift f c hc⟩
  symb_eq_zero f a := by
    constructor
    · intro h
      let c : Fin T.length → ZMod 2 := fun i ↦
        if Meets T f i then digit (f - (T.get i).filtration) (a.1 i) else 0
      have hc : c = 0 := by
        refine eq_zero_of_sum_eq_zero hT c (fun i hi ↦ ite_eq_right hi) ?_
        refine Eq.trans ?_ h
        rw [splitSymb_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [c]
        split_ifs
        · rfl
        · rw [zero_smul]
      refine mem_splitStage_succ_of_digits a.2
        fun i hi ↦ ?_
      have := congrFun hc i
      simp only [c] at this
      rwa [ite_eq_left hi] at this
    · intro h
      rw [splitSymb_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hi
      · obtain ⟨u, hu⟩ := (mem_splitStage T).1 h i
        have he : f - (T.get i).filtration < (T.get i).length := by
          obtain ⟨h1, h2⟩ := hi
          lia
        have h2 : a.1 i = 2 ^ (f - (T.get i).filtration) • (2 • u) := by
          rw [← hu, smul_smul, ← pow_succ]
          congr 2
          have := hi.1
          lia
        have h3 : ((2 • u).val : ZMod 2) = 0 := by
          rw [two_nsmul, cast_val_add (by lia), ← two_mul,
            show (2 : ZMod 2) = 0 from rfl, zero_mul]
        rw [h2, digit_nsmul he, h3, zero_smul]
      · rfl
  two_mem f a ha := (mem_splitStage T).2 fun i ↦ by
    obtain ⟨u, hu⟩ := (mem_splitStage T).1 ha i
    by_cases h : (T.get i).filtration ≤ f
    · refine ⟨u, ?_⟩
      rw [show (2 • a) i = 2 • a i from rfl, ← hu, smul_smul, ← pow_succ']
      congr 2
      lia
    · rw [show f + 1 - (T.get i).filtration = 0 by lia]
      exact ⟨(2 • a) i, by rw [pow_zero, one_nsmul]⟩
  symb_two f a := by
    rw [splitSymb_apply, splitSymb_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨u, hu⟩ := (mem_splitStage T).1 a.2 i
    have h2a : (2 • (a : Split T)) i = 2 • a.1 i := rfl
    have hnext : (T.get i).filtration ≤ f →
        C.h0 f (elt C T f i) = vec (C.dim (f + 1))
          (C.pow (T.get i).filtration (f + 1 - (T.get i).filtration) (T.get i).gen) := by
      intro h
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [elt, Nat.add_sub_cancel_left,
        show (T.get i).filtration + e + 1 - (T.get i).filtration = e + 1 by lia, C.h0_vec]
      rfl
    have h2 : (T.get i).filtration ≤ f → 2 • a.1 i =
        2 ^ (f + 1 - (T.get i).filtration) • u := by
      intro h
      rw [← hu, smul_smul, ← pow_succ']
      congr 2
      lia
    by_cases hm : Meets T f i
    · have he : f - (T.get i).filtration < (T.get i).length := by
        obtain ⟨h1, h2⟩ := hm
        lia
      rw [ite_eq_left hm, ZMod.map_smul, hnext hm.1]
      split_ifs with h
      · have he' : f + 1 - (T.get i).filtration < (T.get i).length := by
          obtain ⟨h1, h2⟩ := h
          lia
        rw [show (⟨2 • (a : Split T), _⟩ : splitStage T (f + 1)).1 i = 2 • a.1 i from h2a,
          h2 hm.1, digit_nsmul he', ← hu, digit_nsmul he, elt]
      · have h1 : f + 1 = (T.get i).filtration + (T.get i).length := by
          obtain ⟨h1, h2⟩ := hm
          unfold Meets at h
          lia
        have h3 : ∀ g, g = (T.get i).filtration + (T.get i).length →
            vec (C.dim g) (C.pow (T.get i).filtration (g - (T.get i).filtration) (T.get i).gen) =
              0 := by
          rintro g rfl
          rw [Nat.add_sub_cancel_left]
          exact hz _ (List.get_mem T i)
        rw [h3 _ h1, smul_zero]
    · rw [ite_eq_right hm, map_zero]
      split_ifs with h
      · have h1 : (T.get i).filtration = f + 1 := by
          obtain ⟨h1, h2⟩ := h
          by_contra hne
          exact hm ⟨by lia, by lia⟩
        have h3 : ((2 • a.1 i).val : ZMod 2) = 0 := by
          rw [two_nsmul, cast_val_add (by have := h.2; lia), ← two_mul,
            show (2 : ZMod 2) = 0 from rfl, zero_mul]
        rw [show (⟨2 • (a : Split T), _⟩ : splitStage T (f + 1)).1 i = 2 • a.1 i from h2a,
          show f + 1 - (T.get i).filtration = 0 by lia, digit, pow_zero, Nat.div_one, h3,
          zero_smul]
      · rfl

/-- *In the split group a class is killed by* $`2^k` *as soon as* $`h_0^k` *of it is zero.* -/
theorem mem_killed_split (hT : C.Fits T)
    (hz : ∀ t ∈ T, vec (C.dim (t.filtration + t.length)) (C.pow t.filtration t.length t.gen) = 0)
    {k f : ℕ} {c : Fin (C.dim f) → ZMod 2} (hc : C.iter f k c = 0) :
    c ∈ (split hT hz).killed k f := by
  obtain ⟨b, hb, rfl⟩ := exists_sum_eq hT f c
  refine ⟨⟨_, lift_mem f b⟩, ?_, splitSymb_lift f b hb⟩
  have h2 : 2 ^ k • lift T f b = lift T (f + k) b := by
    funext i
    rw [Pi.smul_apply]
    by_cases hm : Meets T f i
    · rw [lift, lift, smul_smul, ← pow_add]
      congr 2
      have := hm.1
      lia
    · rw [lift, lift, hb i hm, ZMod.val_zero, Nat.cast_zero, smul_zero, smul_zero, smul_zero]
  let b' : Fin T.length → ZMod 2 := fun i ↦ if Meets T (f + k) i then b i else 0
  have h3 : lift T (f + k) b = lift T (f + k) b' := by
    funext i
    by_cases hm : Meets T (f + k) i
    · simp only [lift, b', ite_eq_left hm]
    by_cases hm' : Meets T f i
    · have hge : (T.get i).length ≤ f + k - (T.get i).filtration := by
        obtain ⟨h1, h4⟩ := hm'
        unfold Meets at hm
        lia
      have h5 : ((2 ^ (f + k - (T.get i).filtration) : ℕ) : ZMod (2 ^ (T.get i).length)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow 2 hge)
      rw [Nat.cast_pow, Nat.cast_ofNat] at h5
      simp only [lift, b', ite_eq_right hm, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, h5,
        zero_mul]
    · simp only [lift, b', ite_eq_right hm, hb i hm']
  have h4 : b' = 0 := by
    refine eq_zero_of_sum_eq_zero (f := f + k) hT b' (fun i hi ↦ ite_eq_right hi) ?_
    have hP := (split hT hz).pow_nsmul f ⟨_, lift_mem f b⟩ k
    obtain ⟨hm, e⟩ := hP
    have e1 : (split hT hz).symb (f + k) ⟨_, hm⟩ =
        splitSymb C T (f + k) ⟨_, lift_mem (f + k) b'⟩ :=
      congrArg (splitSymb C T (f + k)) (Subtype.ext (h2.trans h3))
    rw [← splitSymb_lift (C := C) (f + k) b' fun i hi ↦ ite_eq_right hi, ← e1, e]
    exact (congrArg (C.iter f k) (splitSymb_lift f b hb)).trans hc
  change 2 ^ k • lift T f b = 0
  rw [h2, h3, h4]
  funext i
  simp [lift]

end

/-! ## The check for a world -/

/-- The chains of each cell and the images of the generators under each map. -/
structure Model where
  /-- The chains, one list for each cell. -/
  chains : Tree (List Tower)
  /-- For each map and each chain of its source, the coefficients of the image of its generator. -/
  values : Tree (List (List ℕ))

/-- The element of the split group with these coefficients. -/
def ofCoefficients (T : List Tower) (l : List ℕ) : Split T := fun i ↦ (l.getD i 0 : ℕ)

/-- The class of $`2^e` times that element in filtration `g`, as a number. -/
def symbMask (C : Cell) (T : List Tower) (g e : ℕ) (l : List ℕ) : ℕ :=
  (List.finRange T.length).foldr
    (fun t a ↦ (bif decide (Meets T g t) &&
        Nat.testBit (2 ^ e * l.getD t 0 % 2 ^ (T.get t).length / 2 ^ (g - (T.get t).filtration)) 0
      then C.pow (T.get t).filtration (g - (T.get t).filtration) (T.get t).gen else 0) ^^^ a) 0

/-- The conditions on one map: `v` are the coefficients of the images of the generators. -/
def mapOk (C D : Cell) (S T : List Tower) (M : MapData) (v : List (List ℕ)) : Bool :=
  decide (M.columns.length = C.dim M.sourceFiltration) &&
  (List.finRange S.length).all fun i ↦
    let s := S.get i
    let l := v.getD i []
    let e := M.sourceFiltration - s.filtration
    ((List.finRange T.length).all fun t ↦
      decide (2 ^ s.length * l.getD t 0 % 2 ^ (T.get t).length = 0 ∧
        2 ^ e * l.getD t 0 % 2 ^ (T.get t).length %
          2 ^ (M.targetFiltration - (T.get t).filtration) = 0)) &&
    agree (D.dim M.targetFiltration) (symbMask D T M.targetFiltration e l)
      (bif decide (Meets S M.sourceFiltration i)
        then apply M.columns (C.pow s.filtration e s.gen) else 0)

section Maps

variable {C D : Cell} {S T : List Tower} {M : MapData} {v : List (List ℕ)}

lemma vec_symbMask (g e : ℕ) (l : List ℕ)
    (h : ∀ t : Fin T.length, 2 ^ (g - (T.get t).filtration) ∣
      2 ^ e * l.getD t 0 % 2 ^ (T.get t).length) :
    vec (D.dim g) (symbMask D T g e l) = ∑ t, if Meets T g t then
      digit (g - (T.get t).filtration) (2 ^ e • ofCoefficients T l t) • elt D T g t else 0 := by
  have hfold : ∀ (L : List (Fin T.length)) (F : Fin T.length → ℕ),
      vec (D.dim g) (L.foldr (fun t a ↦ F t ^^^ a) 0) = (L.map fun t ↦ vec (D.dim g) (F t)).sum := by
    intro L F
    induction L with
    | nil => simp
    | cons a L ih => rw [List.foldr_cons, vec_xor, ih, List.map_cons, List.sum_cons]
  rw [symbMask, hfold, Fin.sum_univ_def]
  refine congrArg List.sum (List.map_congr_left fun t _ ↦ ?_)
  have hval : (2 ^ e • ofCoefficients T l t).val = 2 ^ e * l.getD t 0 % 2 ^ (T.get t).length := by
    rw [ofCoefficients, nsmul_eq_mul, ← Nat.cast_mul, ZMod.val_natCast]
  by_cases hm : Meets T g t
  · rw [ite_eq_left hm, decide_eq_true hm, Bool.true_and, digit, hval, elt]
    generalize 2 ^ e * l.getD t 0 % 2 ^ (T.get t).length / 2 ^ (g - (T.get t).filtration) = q
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one q with hq | hq
    · have : (q : ZMod 2) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact Nat.dvd_of_mod_eq_zero hq
      rw [hq, this, zero_smul]
      simp
    · have : (q : ZMod 2) = 1 := by
        rw [← ZMod.natCast_mod, hq, Nat.cast_one]
      rw [hq, this, one_smul]
      simp
  · rw [ite_eq_right hm, decide_eq_false hm, Bool.false_and, cond_false, vec_zero]

/-- A map that passes the check exists on the split groups and does what it should. -/
theorem exists_map (hS : C.Fits S) (hT : D.Fits T)
    (hzS : ∀ t ∈ S, vec (C.dim (t.filtration + t.length)) (C.pow t.filtration t.length t.gen) = 0)
    (hzT : ∀ t ∈ T, vec (D.dim (t.filtration + t.length)) (D.pow t.filtration t.length t.gen) = 0)
    (h : mapOk C D S T M v = true) :
    ∃ φ : Split S →+ Split T,
      ∃ hφ : ∀ x ∈ (split hS hzS).stage M.sourceFiltration,
          φ x ∈ (split hT hzT).stage M.targetFiltration,
        ∀ x : (split hS hzS).stage M.sourceFiltration,
          (split hT hzT).symb M.targetFiltration ⟨φ x, hφ x x.2⟩ =
            linear _ _ M.columns ((split hS hzS).symb M.sourceFiltration x) := by
  set f := M.sourceFiltration with hf
  set g := M.targetFiltration with hg
  simp only [mapOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies, ← hf, ← hg] at h
  obtain ⟨hcol, h⟩ := h
  let y : Fin S.length → Split T := fun i ↦ ofCoefficients T (v.getD i [])
  have hcoe : ∀ (a n : ℕ) [NeZero n], a % n = 0 → (a : ZMod n) = 0 := fun a n _ ha ↦
    (ZMod.natCast_eq_zero_iff a n).2 (Nat.dvd_of_mod_eq_zero ha)
  have hord : ∀ i, 2 ^ (S.get i).length • y i = 0 := fun i ↦ by
    funext t
    have := ((h i).1 t).1
    rw [Pi.smul_apply, Pi.zero_apply]
    change 2 ^ (S.get i).length • ((_ : ℕ) : ZMod (2 ^ (T.get t).length)) = 0
    rw [nsmul_eq_mul, ← Nat.cast_mul]
    exact hcoe _ _ this
  let φ₀ : ∀ i, ZMod (2 ^ (S.get i).length) →+ Split T := fun i ↦
    ZMod.lift _ ⟨zmultiplesHom (Split T) (y i), by
      rw [zmultiplesHom_apply, natCast_zsmul, hord]⟩
  have hφ₀ : ∀ i a, φ₀ i a = a.val • y i := fun i a ↦ by
    conv_lhs => rw [← ZMod.natCast_zmod_val a, ← Int.cast_natCast]
    rw [ZMod.lift_coe, zmultiplesHom_apply, natCast_zsmul]
  let φ : Split S →+ Split T := AddMonoidHom.mk' (fun a ↦ ∑ i, φ₀ i (a i)) fun a b ↦ by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  let e : Fin S.length → ℕ := fun i ↦ f - (S.get i).filtration
  -- the generators of filtration `f`
  let w : Fin S.length → Split S := fun i ↦ Pi.single i (2 ^ e i)
  have hw : ∀ i, w i ∈ splitStage S f := fun i ↦ (mem_splitStage S).2 fun j ↦ by
    by_cases hj : j = i
    · subst hj
      exact ⟨1, by rw [nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]; simp [w, e]⟩
    · exact ⟨0, by rw [nsmul_zero]; simp [w, Pi.single_eq_of_ne hj]⟩
  have hφw : ∀ i, φ (w i) = 2 ^ e i • y i := by
    intro i
    change ∑ j, φ₀ j (w i j) = _
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [w, Pi.single_eq_of_ne hj])
      (by simp), show w i i = ((2 ^ e i : ℕ) : ZMod (2 ^ (S.get i).length)) by
        simp [w], hφ₀, ZMod.val_natCast]
    conv_rhs => rw [← Nat.mod_add_div (2 ^ e i) (2 ^ (S.get i).length)]
    rw [add_nsmul, mul_comm, mul_nsmul', hord, nsmul_zero, add_zero]
  -- every element of filtration `f` is a sum of them
  have hsum : ∀ x ∈ splitStage S f, ∃ u : Fin S.length → ℕ, x = ∑ i, u i • w i := by
    intro x hx
    choose u hu using (mem_splitStage S).1 hx
    refine ⟨fun i ↦ (u i).val, funext fun j ↦ ?_⟩
    rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hi ↦ by
      simp [w, Pi.single_eq_of_ne hi.symm]) (by simp), Pi.smul_apply, ← hu j]
    simp only [w, Pi.single_eq_same, nsmul_eq_mul, ZMod.natCast_zmod_val, Nat.cast_pow,
      Nat.cast_ofNat, e]
    rw [mul_comm]
  have hstage : ∀ i, φ (w i) ∈ splitStage T g := fun i ↦ by
    rw [hφw, mem_splitStage]
    intro t
    have h2 := ((h i).1 t).2
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h2
    refine ⟨(q : ZMod (2 ^ (T.get t).length)), ?_⟩
    rw [Pi.smul_apply]
    change _ = 2 ^ e i • ((_ : ℕ) : ZMod (2 ^ (T.get t).length))
    rw [nsmul_eq_mul, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← hq, ZMod.natCast_mod]
  have hmem : ∀ x ∈ splitStage S f, φ x ∈ splitStage T g := fun x hx ↦ by
    obtain ⟨u, rfl⟩ := hsum x hx
    rw [map_sum]
    exact sum_mem fun i _ ↦ by rw [map_nsmul]; exact nsmul_mem (hstage i) _
  refine ⟨φ, hmem, fun x ↦ ?_⟩
  -- the two sides agree on the generators
  have hgen : ∀ i, splitSymb D T g ⟨φ (w i), hstage i⟩ =
      linear _ _ M.columns (splitSymb C S f ⟨w i, hw i⟩) := by
    intro i
    have hdvd : ∀ t : Fin T.length, 2 ^ (g - (T.get t).filtration) ∣
        2 ^ e i * (v.getD i []).getD t 0 % 2 ^ (T.get t).length := fun t ↦
      Nat.dvd_of_mod_eq_zero ((h i).1 t).2
    have hl : splitSymb D T g ⟨φ (w i), hstage i⟩ =
        vec (D.dim g) (symbMask D T g (e i) (v.getD i [])) := by
      rw [vec_symbMask g (e i) _ hdvd, splitSymb_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [show (⟨φ (w i), hstage i⟩ : splitStage T g).1 t = 2 ^ e i • y i t from
        congrFun (hφw i) t]
    have hr : splitSymb C S f ⟨w i, hw i⟩ =
        if Meets S f i then elt C S f i else 0 := by
      rw [splitSymb_apply, Finset.sum_eq_single i]
      · split_ifs with hm
        · have he : f - (S.get i).filtration < (S.get i).length := by
            obtain ⟨h1, h2⟩ := hm
            lia
          have h1 : digit (e i) (w i i) = 1 := by
            have : Fact (1 < 2 ^ (S.get i).length) := ⟨Nat.one_lt_two_pow (by lia)⟩
            rw [show w i i = 2 ^ e i • (1 : ZMod (2 ^ (S.get i).length)) by
              rw [nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]; simp [w],
              digit_nsmul he, ZMod.val_one, Nat.cast_one]
          rw [show digit (f - (S.get i).filtration) (w i i) = 1 from h1, one_smul]
        · rfl
      · intro j _ hj
        rw [show (⟨w i, hw i⟩ : splitStage S f).1 j = 0 from Pi.single_eq_of_ne hj _]
        split_ifs
        · rw [digit, ZMod.val_zero, Nat.zero_div, Nat.cast_zero, zero_smul]
        · rfl
      · simp
    rw [hl, vec_eq_of_agree (h i).2, hr]
    split_ifs with hm
    · rw [decide_eq_true hm, Bool.cond_true, elt]
      refine (Eq.trans ?_ (congrArg (linear _ _ M.columns) rfl))
      rw [← hcol, linear_vec]
    · rw [decide_eq_false hm, Bool.cond_false, vec_zero, map_zero]
  obtain ⟨u, hu⟩ := hsum x.1 x.2
  have hx : x = ∑ i, u i • (⟨w i, hw i⟩ : splitStage S f) :=
    Subtype.ext (by rw [AddSubgroup.val_finsetSum]; exact hu)
  have hy : (⟨φ x, hmem x x.2⟩ : splitStage T g) = ∑ i, u i • ⟨φ (w i), hstage i⟩ :=
    Subtype.ext (by
      rw [AddSubgroup.val_finsetSum]
      change φ x.1 = ∑ i, u i • φ (w i)
      rw [hu, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_nsmul _ _ _)
  change splitSymb D T g ⟨φ x, hmem x x.2⟩ = linear _ _ M.columns (splitSymb C S f x)
  rw [hy]
  conv_rhs => rw [hx]
  simp only [map_sum, map_nsmul, hgen]

end Maps

namespace World

variable (W : World) (N : Model)

/-- The chains of the cell number `i` in the model. -/
def modelTowers (i : ℕ) : List Tower :=
  bif Nat.blt i W.cellCount then (N.chains.get? i).getD [] else []

/-- *The conditions on a model.* -/
def checkModel : Bool :=
  ((List.range W.cellCount).all fun i ↦
    (W.cell i).fitsB (W.modelTowers N i) && (W.modelTowers N i).all fun t ↦
      agree ((W.cell i).dim (t.filtration + t.length))
        ((W.cell i).pow t.filtration t.length t.gen) 0) &&
  decide (W.maps.toList.length = N.values.toList.length) &&
  ((W.maps.toList.zip N.values.toList).all fun p ↦
    mapOk (W.cell p.1.source) (W.cell p.1.target) (W.modelTowers N p.1.source)
      (W.modelTowers N p.1.target) p.1 p.2) &&
  (W.groups.toList.all fun g ↦ decide ((W.modelTowers N g.1).map Tower.length = g.2)) &&
  W.steps.toList.all fun s ↦
    match s.why with
    | .assumed => agree ((W.cell s.cell).dim (s.tower.filtration + s.tower.length))
        ((W.cell s.cell).pow s.tower.filtration s.tower.length s.tower.gen) 0
    | _ => true

/-- *The hypotheses do not contradict each other.* -/
theorem exists_model (h : W.checkModel N = true) :
    ∃ (G : ℕ → Type) (_ : ∀ i, AddCommGroup (G i)), Nonempty (W.Hypotheses G) := by
  simp only [checkModel, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hcells, hlen⟩, hmaps⟩, hgroups⟩, hsteps⟩ := h
  have hall : ∀ i, (W.cell i).Fits (W.modelTowers N i) ∧ ∀ t ∈ W.modelTowers N i,
      vec ((W.cell i).dim (t.filtration + t.length))
        ((W.cell i).pow t.filtration t.length t.gen) = 0 := by
    intro i
    by_cases hi : i < W.cellCount
    · have := hcells i (List.mem_range.2 hi)
      exact ⟨(W.cell i).fits_of_fitsB this.1, fun t ht ↦
        (vec_eq_of_agree (this.2 t ht)).trans (vec_zero _)⟩
    · have hb : Nat.blt i W.cellCount = false := by
        rw [← Bool.not_eq_true, Nat.blt_eq]
        exact hi
      have h1 : W.cell i = ⟨[]⟩ := by rw [cell, hb, Bool.cond_false]
      have h2 : W.modelTowers N i = [] := by rw [modelTowers, hb, Bool.cond_false]
      rw [h1, h2]
      exact ⟨⟨rfl, fun _ hg ↦ absurd hg (by simp), by simp⟩, by simp⟩
  refine ⟨fun i ↦ Split (W.modelTowers N i), fun _ ↦ inferInstance,
    ⟨⟨fun i ↦ split (hall i).1 (hall i).2, fun m hm ↦ ?_, fun g hg ↦ ?_, fun s hs hw ↦ ?_⟩⟩⟩
  · obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hm
    have hn' : n < N.values.toList.length := hlen ▸ hn
    have hz : (W.maps.toList[n], N.values.toList[n]) ∈ W.maps.toList.zip N.values.toList :=
      List.mem_iff_getElem.2 ⟨n, by rw [List.length_zip]; lia, List.getElem_zip⟩
    exact exists_map (hall _).1 (hall _).1 (hall _).2 (hall _).2 (hmaps _ hz)
  · have h1 := hgroups g hg
    have congr : ∀ (n m : ℕ) (a : Fin n → ℕ) (b : Fin m → ℕ) (e : n = m),
        (∀ i, a i = b (i.cast e)) →
          Nonempty ((∀ i, ZMod (2 ^ a i)) ≃+ ∀ j, ZMod (2 ^ b j)) := by
      rintro n _ a b rfl hab
      obtain rfl : a = b := funext hab
      exact ⟨AddEquiv.refl _⟩
    have key : ∀ (T : List Tower) (l : List ℕ), T.map Tower.length = l →
        Nonempty (Split T ≃+ ∀ j : Fin l.length, ZMod (2 ^ l.get j)) := by
      rintro T _ rfl
      exact congr _ _ (fun i ↦ (T.get i).length) _ (List.length_map _).symm fun i ↦ by simp
    exact key _ _ h1
  · have h1 := hsteps s hs
    rw [hw] at h1
    exact mem_killed_split (hall s.cell).1 (hall s.cell).2
      (((W.cell s.cell).iter_vec _ _ _).trans ((vec_eq_of_agree h1).trans (vec_zero _)))

end World

end AtlasOfSpheres.Conditional.Cells
