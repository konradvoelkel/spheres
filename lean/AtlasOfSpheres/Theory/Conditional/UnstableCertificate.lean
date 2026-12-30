import AtlasOfSpheres.Theory.Conditional.UnstableCells

/-!
# Conditional: many cells that depend on each other

*Conditional.* The groups of many cells at once, with maps between them. A *world* (`World`) is
data: cells, maps between their layers, groups that are known from elsewhere, a list of steps and
the chains of each cell. A step says that one class is killed by $`2^k`, and why:

* `degree`: there is no room for a hidden extension (`Page.mem_killed_of_absorbed`);
* `map`: it is the image of the class of an earlier step (`Page.map_mem_killed`);
* `add`: it is the sum of two earlier ones;
* `group`: its cell has a known group, which is as large in $`2^k`-torsion as the page allows;
* `assumed`: this is assumed. These steps are the *extensions that are not derived*.

`World.check` is a program that looks at the data only, and `World.nonempty_addEquiv` says: if it
answers yes and the hypotheses `World.Hypotheses` hold for a family of groups, then each cell with
chains is the group that the chains give. No step can rest on itself, since it uses earlier ones.

## Main definitions

* `World`, `MapData`, `Step`, `Why`: the data.
* `World.Hypotheses`: what is assumed of the groups.
* `World.check`: the conditions on the data.

## Generality

The whole world is checked at once, with `decide +kernel`; the cells do not know what they are.
-/

namespace AtlasOfSpheres.Conditional.Cells

/-- Why a class is killed by $`2^k`. -/
inductive Why
  /-- There is no room for a hidden extension. -/
  | degree
  /-- It is the image under the map number `map` of the class of step number `source`. -/
  | map (map source : ℕ)
  /-- It is the sum of the classes of two steps. -/
  | add (first second : ℕ)
  /-- The known group number `group`. -/
  | group (group : ℕ)
  /-- It is assumed. -/
  | assumed

/-- A map from a layer of one cell to a layer of another. -/
structure MapData where
  /-- The number of the source cell. -/
  source : ℕ
  /-- The number of the target cell. -/
  target : ℕ
  /-- The filtration in the source. -/
  sourceFiltration : ℕ
  /-- The filtration in the target. -/
  targetFiltration : ℕ
  /-- The images of the basis classes. -/
  columns : List ℕ

/-- One step: the class `gen` of filtration `filtration` of the cell `cell` is killed by
$`2^k` for $`k` = `length`. -/
structure Step where
  /-- The number of the cell. -/
  cell : ℕ
  /-- The chain that begins with the class. -/
  tower : Tower
  /-- The reason. -/
  why : Why

/-- A list as a search tree by position, so that the kernel finds an entry in few steps. -/
inductive Tree (α : Type*) where
  /-- The empty tree. -/
  | leaf
  /-- The entries of `left`, their number `size`, then `entry`, then those of `right`. -/
  | node (left : Tree α) (size : ℕ) (entry : α) (right : Tree α)

namespace Tree

variable {α : Type*}

/-- The entries in order. -/
def toList : Tree α → List α
  | leaf => []
  | node l _ x r => toList l ++ x :: toList r

/-- The entry at position `i`. -/
def get? : Tree α → ℕ → Option α
  | leaf, _ => none
  | node l n x r, i =>
    bif Nat.blt i n then get? l i else bif Nat.beq i n then some x else get? r (i - n - 1)

lemma mem_of_get? {x : α} : ∀ {t : Tree α} {i : ℕ}, t.get? i = some x → x ∈ t.toList
  | node l n y r, i, h => by
    rw [get?, cond_eq_ite, cond_eq_ite] at h
    rw [toList, List.mem_append, List.mem_cons]
    split_ifs at h
    · exact .inl (mem_of_get? h)
    · exact .inr (.inl (Option.some.inj h).symm)
    · exact .inr (.inr (mem_of_get? h))

end Tree

/-- The data of many cells. -/
structure World where
  /-- The last pages. -/
  cells : Tree Cell
  /-- The number of cells. -/
  cellCount : ℕ
  /-- The maps between them. -/
  maps : Tree MapData
  /-- Cells with a known group: the number of the cell, and the exponents of the group. -/
  groups : Tree (ℕ × List ℕ)
  /-- The steps, each using only earlier ones. -/
  steps : Tree Step
  /-- The number of steps. -/
  stepCount : ℕ
  /-- The cells whose group is read off: the number of the cell, and the numbers of the steps that
  give the first classes of its chains. -/
  chains : List (ℕ × List ℕ)

namespace World

variable (W : World)

/-- The cell number `i`. -/
def cell (i : ℕ) : Cell := bif Nat.blt i W.cellCount then (W.cells.get? i).getD ⟨[]⟩ else ⟨[]⟩

/-- The step number `i`. -/
def step (i : ℕ) : Step := (W.steps.get? i).getD ⟨0, ⟨0, 0, 0⟩, .degree⟩

/-- The map number `i`. -/
def map (i : ℕ) : MapData := (W.maps.get? i).getD ⟨0, 0, 0, 0, []⟩

/-- The known group number `i`. -/
def known (i : ℕ) : ℕ × List ℕ := (W.groups.get? i).getD (0, [])

/-- The chains given by the steps `l`. -/
def towers (l : List ℕ) : List Tower := l.map fun i ↦ (W.step i).tower

/-- What is assumed of a family of groups, one for each cell. -/
structure Hypotheses (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] where
  /-- *The last pages*: convergence, and multiplication by $`2`. -/
  page : ∀ i, Page (G i) (W.cell i)
  /-- *The maps*: there is a homomorphism that does on these layers what the data say. -/
  maps : ∀ m ∈ W.maps.toList, ∃ φ : G m.source →+ G m.target,
    ∃ h : ∀ x ∈ (page m.source).stage m.sourceFiltration, φ x ∈ (page m.target).stage m.targetFiltration,
      ∀ x : (page m.source).stage m.sourceFiltration, (page m.target).symb m.targetFiltration ⟨φ x, h x x.2⟩ =
        linear _ _ m.columns ((page m.source).symb m.sourceFiltration x)
  /-- *The known groups.* -/
  groups : ∀ g ∈ W.groups.toList,
    Nonempty (G g.1 ≃+ ∀ j : Fin g.2.length, ZMod (2 ^ g.2.get j))
  /-- *The extensions that are not derived.* -/
  assumed : ∀ s ∈ W.steps.toList, s.why = .assumed →
    vec ((W.cell s.cell).dim s.tower.filtration) s.tower.gen ∈
      (page s.cell).killed s.tower.length s.tower.filtration

end World

/-! ## The conditions on the data -/

/-- The first `d` binary digits of `a` and `b` agree. -/
def agree (d a b : ℕ) : Bool := (List.range d).all fun i ↦ a.testBit i == b.testBit i

lemma vec_eq_of_agree {d a b : ℕ} (h : agree d a b = true) : vec d a = vec d b := by
  funext i
  have := List.all_eq_true.1 h i.1 (List.mem_range.2 i.2)
  simp only [beq_iff_eq] at this
  simp [vec, this]

lemma vec_bijOn (d : ℕ) : Set.BijOn (vec d) (Finset.range (2 ^ d)) Set.univ := by
  have hinj : Set.InjOn (vec d) (Finset.range (2 ^ d)) := by
    intro a ha b hb h
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    by_cases hi : i < d
    · have := congrFun h ⟨i, hi⟩
      simp only [vec] at this
      cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all
    · have hle : 2 ^ d ≤ 2 ^ i := Nat.pow_le_pow_right two_pos (by lia)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hle),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hle)]
  refine ⟨fun _ _ ↦ Set.mem_univ _, hinj, ?_⟩
  have hcard : (Finset.univ : Finset (Fin d → ZMod 2)).card ≤
      ((Finset.range (2 ^ d)).image (vec d)).card := by
    rw [Finset.card_image_of_injOn hinj]
    simp
  have himg := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard
  intro v _
  have : v ∈ (Finset.range (2 ^ d)).image (vec d) := himg ▸ Finset.mem_univ v
  simpa using this

lemma exists_vec (d : ℕ) (v : Fin d → ZMod 2) : ∃ m < 2 ^ d, vec d m = v := by
  obtain ⟨m, hm, h⟩ := (vec_bijOn d).surjOn (Set.mem_univ v)
  exact ⟨m, by simpa using hm, h⟩

namespace Cell

variable (C : Cell)

/-- The number of classes of filtration `f` with $`h_0^k = 0`. -/
def kernelCard (f k : ℕ) : ℕ :=
  (List.range (2 ^ C.dim f)).countP fun m ↦ agree (C.dim (f + k)) (C.pow f k m) 0

lemma card_ker (f k : ℕ) : Nat.card (C.iter f k).ker = C.kernelCard f k := by
  have key : ∀ m, C.iter f k (vec (C.dim f) m) = 0 ↔
      agree (C.dim (f + k)) (C.pow f k m) 0 = true := by
    intro m
    rw [C.iter_vec]
    refine ⟨fun h ↦ List.all_eq_true.2 fun i hi ↦ ?_,
      fun h ↦ (vec_eq_of_agree h).trans (vec_zero _)⟩
    have := congrFun h ⟨i, List.mem_range.1 hi⟩
    cases hb : (C.pow f k m).testBit i <;> simp_all [vec]
  set S := (Finset.range (2 ^ C.dim f)).filter
    fun m ↦ agree (C.dim (f + k)) (C.pow f k m) 0 = true
  have hb : Set.BijOn (vec (C.dim f)) S {v | v ∈ (C.iter f k).ker} := by
    refine ⟨fun m hm ↦ ?_, (vec_bijOn _).injOn.mono
      (Finset.coe_subset.2 (Finset.filter_subset _ _)), fun v hv ↦ ?_⟩
    · rw [Finset.coe_filter] at hm
      exact (key m).2 hm.2
    · obtain ⟨m, hm, rfl⟩ := exists_vec _ v
      exact ⟨m, by rw [Finset.coe_filter]; exact ⟨Finset.mem_range.2 hm, (key m).1 hv⟩, rfl⟩
  have h1 : Nat.card (C.iter f k).ker = S.card := by
    rw [← Nat.card_eq_finsetCard]
    exact (Nat.card_congr (hb.equiv _)).symm
  rw [h1, kernelCard, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    (List.nodup_range.filter _)]
  exact congrArg Finset.card (by ext; simp [S])

/-- Every class of filtration `e + k` with one binary digit is $`h_0^k` of one of filtration
`e`. -/
def onto (e k : ℕ) : Bool :=
  (List.range (C.dim (e + k))).all fun j ↦
    (List.range (2 ^ C.dim e)).any fun b ↦ agree (C.dim (e + k)) (C.pow e k b) (2 ^ j)

lemma surjective_of_onto {e k : ℕ} (h : C.onto e k = true) :
    Function.Surjective (C.iter e k) := by
  intro v
  have hunit : ∀ j : Fin (C.dim (e + k)), (Pi.single j 1 : Fin (C.dim (e + k)) → ZMod 2) ∈
      (C.iter e k).range := by
    intro j
    obtain ⟨b, _, hb⟩ := List.any_eq_true.1 (List.all_eq_true.1 h j.1 (List.mem_range.2 j.2))
    refine ⟨vec (C.dim e) b, ?_⟩
    rw [C.iter_vec, vec_eq_of_agree hb]
    funext i
    by_cases hij : i = j
    · subst hij
      simp [vec]
    · have : j.1 ≠ i.1 := fun e ↦ hij (Fin.ext e.symm)
      simp [vec, this, Pi.single_eq_of_ne hij]
  have : v ∈ (C.iter e k).range := by
    rw [← Finset.univ_sum_single v]
    refine sum_mem fun j _ ↦ ?_
    have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases h01 (v j) with h0 | h1
    · rw [h0, Pi.single_zero]
      exact zero_mem _
    · rw [h1]
      exact hunit j
  exact this

/-- `Fits` as a program. -/
def fitsB (T : List Tower) : Bool :=
  decide ((T.map Tower.length).sum = C.total) &&
  ((List.range C.layers.length).all fun h ↦
    (Cell.meeting T h).sublists.all fun s ↦
      s.isEmpty || !agree (C.dim h) (s.foldr (fun i a ↦
        C.pow (T.get i).filtration (h - (T.get i).filtration) (T.get i).gen ^^^ a) 0) 0) &&
  T.all fun t ↦ decide (t.filtration + t.length ≤ C.layers.length)

lemma fits_of_fitsB {T : List Tower} (h : C.fitsB T = true) : C.Fits T := by
  simp only [fitsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1.1, fun g hg s hs hne hsum ↦ ?_, h.2⟩
  have h1 := h.1.2 g (List.mem_range.2 hg) s hs
  have he : s.isEmpty = false := by simpa using hne
  rw [he, Bool.false_or, Bool.not_eq_true'] at h1
  have hv : ∀ l : List (Fin T.length), vec (C.dim g) (l.foldr (fun i a ↦
      C.pow (T.get i).filtration (g - (T.get i).filtration) (T.get i).gen ^^^ a) 0) =
      (l.map fun i ↦ vec (C.dim g)
        (C.pow (T.get i).filtration (g - (T.get i).filtration) (T.get i).gen)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => rw [List.foldr_cons, vec_xor, ih, List.map_cons, List.sum_cons]
  rw [← hv] at hsum
  have h2 : agree (C.dim g) (s.foldr (fun i a ↦
      C.pow (T.get i).filtration (g - (T.get i).filtration) (T.get i).gen ^^^ a) 0) 0 = true := by
    refine List.all_eq_true.2 fun i hi ↦ ?_
    have := congrFun hsum ⟨i, List.mem_range.1 hi⟩
    simp only [vec, Pi.zero_apply] at this
    split at this
    · exact absurd this one_ne_zero
    · rename_i hb
      rw [Nat.zero_testBit, beq_iff_eq]
      exact Bool.eq_false_iff.2 hb
  exact Bool.noConfusion (h2.symm.trans h1)

end Cell

namespace World

variable (W : World)

/-- The step number `i` is right, given those before it. -/
def stepOk (i : ℕ) : Bool :=
  let s := W.step i
  let C := W.cell s.cell
  let f := s.tower.filtration
  let k := s.tower.length
  (W.steps.get? i).isSome &&
  match s.why with
  | .degree =>
    agree (C.dim (f + k)) (C.pow f k s.tower.gen) 0 &&
      (List.range C.layers.length).all fun e ↦ decide (e ≤ f) || C.onto e k
  | .map m j =>
    let M := W.map m
    let t := W.step j
    decide ((W.maps.get? m).isSome ∧ j < i ∧ t.cell = M.source ∧ s.cell = M.target ∧
      t.tower.filtration = M.sourceFiltration ∧ f = M.targetFiltration ∧ t.tower.length = k ∧
      M.columns.length = (W.cell M.source).dim M.sourceFiltration) &&
      agree (C.dim f) s.tower.gen (apply M.columns t.tower.gen)
  | .add a b =>
    let x := W.step a
    let y := W.step b
    decide (a < i ∧ b < i ∧ x.cell = s.cell ∧ y.cell = s.cell ∧ x.tower.filtration = f ∧
      y.tower.filtration = f ∧ x.tower.length = k ∧ y.tower.length = k) &&
      agree (C.dim f) s.tower.gen (x.tower.gen ^^^ y.tower.gen)
  | .group g =>
    let K := W.known g
    decide ((W.groups.get? g).isSome ∧ K.1 = s.cell ∧ f < C.layers.length ∧
      (K.2.map fun e ↦ 2 ^ min e k).prod =
        ((List.range C.layers.length).map fun e ↦ C.kernelCard e k).prod) &&
      agree (C.dim (f + k)) (C.pow f k s.tower.gen) 0
  | .assumed => true

/-- *The conditions on the data.* -/
def check : Bool :=
  ((List.range W.stepCount).all W.stepOk) &&
    W.chains.all fun c ↦
      (W.cell c.1).fitsB (W.towers c.2) &&
        c.2.all fun i ↦ decide (i < W.stepCount ∧ (W.steps.get? i).isSome ∧ (W.step i).cell = c.1)

/-! ## Soundness -/

variable {W} {G : ℕ → Type*} [∀ i, AddCommGroup (G i)]

/-- Each step holds. -/
theorem Hypotheses.mem_killed (H : W.Hypotheses G) (hc : W.check = true) :
    ∀ i < W.stepCount, ∀ c, (W.step i).cell = c →
      vec ((W.cell c).dim (W.step i).tower.filtration) (W.step i).tower.gen ∈
        (H.page c).killed (W.step i).tower.length (W.step i).tower.filtration := by
  simp only [check, Bool.and_eq_true] at hc
  have hsteps := List.all_eq_true.1 hc.1
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi c hcell
    have hok := hsteps i (List.mem_range.2 hi)
    unfold stepOk at hok
    rw [Bool.and_eq_true] at hok
    obtain ⟨hsome, hok⟩ := hok
    have hmem : W.step i ∈ W.steps.toList := by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hsome
      rw [step, hx]
      exact Tree.mem_of_get? hx
    generalize W.step i = s at hok hmem hcell ⊢
    obtain ⟨sc, ⟨f, k, gen⟩, why⟩ := s
    obtain rfl : sc = c := hcell
    dsimp only at hok ⊢
    cases why with
    | assumed => exact H.assumed _ hmem rfl
    | degree =>
      simp only [Bool.and_eq_true, List.all_eq_true] at hok
      refine (H.page sc).mem_killed_of_absorbed ?_ fun e he ↦ ?_
      · rw [(W.cell sc).iter_vec]
        exact (vec_eq_of_agree hok.1).trans (vec_zero _)
      · by_cases hl : e < (W.cell sc).layers.length
        · have := hok.2 e (List.mem_range.2 hl)
          rw [Bool.or_eq_true, decide_eq_true_eq] at this
          exact (W.cell sc).surjective_of_onto (this.resolve_left (by lia))
        · intro v
          refine ⟨0, funext fun j ↦ ?_⟩
          have := (W.cell sc).dim_eq_zero (f := e + k) (by lia)
          exact absurd j.2 (by lia)
    | map m j =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hm, hj, h1, h2, h3, h4, h5, h6⟩, hgen⟩ := hok
      have hM : W.map m ∈ W.maps.toList := by
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hm
        rw [map, hx]
        exact Tree.mem_of_get? hx
      have hs' := ih j hj (hj.trans hi) _ h1
      obtain ⟨φ, hφ, hT⟩ := H.maps _ hM
      rw [h3, h5] at hs'
      rw [h2, h4, vec_eq_of_agree (h2 ▸ h4 ▸ hgen)]
      have hcol : (W.map m).columns.length = (W.cell (W.map m).source).dim (W.map m).sourceFiltration := h6
      have himg := (H.page _).map_mem_killed φ hφ _ hT hs'
      rwa [show linear _ _ (W.map m).columns (vec _ (W.step j).tower.gen) =
          vec _ (apply (W.map m).columns (W.step j).tower.gen) from ?_] at himg
      rw [← hcol]
      exact linear_vec _ _ _
    | add a b =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨ha, hb, h1, h2, h3, h4, h5, h6⟩, hgen⟩ := hok
      have hx := ih a ha (ha.trans hi) _ h1
      have hy := ih b hb (hb.trans hi) _ h2
      rw [h3, h5] at hx
      rw [h4, h6] at hy
      rw [vec_eq_of_agree hgen, vec_xor]
      exact add_mem hx hy
    | group g =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨hg, hK, hf, hprod⟩, hzero⟩ := hok
      have hmemg : W.known g ∈ W.groups.toList := by
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hg
        rw [known, hx]
        exact Tree.mem_of_get? hx
      have hG := H.groups _ hmemg
      rw [hK] at hG
      refine (H.page sc).mem_killed_of_group hG ?_ hf ?_
      · rw [show (∏ i, 2 ^ min ((W.known g).2.get i) k) =
            ((W.known g).2.map fun e ↦ 2 ^ min e k).prod from ?_, hprod,
          ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
        · exact Finset.prod_congr rfl fun e _ ↦ ((W.cell sc).card_ker e k).symm
        · rw [← List.prod_ofFn]
          exact congrArg List.prod (List.ofFn_getElem_eq_map _ fun e ↦ 2 ^ min e k)
      · rw [(W.cell sc).iter_vec]
        exact (vec_eq_of_agree hzero).trans (vec_zero _)

/-- *The groups*: if the data pass the check and the hypotheses hold, then each cell with chains is
the product of the cyclic groups of their lengths. -/
theorem nonempty_addEquiv (H : W.Hypotheses G) (hc : W.check = true) :
    ∀ c ∈ W.chains, Nonempty (G c.1 ≃+
      ∀ i : Fin (W.towers c.2).length, ZMod (2 ^ ((W.towers c.2).get i).length)) := by
  intro c hcm
  have h := hc
  simp only [check, Bool.and_eq_true] at h
  have h2 := List.all_eq_true.1 h.2 c hcm
  rw [Bool.and_eq_true, List.all_eq_true] at h2
  refine (H.page c.1).nonempty_addEquiv _ ((W.cell c.1).fits_of_fitsB h2.1) fun t ht ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
  have h3 := h2.2 i hi
  rw [decide_eq_true_eq] at h3
  exact H.mem_killed hc i h3.1 _ h3.2.2

end World

end AtlasOfSpheres.Conditional.Cells
