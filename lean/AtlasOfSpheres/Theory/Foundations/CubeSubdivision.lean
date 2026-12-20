import TauCeti.Topology.Homotopy.Extension.Cube

/-!
# Subdividing a cube into small cubes, filled one after the other

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

The cube `I × I^N` is cut into `M ^ (|N| + 1)` cubes. A cell is given by a pair `a = (k, c)` of a
number and a family of numbers: `2 * m` stands for the vertex `m / M` of the interval, `2 * m + 1`
for the interval from `m / M` to `(m + 1) / M`. The cells with `k` odd that do not lie in a side of
the cube are called *prisms*; they can have any dimension from `1` to `|N| + 1`.

Filled in the order of `gridKey` (by `k`, then by the dimension), each prism meets the bottom and
the sides `openBox N` of the cube and the earlier prisms exactly in its own bottom and sides
`gridBox M a`; only its top face is free. This is the bookkeeping behind the extension of maps and
of lifts "cube by cube, over the skeleta".

* `gridCell M a`, `gridBox M a`; `gridMap M a`, `gridInv M a`: the affine parametrization of a cell
  by a cube and its inverse; they match `gridBox M a` with the bottom and the sides.
* `exists_gridCell_subset`: for `M` large, a map to `U ∪ V` sends each cell to `U` or to `V`.
* `mem_gridBox_of_mem_openBox`, `mem_gridBox_of_mem_gridCell`, `exists_of_mem_gridBox`,
  `exists_mem_gridCell`: the order of the prisms.
* `gridMap_one_mem_gridCell`, `gridInv_fst_eq_one`: the top face of a prism;
  `exists_gridCell_subset_top`: the cells in the top face of the cube.
* `gridCell_subset`: a cell containing a point of a prism off its bottom and sides contains the
  prism or its top face.
-/

open Set Topology unitInterval TauCeti

namespace AtlasOfSpheres

section Glue

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two maps that are continuous on closed sets and agree on the intersection glue. -/
theorem continuousOn_piecewise_union {A D : Set X} [∀ x, Decidable (x ∈ A)]
    (hA : IsClosed A) (hD : IsClosed D)
    {f g : X → Y} (hf : ContinuousOn f A) (hg : ContinuousOn g D)
    (h : ∀ x ∈ A, x ∈ D → f x = g x) : ContinuousOn (A.piecewise f g) (A ∪ D) := by
  refine (hf.congr fun x hx ↦ piecewise_eq_of_mem _ _ _ hx).union_of_isClosed
    (hg.congr fun x hx ↦ ?_) hA hD
  by_cases hxA : x ∈ A
  · rw [piecewise_eq_of_mem _ _ _ hxA, h x hxA hx]
  · rw [piecewise_eq_of_notMem _ _ _ hxA]

/-- `continuousOn_piecewise_union` without naming the glued map. -/
theorem exists_continuousOn_union {A D : Set X} (hA : IsClosed A) (hD : IsClosed D) {f g : X → Y}
    (hf : ContinuousOn f A) (hg : ContinuousOn g D) (h : ∀ x ∈ A, x ∈ D → f x = g x) :
    ∃ k : X → Y, ContinuousOn k (A ∪ D) ∧ EqOn k f A ∧ EqOn k g D := by
  classical
  refine ⟨A.piecewise f g, continuousOn_piecewise_union hA hD hf hg h, piecewise_eqOn _ _ _,
    fun x hx ↦ ?_⟩
  by_cases hxA : x ∈ A
  · rw [piecewise_eq_of_mem _ _ _ hxA, h x hxA hx]
  · exact piecewise_eq_of_notMem _ _ _ hxA

end Glue

/-- The bottom and the sides of the cube `I × I^N`: all faces but `{1} × I^N`. -/
abbrev openBox (N : Type*) : Set (I × (N → I)) := cylinderExtensionDomain (Cube.boundary N)

/-- The bottom and the sides of the cube form a closed set. -/
theorem isClosed_openBox (N : Type*) [Finite N] : IsClosed (openBox N) :=
  isClosed_cylinderExtensionDomain Cube.isClosed_boundary

section Grid

/-- The cells of the subdivision of `I` into `M` intervals: the vertex `m / M` for `c = 2 * m`, the
interval from `m / M` to `(m + 1) / M` for `c = 2 * m + 1`. -/
def gridSeg (M c : ℕ) : Set I :=
  {x | ((c / 2 : ℕ) : ℝ) ≤ M * (x : ℝ) ∧ M * (x : ℝ) ≤ ((c + 1) / 2 : ℕ)}

/-- The affine parametrization of a cell; constant for a vertex. -/
noncomputable def gridPt (M c : ℕ) (s : I) : I :=
  projIcc 0 1 zero_le_one ((((c / 2 : ℕ) : ℝ) + (c % 2 : ℕ) * s) / M)

/-- The affine coordinate on an interval of the subdivision. -/
noncomputable def gridCoord (M c : ℕ) (x : I) : I :=
  projIcc 0 1 zero_le_one (M * (x : ℝ) - (c / 2 : ℕ))

variable {M c c' : ℕ}

/-- A cell of the subdivision of `I` is closed. -/
theorem isClosed_gridSeg : IsClosed (gridSeg M c) := by
  rw [gridSeg, ofPred_and]
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))

/-- The parametrization of a cell is continuous. -/
@[fun_prop]
theorem continuous_gridPt : Continuous (gridPt M c) :=
  continuous_projIcc.comp (by fun_prop)

/-- The affine coordinate is continuous. -/
@[fun_prop]
theorem continuous_gridCoord : Continuous (gridCoord M c) :=
  continuous_projIcc.comp (by fun_prop)

/-- The parametrization in coordinates: `M · gridPt M c s = ⌊c/2⌋ + (c mod 2) · s`. -/
theorem mul_gridPt (hM : 0 < M) (hc : c ≤ 2 * M) (s : I) :
    M * (gridPt M c s : ℝ) = (c / 2 : ℕ) + (c % 2 : ℕ) * s := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h0 : (0 : ℝ) ≤ (c % 2 : ℕ) * (s : ℝ) := mul_nonneg (Nat.cast_nonneg _) s.2.1
  have h1 : ((c % 2 : ℕ) : ℝ) * (s : ℝ) ≤ (c % 2 : ℕ) :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) s.2.2
  have h2 : ((c / 2 : ℕ) : ℝ) + (c % 2 : ℕ) ≤ M := by
    have : c / 2 + c % 2 ≤ M := by omega
    exact_mod_cast this
  rw [gridPt, projIcc_of_mem zero_le_one
    ⟨by positivity, (div_le_one hM').2 (by linarith)⟩]
  field_simp

/-- The parametrization takes values in the cell. -/
theorem gridPt_mem (hM : 0 < M) (hc : c ≤ 2 * M) (s : I) : gridPt M c s ∈ gridSeg M c := by
  have h1 : ((c % 2 : ℕ) : ℝ) * (s : ℝ) ≤ (c % 2 : ℕ) :=
    mul_le_of_le_one_right (Nat.cast_nonneg _) s.2.2
  have h2 : ((c / 2 : ℕ) : ℝ) + (c % 2 : ℕ) = ((c + 1) / 2 : ℕ) := by
    have : c / 2 + c % 2 = (c + 1) / 2 := by omega
    exact_mod_cast this
  rw [gridSeg, mem_ofPred_eq, mul_gridPt hM hc]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) s.2.1), by linarith⟩

/-- On its cell the affine coordinate is `M x - ⌊c/2⌋`. -/
theorem gridCoord_of_mem {x : I} (hx : x ∈ gridSeg M c) :
    (gridCoord M c x : ℝ) = M * x - (c / 2 : ℕ) := by
  have h : (((c + 1) / 2 : ℕ) : ℝ) ≤ (c / 2 : ℕ) + 1 := by
    have : (c + 1) / 2 ≤ c / 2 + 1 := by omega
    exact_mod_cast this
  rw [gridCoord, projIcc_of_mem zero_le_one ⟨by linarith [hx.1], by linarith [hx.2]⟩]

/-- The affine coordinate is a left inverse of the parametrization on the cell. -/
theorem gridPt_gridCoord (hM : 0 < M) (hc : c ≤ 2 * M) {x : I} (hx : x ∈ gridSeg M c) :
    gridPt M c (gridCoord M c x) = x := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine Subtype.ext (mul_left_cancel₀ hM'.ne' ?_)
  rw [mul_gridPt hM hc, gridCoord_of_mem hx]
  rcases Nat.mod_two_eq_zero_or_one c with h | h
  · have h2 : (c + 1) / 2 = c / 2 := by omega
    have := hx.2
    rw [h2] at this
    rw [h]
    push_cast
    linarith [hx.1]
  · rw [h]
    push_cast
    ring

/-- The cell that contains a point in its relative interior is the smallest one at this point. -/
theorem gridSeg_index_le {x : I} (hx : x ∈ gridSeg M c) (hx' : x ∈ gridSeg M c')
    (h₀ : c % 2 = 1 → M * (x : ℝ) ≠ (c / 2 : ℕ))
    (h₁ : c % 2 = 1 → M * (x : ℝ) ≠ ((c + 1) / 2 : ℕ)) :
    c' / 2 ≤ c / 2 ∧ (c + 1) / 2 ≤ (c' + 1) / 2 := by
  rcases Nat.mod_two_eq_zero_or_one c with h | h
  · have h2 : (c + 1) / 2 = c / 2 := by omega
    have h3 := hx.2
    rw [h2] at h3 ⊢
    exact ⟨by exact_mod_cast hx'.1.trans h3, by exact_mod_cast hx.1.trans hx'.2⟩
  · have h3 : ((c / 2 : ℕ) : ℝ) < ((c' + 1) / 2 : ℕ) := (hx.1.lt_of_ne' (h₀ h)).trans_le hx'.2
    have h4 : ((c' / 2 : ℕ) : ℝ) < ((c + 1) / 2 : ℕ) := hx'.1.trans_lt (hx.2.lt_of_ne (h₁ h))
    rw [Nat.cast_lt] at h3 h4
    omega

/-- A cell lies in another one if its end points lie between those of the other. -/
theorem gridSeg_subset (h : c' / 2 ≤ c / 2 ∧ (c + 1) / 2 ≤ (c' + 1) / 2) :
    gridSeg M c ⊆ gridSeg M c' := fun _ hx ↦
  ⟨(Nat.cast_le.2 h.1).trans hx.1, hx.2.trans (Nat.cast_le.2 h.2)⟩

/-- Every point `x ≠ 0` lies in an interval of the subdivision. -/
theorem exists_mem_gridSeg (hM : 0 < M) {x : I} (hx : x ≠ 0) :
    ∃ c, c % 2 = 1 ∧ c < 2 * M ∧ x ∈ gridSeg M c := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hpos : 0 < (M : ℝ) * x := mul_pos hM' (unitInterval.pos_iff_ne_zero.2 hx)
  have h0 : 0 < ⌈(M : ℝ) * x⌉₊ := Nat.ceil_pos.2 hpos
  have h1 : ⌈(M : ℝ) * x⌉₊ ≤ M := Nat.ceil_le.2 (mul_le_of_le_one_right hM'.le x.2.2)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  refine ⟨2 * m + 1, by omega, by omega, ?_, ?_⟩
  · have h2 : (2 * m + 1) / 2 = m := by omega
    rw [h2]
    exact (Nat.lt_ceil.1 (by omega)).le
  · have h2 : (2 * m + 1 + 1) / 2 = ⌈(M : ℝ) * x⌉₊ := by omega
    rw [h2]
    exact Nat.le_ceil _

variable {N : Type}

/-- The cells of the subdivision of `I × I^N` into `M ^ (|N| + 1)` cubes. -/
def gridCell (M : ℕ) (a : ℕ × (N → ℕ)) : Set (I × (N → I)) :=
  {x | x.1 ∈ gridSeg M a.1 ∧ ∀ o, x.2 o ∈ gridSeg M (a.2 o)}

/-- A cell of the subdivision of the cube is closed. -/
theorem isClosed_gridCell {a : ℕ × (N → ℕ)} : IsClosed (gridCell M a) := by
  have h : gridCell M a = Prod.fst ⁻¹' gridSeg M a.1 ∩
      ⋂ o, (fun x : I × (N → I) ↦ x.2 o) ⁻¹' gridSeg M (a.2 o) := by
    ext
    simp [gridCell]
  rw [h]
  exact (isClosed_gridSeg.preimage continuous_fst).inter
    (isClosed_iInter fun o ↦ isClosed_gridSeg.preimage (by fun_prop))

/-- The bottom and the sides of a cell. -/
def gridBox (M : ℕ) (a : ℕ × (N → ℕ)) : Set (I × (N → I)) :=
  {x ∈ gridCell M a | M * (x.1 : ℝ) = (a.1 / 2 : ℕ) ∨
    ∃ o, a.2 o % 2 = 1 ∧
      (M * (x.2 o : ℝ) = (a.2 o / 2 : ℕ) ∨ M * (x.2 o : ℝ) = ((a.2 o + 1) / 2 : ℕ))}

/-- The directions of a cell, apart from the first one. -/
abbrev gridDir (a : ℕ × (N → ℕ)) : Type := {o // a.2 o % 2 = 1}

open Classical in
/-- The affine parametrization of a cell. -/
noncomputable def gridMap (M : ℕ) (a : ℕ × (N → ℕ)) : C(I × (gridDir a → I), I × (N → I)) where
  toFun x := (gridPt M a.1 x.1, fun o ↦
    gridPt M (a.2 o) (if h : a.2 o % 2 = 1 then x.2 ⟨o, h⟩ else 0))
  continuous_toFun := by
    refine Continuous.prodMk (by fun_prop) (continuous_pi fun o ↦ continuous_gridPt.comp ?_)
    split_ifs <;> fun_prop

/-- The affine coordinates on a cell. -/
noncomputable def gridInv (M : ℕ) (a : ℕ × (N → ℕ)) : C(I × (N → I), I × (gridDir a → I)) where
  toFun x := (gridCoord M a.1 x.1, fun o ↦ gridCoord M (a.2 o) (x.2 o))

variable {a : ℕ × (N → ℕ)}

/-- The parametrization of a cell takes values in the cell. -/
theorem gridMap_mem (hM : 0 < M) (h₁ : a.1 ≤ 2 * M) (h₂ : ∀ o, a.2 o ≤ 2 * M)
    (x : I × (gridDir a → I)) : gridMap M a x ∈ gridCell M a :=
  ⟨gridPt_mem hM h₁ _, fun o ↦ gridPt_mem hM (h₂ o) _⟩

/-- The affine coordinates are a right inverse of the parametrization on the cell. -/
theorem gridMap_gridInv (hM : 0 < M) (h₁ : a.1 ≤ 2 * M) (h₂ : ∀ o, a.2 o ≤ 2 * M)
    {x : I × (N → I)} (hx : x ∈ gridCell M a) : gridMap M a (gridInv M a x) = x := by
  refine Prod.ext (gridPt_gridCoord hM h₁ hx.1) (funext fun o ↦ ?_)
  by_cases h : a.2 o % 2 = 1
  · simpa [gridMap, gridInv, h] using gridPt_gridCoord hM (h₂ o) (hx.2 o)
  · rw [← gridPt_gridCoord hM (h₂ o) (hx.2 o)]
    have h' : a.2 o % 2 = 0 := by omega
    simp [gridMap, gridPt, h']

/-- The parametrization sends the bottom and the sides of the cube to the bottom and the sides of
the cell. -/
theorem gridMap_mem_gridBox (hM : 0 < M) (h₁ : a.1 ≤ 2 * M) (h₂ : ∀ o, a.2 o ≤ 2 * M)
    {x : I × (gridDir a → I)} (hx : x ∈ openBox (gridDir a)) : gridMap M a x ∈ gridBox M a := by
  refine ⟨gridMap_mem hM h₁ h₂ x, ?_⟩
  rcases mem_cylinderExtensionDomain_iff.1 hx with h | ⟨⟨o, ho⟩, h⟩
  · exact .inl ((mul_gridPt hM h₁ _).trans (by simp [h]))
  · refine .inr ⟨o, ho, ?_⟩
    have h3 : M * ((gridMap M a x).2 o : ℝ) = (a.2 o / 2 : ℕ) + x.2 ⟨o, ho⟩ := by
      refine (mul_gridPt hM (h₂ o) _).trans ?_
      simp [ho]
    have h4 : (a.2 o + 1) / 2 = a.2 o / 2 + 1 := by omega
    rw [h3, h4]
    exact h.imp (fun h ↦ by simp [h]) fun h ↦ by simp [h]

/-- The affine coordinates send the bottom and the sides of the cell to those of the cube. -/
theorem gridInv_mem_openBox {x : I × (N → I)} (hx : x ∈ gridBox M a) :
    gridInv M a x ∈ openBox (gridDir a) := by
  rcases hx.2 with h | ⟨o, ho, h⟩
  · refine .inl (Subtype.ext ((gridCoord_of_mem hx.1.1).trans ?_))
    simp [h]
  · refine .inr ⟨⟨o, ho⟩, ?_⟩
    have h3 := gridCoord_of_mem (hx.1.2 o)
    have h4 : (a.2 o + 1) / 2 = a.2 o / 2 + 1 := by omega
    rw [h4] at h
    exact h.imp (fun h ↦ Subtype.ext (h3.trans (by simp [h]))) fun h ↦
      Subtype.ext (h3.trans (by simp [h]))

/-- **Lebesgue's number lemma for the subdivision**: for `M` large, a map to `U ∪ V` with `U`, `V`
open sends each cell into `U` or into `V`. -/
theorem exists_gridCell_subset {X : Type*} [TopologicalSpace X] [Finite N] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (φ : C(I × (N → I), X)) :
    ∃ M, 0 < M ∧ ∀ a, gridCell M a ⊆ φ ⁻¹' U ∨ gridCell M a ⊆ φ ⁻¹' V := by
  have := Fintype.ofFinite N
  obtain ⟨δ, hδ, H⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set (I × (N → I))))
    (c := fun b : Bool ↦ φ ⁻¹' (if b then U else V)) isCompact_univ
    (fun b ↦ by cases b <;> simpa using IsOpen.preimage φ.continuous ‹_›) fun x _ ↦ by
      have h : φ x ∈ U ∪ V := hUV ▸ mem_univ _
      exact mem_iUnion.2 (h.elim (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  have hM' : (0 : ℝ) < M := (one_div_pos.2 hδ).trans hM
  rw [div_lt_iff₀ hδ] at hM
  have hdist {c : ℕ} {x y : I} (hx : x ∈ gridSeg M c) (hy : y ∈ gridSeg M c) : dist x y < δ := by
    have h : (((c + 1) / 2 : ℕ) : ℝ) ≤ (c / 2 : ℕ) + 1 := by
      have : (c + 1) / 2 ≤ c / 2 + 1 := by omega
      exact_mod_cast this
    rw [Subtype.dist_eq, Real.dist_eq, ← mul_lt_mul_iff_right₀ hM', ← abs_of_pos hM', ← abs_mul,
      abs_of_pos hM']
    refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) hM <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  refine ⟨M, by exact_mod_cast hM', fun a ↦ ?_⟩
  rcases (gridCell M a).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact .inl (h ▸ empty_subset _)
  obtain ⟨b, hb⟩ := H x (mem_univ _)
  have h : gridCell M a ⊆ φ ⁻¹' (if b then U else V) := fun y hy ↦ hb <| Metric.mem_ball.2 <|
    max_lt (hdist hy.1 hx.1) ((dist_pi_lt_iff hδ).2 fun o ↦ hdist (hy.2 o) (hx.2 o))
  cases b
  exacts [.inr h, .inl h]

/-- If a cell contains a point of the interior of a prism, or of its top face, then it contains the
prism, or its top face. -/
theorem gridCell_subset {b : ℕ × (N → ℕ)} (ha : a.1 % 2 = 1) {x : I × (N → I)}
    (hx : x ∈ gridCell M a) (hxa : x ∉ gridBox M a) (hxb : x ∈ gridCell M b) :
    gridCell M a ⊆ gridCell M b ∨
      x ∈ gridCell M (a.1 + 1, a.2) ∧ gridCell M (a.1 + 1, a.2) ⊆ gridCell M b := by
  have h₀ : M * (x.1 : ℝ) ≠ (a.1 / 2 : ℕ) := fun h ↦ hxa ⟨hx, .inl h⟩
  have h₁ (o) : gridSeg M (a.2 o) ⊆ gridSeg M (b.2 o) :=
    gridSeg_subset (gridSeg_index_le (hx.2 o) (hxb.2 o)
      (fun ho h ↦ hxa ⟨hx, .inr ⟨o, ho, .inl h⟩⟩) fun ho h ↦ hxa ⟨hx, .inr ⟨o, ho, .inr h⟩⟩)
  by_cases h : M * (x.1 : ℝ) = ((a.1 + 1) / 2 : ℕ)
  · have hx' : x.1 ∈ gridSeg M (a.1 + 1) := by
      have h2 : (a.1 + 1 + 1) / 2 = (a.1 + 1) / 2 := by omega
      exact ⟨h.ge, h2 ▸ h.le⟩
    refine .inr ⟨⟨hx', hx.2⟩, fun y hy ↦ ⟨?_, fun o ↦ h₁ o (hy.2 o)⟩⟩
    exact gridSeg_subset (gridSeg_index_le hx' hxb.1 (by omega) (by omega)) hy.1
  · exact .inl fun y hy ↦ ⟨gridSeg_subset (gridSeg_index_le hx.1 hxb.1 (fun _ ↦ h₀) fun _ ↦ h) hy.1,
      fun o ↦ h₁ o (hy.2 o)⟩

/-- The prisms to be filled: those that do not lie in a side of the cube. -/
def IsPrism (M : ℕ) (a : ℕ × (N → ℕ)) : Prop :=
  a.1 % 2 = 1 ∧ a.1 < 2 * M ∧ ∀ o, 0 < a.2 o ∧ a.2 o < 2 * M

variable [Fintype N]

/-- The order in which the prisms are filled: by the first coordinate, then by the dimension. -/
def gridKey (a : ℕ × (N → ℕ)) : ℕ :=
  a.1 * (Fintype.card N + 1) + (Finset.univ.filter fun o ↦ a.2 o % 2 = 1).card

/-- A prism with a smaller first index comes earlier in the order. -/
theorem gridKey_lt_of_fst_lt {b : ℕ × (N → ℕ)} (h : b.1 < a.1) : gridKey b < gridKey a := by
  have h1 : (Finset.univ.filter fun o ↦ b.2 o % 2 = 1).card ≤ Fintype.card N :=
    Finset.card_le_univ _
  have h2 : (b.1 + 1) * (Fintype.card N + 1) ≤ a.1 * (Fintype.card N + 1) :=
    Nat.mul_le_mul_right _ h
  rw [gridKey, gridKey]
  linarith

omit [Fintype N] in
/-- The top face of a prism is the cell with the next first index. -/
theorem gridMap_one_mem_gridCell (ha : IsPrism M a) (z : gridDir a → I) :
    gridMap M a (1, z) ∈ gridCell M (a.1 + 1, a.2) := by
  obtain ⟨h₁, h₂, h₃⟩ := ha
  have hM : 0 < M := by omega
  refine ⟨?_, (gridMap_mem hM h₂.le (fun o ↦ (h₃ o).2.le) _).2⟩
  have h4 : (a.1 + 1) / 2 = a.1 / 2 + a.1 % 2 := by omega
  have h5 : (a.1 + 1 + 1) / 2 = (a.1 + 1) / 2 := by omega
  have h : (M : ℝ) * (gridMap M a (1, z)).1 = ((a.1 + 1) / 2 : ℕ) := by
    refine (mul_gridPt hM h₂.le 1).trans ?_
    rw [h4]
    simp
  exact ⟨h.ge, h5 ▸ h.le⟩

omit [Fintype N] in
/-- The first coordinate is `1` on the top face of a prism. -/
theorem gridInv_fst_eq_one (ha : IsPrism M a) {x : I × (N → I)} (hx : x ∈ gridCell M a)
    (hx' : x ∈ gridCell M (a.1 + 1, a.2)) : (gridInv M a x).1 = 1 := by
  have h₁ := ha.1
  have h2 : (a.1 + 1 + 1) / 2 = (a.1 + 1) / 2 := by omega
  have h3 : (a.1 + 1) / 2 = a.1 / 2 + 1 := by omega
  have h : M * (x.1 : ℝ) = ((a.1 + 1) / 2 : ℕ) := le_antisymm (h2 ▸ hx'.1.2) hx'.1.1
  refine Subtype.ext ((gridCoord_of_mem hx.1).trans ?_)
  rw [h, h3]
  simp

omit [Fintype N] in
/-- The top face of the cube is covered by cells that lie in it. -/
theorem exists_gridCell_subset_top (hM : 0 < M) (z : N → I) :
    ∃ a, ((1 : I), z) ∈ gridCell M a ∧ ∀ x ∈ gridCell M a, x.1 = 1 := by
  have hz (o) : ∃ c, z o ∈ gridSeg M c := by
    by_cases h0 : z o = 0
    · exact ⟨0, by simp [gridSeg, h0]⟩
    · exact (exists_mem_gridSeg hM h0).imp fun c hc ↦ hc.2.2
  choose c hc using hz
  have h2 : (2 * M + 1) / 2 = M := by omega
  refine ⟨(2 * M, c), ⟨by simp [gridSeg, h2], hc⟩, fun x hx ↦ ?_⟩
  have h3 := hx.1.1
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  simp only [Nat.mul_div_cancel_left M two_pos] at h3
  exact le_antisymm x.1.2.2 ((le_mul_iff_one_le_right hM').1 h3)

omit [Fintype N] in
/-- A prism meets the sides of the cube only in its bottom and sides. -/
theorem mem_gridBox_of_mem_openBox (ha : IsPrism M a) {x : I × (N → I)} (hx : x ∈ gridCell M a)
    (hx' : x ∈ openBox N) : x ∈ gridBox M a := by
  refine ⟨hx, ?_⟩
  rcases mem_cylinderExtensionDomain_iff.1 hx' with h | ⟨o, h⟩
  · refine .inl (le_antisymm ?_ hx.1.1)
    simp [h]
  · obtain ⟨h₁, h₂⟩ := ha.2.2 o
    have h3 := hx.2 o
    rcases h with h | h
    · have h4 : a.2 o / 2 = 0 := by simpa [h] using h3.1
      exact .inr ⟨o, by omega, .inl (by simp [h, h4])⟩
    · have h4 : M ≤ (a.2 o + 1) / 2 := by simpa [h] using h3.2
      have h5 : (a.2 o + 1) / 2 = M := by omega
      exact .inr ⟨o, by omega, .inr (by simp [h, h5])⟩

/-- A prism meets an earlier one only in its bottom and sides. -/
theorem mem_gridBox_of_mem_gridCell {b : ℕ × (N → ℕ)} (ha : IsPrism M a) (hb : IsPrism M b)
    (hba : b ≠ a) (hkey : gridKey b ≤ gridKey a) {x : I × (N → I)} (hx : x ∈ gridCell M a)
    (hx' : x ∈ gridCell M b) : x ∈ gridBox M a := by
  by_contra hxa
  have hle : b.1 ≤ a.1 := not_lt.1 fun h ↦ absurd (gridKey_lt_of_fst_lt h) hkey.not_gt
  have h₀ : ((a.1 / 2 : ℕ) : ℝ) < ((b.1 + 1) / 2 : ℕ) :=
    (hx.1.1.lt_of_ne' fun h ↦ hxa ⟨hx, .inl h⟩).trans_le hx'.1.2
  rw [Nat.cast_lt] at h₀
  have h1 : b.1 = a.1 := by
    have := ha.1
    have := hb.1
    omega
  have h₁ (o) := gridSeg_index_le (hx.2 o) (hx'.2 o)
    (fun ho h ↦ hxa ⟨hx, .inr ⟨o, ho, .inl h⟩⟩) fun ho h ↦ hxa ⟨hx, .inr ⟨o, ho, .inr h⟩⟩
  rw [gridKey, gridKey, h1, Nat.add_le_add_iff_left] at hkey
  have h2 := Finset.eq_of_subset_of_card_le (fun o ho ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
    have := h₁ o
    omega) hkey
  refine hba (Prod.ext h1 (funext fun o ↦ ?_))
  have h3 := Finset.ext_iff.1 h2 o
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
  have := h₁ o
  omega

/-- The bottom and the sides of a prism lie in the sides of the cube and in earlier prisms. -/
theorem exists_of_mem_gridBox (ha : IsPrism M a) {x : I × (N → I)} (hx : x ∈ gridBox M a) :
    x ∈ openBox N ∨ ∃ b, IsPrism M b ∧ gridKey b < gridKey a ∧ x ∈ gridCell M b := by
  classical
  obtain ⟨ha₁, ha₂, ha₃⟩ := ha
  have hM : (M : ℝ) ≠ 0 := by
    have : M ≠ 0 := by omega
    exact_mod_cast this
  rcases hx.2 with h | ⟨o, ho, h⟩
  · by_cases h1 : a.1 = 1
    · refine .inl (.inl (Subtype.ext ?_))
      simpa [h1, hM] using h
    · refine .inr ⟨(a.1 - 2, a.2), ⟨by simp only; omega, by simp only; omega, ha₃⟩,
        gridKey_lt_of_fst_lt (by simp only; omega), ⟨?_, ?_⟩, hx.1.2⟩
      · rw [h, Nat.cast_le]
        simp only
        omega
      · rw [h, Nat.cast_le]
        simp only
        omega
  · -- The face in the direction `o`, where the index `a.2 o` is replaced by an even neighbour `e`.
    have hface (e : ℕ) (he : e % 2 = 0) (he₀ : 0 < e) (heM : e < 2 * M)
        (hxe : x.2 o ∈ gridSeg M e) :
        ∃ b, IsPrism M b ∧ gridKey b < gridKey a ∧ x ∈ gridCell M b := by
      refine ⟨(a.1, Function.update a.2 o e), ⟨ha₁, ha₂, fun k ↦ ?_⟩, ?_, hx.1.1, fun k ↦ ?_⟩
      · by_cases hk : k = o
        · subst hk
          simpa using ⟨he₀, heM⟩
        · simpa [hk] using ha₃ k
      · refine Nat.add_lt_add_left (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2
          ⟨o, by simpa using ho, by simp [he]⟩)) _
        intro k hk
        by_cases hko : k = o
        · subst hko
          simp [he] at hk
        · simpa [hko] using hk
      · by_cases hk : k = o
        · subst hk
          simpa using hxe
        · simpa [hk] using hx.1.2 k
    have hao := ha₃ o
    rcases h with h | h
    · by_cases h1 : a.2 o = 1
      · refine .inl (.inr ⟨o, .inl (Subtype.ext ?_)⟩)
        simpa [h1, hM] using h
      · refine .inr (hface (a.2 o - 1) (by omega) (by omega) (by omega) ⟨?_, ?_⟩)
        · rw [h, Nat.cast_le]
          omega
        · rw [h, Nat.cast_le]
          omega
    · by_cases h1 : a.2 o + 1 = 2 * M
      · refine .inl (.inr ⟨o, .inr (Subtype.ext ?_)⟩)
        have h2 : (a.2 o + 1) / 2 = M := by omega
        rw [h2] at h
        simpa using mul_left_cancel₀ hM (h.trans (mul_one _).symm)
      · refine .inr (hface (a.2 o + 1) (by omega) (by omega) (by omega) ⟨?_, ?_⟩)
        · rw [h]
        · rw [h, Nat.cast_le]
          omega

omit [Fintype N] in
/-- The prisms and the sides of the cube cover it. -/
theorem exists_mem_gridCell (hM : 0 < M) (x : I × (N → I)) :
    x ∈ openBox N ∨ ∃ a, IsPrism M a ∧ x ∈ gridCell M a := by
  by_cases h : x ∈ openBox N
  · exact .inl h
  rw [openBox, mem_cylinderExtensionDomain_iff, not_or] at h
  obtain ⟨k, hk₁, hk₂, hk₃⟩ := exists_mem_gridSeg hM h.1
  choose c hc₁ hc₂ hc₃ using fun o ↦ exists_mem_gridSeg (x := x.2 o) hM fun ho ↦ h.2 ⟨o, .inl ho⟩
  exact .inr ⟨(k, c), ⟨hk₁, hk₂, fun o ↦ ⟨by have := hc₁ o; simp only; omega, hc₂ o⟩⟩, hk₃, hc₃⟩

end Grid

end AtlasOfSpheres
