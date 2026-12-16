import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.UnitInterval

/-!
# The double mapping cylinder of a topological Nisnevich square

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib only,
no `sorry`, no axioms beyond the standard three.

`U ⊆ X` is open, `p : V ⟶ X` a locally injective continuous map, and `p` has a section `s` on a
neighbourhood `O` of the closed complement of `U` through which all points of `V` over the complement
go. These are the complex points of an elementary distinguished square. `DoubleCyl U p` is the double
mapping cylinder of `U ⟵ p⁻¹ U ⟶ V`, and `DoubleCyl.exists_homotopyEquiv` says that its projection to
`X` is a homotopy equivalence, for `X` paracompact and normal and `V` Hausdorff. The realization of
motivic spaces needs this
(`research/lean-milestone-4-work-packages.md`, package 4.4).

The proof is explicit (ours). With a Urysohn function `l` (`1` near the complement of `U`, `0` off a
closed subset of `O`) the inverse `r` sends `x` to the point `(s x, l x)` of the cylinder; so
`π ∘ r = id`. The homotopy from `r ∘ π` to the identity runs over `X`. Over a point `v` off the sheet
`s(O)` it goes down to `p v ∈ U` and up again along `v`; on the sheet it moves in the interval by
`DoubleCyl.param`, which stays at `1` where `l = 1` at the end `V`.
-/

open Topology Set unitInterval

noncomputable section

namespace AtlasOfSpheres

variable {X V : Type*} [TopologicalSpace X] [TopologicalSpace V]

/-- The gluing of the double mapping cylinder: `(w, 0) ∼ p w`, `(w, 1) ∼ w`. -/
inductive DoubleCyl.Rel (U : Set X) (p : V → X) :
    U ⊕ ({v // p v ∈ U} × I) ⊕ V → U ⊕ ({v // p v ∈ U} × I) ⊕ V → Prop
  | zero (w : {v // p v ∈ U}) : Rel U p (.inr (.inl (w, 0))) (.inl ⟨p w, w.2⟩)
  | one (w : {v // p v ∈ U}) : Rel U p (.inr (.inl (w, 1))) (.inr (.inr w))

/-- The double mapping cylinder of `U ⟵ p⁻¹ U ⟶ V`. -/
def DoubleCyl (U : Set X) (p : V → X) : Type _ := Quot (DoubleCyl.Rel U p)

namespace DoubleCyl

variable {U : Set X} {p : V → X}

instance : TopologicalSpace (DoubleCyl U p) := inferInstanceAs (TopologicalSpace (Quot _))

/-- The end `U`. -/
def left (u : U) : DoubleCyl U p := Quot.mk _ (.inl u)
/-- The cylinder. -/
def cyl (w : {v // p v ∈ U}) (t : I) : DoubleCyl U p := Quot.mk _ (.inr (.inl (w, t)))
/-- The end `V`. -/
def right (v : V) : DoubleCyl U p := Quot.mk _ (.inr (.inr v))

omit [TopologicalSpace X] [TopologicalSpace V] in
@[simp] lemma cyl_zero (w : {v // p v ∈ U}) : cyl w 0 = left ⟨p w, w.2⟩ := Quot.sound (.zero w)
omit [TopologicalSpace X] [TopologicalSpace V] in
@[simp] lemma cyl_one (w : {v // p v ∈ U}) : cyl w 1 = right (w : V) := Quot.sound (.one w)

@[fun_prop]
lemma continuous_left : Continuous (left : U → DoubleCyl U p) :=
  continuous_quot_mk.comp continuous_inl
lemma continuous_cyl : Continuous fun q : {v // p v ∈ U} × I ↦ (cyl q.1 q.2 : DoubleCyl U p) :=
  continuous_quot_mk.comp (continuous_inr.comp continuous_inl)
@[fun_prop]
lemma continuous_right : Continuous (right : V → DoubleCyl U p) :=
  continuous_quot_mk.comp (continuous_inr.comp continuous_inr)

/-- The projection to `X`. -/
def proj : DoubleCyl U p → X :=
  Quot.lift (Sum.elim (↑) (Sum.elim (fun q ↦ p q.1) p)) (by rintro _ _ (_ | _) <;> rfl)

lemma continuous_proj (hp : Continuous p) : Continuous (proj : DoubleCyl U p → X) :=
  continuous_quot_lift _ (by fun_prop)

/-- What the homotopy equivalence is built from: the section `s` of `p` over the open `O`, and the
function `l`, `1` on a neighbourhood `N` of the complement of `U` and `0` off a closed `C ⊆ O`. -/
structure Datum (U : Set X) (p : V → X) where
  /-- The section of `p` over `O`. -/
  s : X → V
  /-- The open set on which `s` is a section. -/
  O : Set X
  /-- The neighbourhood of the complement of `U` on which `l` is `1`. -/
  N : Set X
  /-- The closed subset of `O` off which `l` is `0`. -/
  C : Set X
  /-- The function that separates the complement of `U` from the complement of `C`. -/
  l : C(X, I)
  isOpen_U : IsOpen U
  isOpen_O : IsOpen O
  isOpen_N : IsOpen N
  isClosed_C : IsClosed C
  N_subset : N ⊆ O
  C_subset : C ⊆ O
  compl_subset : Uᶜ ⊆ N
  l_one : ∀ x ∈ N, l x = 1
  l_zero : ∀ x ∉ C, l x = 0
  continuousOn : ContinuousOn s O
  section_ : ∀ x ∈ O, p (s x) = x
  unique : ∀ v, p v ∉ U → s (p v) = v
  continuous_p : Continuous p
  locInj : IsLocallyInjective p

namespace Datum

variable (D : Datum U p)

/-- The sheet `s(O)`. -/
def sheet : Set V := {v | p v ∈ D.O ∧ D.s (p v) = v}

lemma mem_sheet_of_notMem {v : V} (h : p v ∉ U) : v ∈ D.sheet :=
  ⟨D.N_subset (D.compl_subset h), D.unique v h⟩

lemma isOpen_sheet : IsOpen D.sheet := by
  rw [isOpen_iff_mem_nhds]
  rintro v ⟨hv, hs⟩
  obtain ⟨B, hB, hvB, hinj⟩ := D.locInj v
  have hO : p ⁻¹' D.O ∈ 𝓝 v := (D.isOpen_O.preimage D.continuous_p).mem_nhds hv
  have hc : ContinuousAt (fun v ↦ D.s (p v)) v :=
    ContinuousAt.comp (f := p) (D.continuousOn.continuousAt (D.isOpen_O.mem_nhds hv))
      D.continuous_p.continuousAt
  have hB' : (fun v ↦ D.s (p v)) ⁻¹' B ∈ 𝓝 v :=
    hc (hB.mem_nhds (by change D.s (p v) ∈ B; rwa [hs]))
  filter_upwards [hO, hB', hB.mem_nhds hvB] with w h₁ h₂ h₃
  exact ⟨h₁, hinj h₂ h₃ (D.section_ _ h₁)⟩

lemma isClosed_sheet_inter [T2Space V] : IsClosed (D.sheet ∩ p ⁻¹' D.C) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro v hv
  by_cases hC : p v ∈ D.C
  · have hO := D.C_subset hC
    have hne : D.s (p v) ≠ v := fun h ↦ hv ⟨⟨hO, h⟩, hC⟩
    have hc : ContinuousAt (fun v ↦ D.s (p v)) v :=
      ContinuousAt.comp (f := p) (D.continuousOn.continuousAt (D.isOpen_O.mem_nhds hO))
        D.continuous_p.continuousAt
    filter_upwards [(hc.prodMk continuousAt_id).eventually
      (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hne)] with w hw h
    exact hw h.1.2
  · filter_upwards [(D.isClosed_C.isOpen_compl.preimage D.continuous_p).mem_nhds hC] with w hw h
    exact hw h.2

open Classical in
/-- `(u, k) ↦ (s u, k · l u)` in the cylinder, over `U`. -/
def down (q : U × I) : DoubleCyl U p :=
  if h : (q.1 : X) ∈ D.O then cyl ⟨D.s q.1, by rw [D.section_ _ h]; exact q.1.2⟩ (q.2 * D.l q.1)
  else left q.1

lemma down_of_mem {u : U} (h : (u : X) ∈ D.O) (k : I) :
    D.down (u, k) = cyl ⟨D.s u, by rw [D.section_ _ h]; exact u.2⟩ (k * D.l u) := dite_eq_left h

lemma down_eq_left {u : U} {k : I} (h : k * D.l u = 0) : D.down (u, k) = left u := by
  by_cases hO : (u : X) ∈ D.O
  · rw [D.down_of_mem hO, h, cyl_zero]
    exact congrArg left (Subtype.ext (D.section_ _ hO))
  · exact dite_eq_right hO

lemma continuous_down : Continuous D.down := by
  rw [continuous_iff_continuousAt]
  rintro ⟨u, k⟩
  by_cases hO : (u : X) ∈ D.O
  · have hopen : IsOpen {q : U × I | (q.1 : X) ∈ D.O} := D.isOpen_O.preimage (by fun_prop)
    refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds hO)
    rw [continuousOn_iff_continuous_domRestrict]
    have hs : Continuous fun q : {q : U × I | (q.1 : X) ∈ D.O} ↦ D.s q.1.1 :=
      D.continuousOn.comp_continuous (by fun_prop) fun q ↦ q.2
    have : Continuous fun q : {q : U × I | (q.1 : X) ∈ D.O} ↦
        (cyl ⟨D.s q.1.1, by rw [D.section_ _ q.2]; exact q.1.1.2⟩ (q.1.2 * D.l q.1.1) :
          DoubleCyl U p) :=
      continuous_cyl.comp ((hs.subtype_mk _).prodMk (by fun_prop))
    exact this.congr fun q ↦ (D.down_of_mem q.2 _).symm
  · have hC : (u : X) ∉ D.C := fun h ↦ hO (D.C_subset h)
    have : ∀ᶠ q : U × I in 𝓝 (u, k), (q.1 : X) ∉ D.C :=
      (D.isClosed_C.isOpen_compl.preimage (by fun_prop :
        Continuous fun q : U × I ↦ (q.1 : X))).mem_nhds hC
    refine ContinuousAt.congr (f := fun q : U × I ↦ left q.1) (by fun_prop) ?_
    filter_upwards [this] with q hq
    exact (D.down_eq_left (by rw [D.l_zero _ hq, mul_zero])).symm

open Classical in
/-- The inverse `x ↦ (s x, l x)`. -/
def inv (x : X) : DoubleCyl U p := if h : x ∈ U then D.down (⟨x, h⟩, 1) else right (D.s x)

lemma inv_of_mem {x : X} (h : x ∈ U) : D.inv x = D.down (⟨x, h⟩, 1) := dite_eq_left h

lemma inv_of_notMem {x : X} (h : x ∉ U) : D.inv x = right (D.s x) := dite_eq_right h

lemma inv_of_mem_N {x : X} (h : x ∈ D.N) : D.inv x = right (D.s x) := by
  by_cases hU : x ∈ U
  · rw [inv, dite_eq_left hU, D.down_of_mem (D.N_subset h), D.l_one _ h, mul_one, cyl_one]
  · exact dite_eq_right hU

lemma continuous_inv : Continuous D.inv := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hU : x ∈ U
  · refine ContinuousOn.continuousAt ?_ (D.isOpen_U.mem_nhds hU)
    rw [continuousOn_iff_continuous_domRestrict]
    exact (D.continuous_down.comp (by fun_prop : Continuous fun x : U ↦ (x, (1 : I)))).congr
      fun x ↦ by
        change _ = D.inv x
        rw [inv, dite_eq_left x.2]; rfl
  · have hN := D.compl_subset hU
    refine ContinuousAt.congr (f := fun x ↦ right (D.s x)) ?_ ?_
    · exact continuous_right.continuousAt.comp
        (D.continuousOn.continuousAt (D.isOpen_O.mem_nhds (D.N_subset hN)))
    · filter_upwards [D.isOpen_N.mem_nhds hN] with y hy using (D.inv_of_mem_N hy).symm

lemma proj_inv (x : X) : proj (D.inv x) = x := by
  by_cases hU : x ∈ U
  · rw [inv, dite_eq_left hU]
    by_cases hO : x ∈ D.O
    · rw [D.down_of_mem hO]; exact D.section_ _ hO
    · rw [down, dite_eq_right hO]; rfl
  · rw [inv, dite_eq_right hU]
    exact D.section_ _ (D.N_subset (D.compl_subset hU))

end Datum

/-- `(1 - 2τ)⁺`. -/
def first (τ : I) : I := projIcc 0 1 zero_le_one (1 - 2 * (τ : ℝ))
/-- `(2τ - 1)⁺`. -/
def second (τ : I) : I := projIcc 0 1 zero_le_one (2 * (τ : ℝ) - 1)

@[fun_prop] lemma continuous_first : Continuous first := continuous_projIcc.comp (by fun_prop)
@[fun_prop] lemma continuous_second : Continuous second := continuous_projIcc.comp (by fun_prop)
@[simp] lemma first_zero : first 0 = 1 := by simp [first]
@[simp] lemma first_one : first 1 = 0 := projIcc_of_le_left _ (by norm_num)
@[simp] lemma second_zero : second 0 = 0 := projIcc_of_le_left _ (by norm_num)
@[simp] lemma second_one : second 1 = 1 := projIcc_of_right_le _ (by norm_num)
lemma first_of_half_le {τ : I} (h : 1 / 2 ≤ (τ : ℝ)) : first τ = 0 :=
  projIcc_of_le_left _ (by linarith)
lemma second_of_le_half {τ : I} (h : (τ : ℝ) ≤ 1 / 2) : second τ = 0 :=
  projIcc_of_le_left _ (by linarith)

/-- The height on the sheet: from `l` at `τ = 0` to `t` at `τ = 1`. -/
def param (l t τ : I) : I := max (max (first τ * l) (second τ * t)) (min l t)

lemma continuous_param : Continuous fun q : (I × I) × I ↦ param q.1.1 q.1.2 q.2 := by
  unfold param; fun_prop

@[simp] lemma param_start (l t : I) : param l t 0 = l := by simp [param]
@[simp] lemma param_end (l t : I) : param l t 1 = t := by simp [param]
@[simp] lemma param_bot (l τ : I) : param l 0 τ = first τ * l := by simp [param]
@[simp] lemma param_top (τ : I) : param 1 1 τ = 1 := by
  simp [param, unitInterval.le_one']
@[simp] lemma param_zero (t τ : I) : param 0 t τ = second τ * t := by simp [param]

namespace Datum

variable (D : Datum U p)

open Classical in
/-- Off the sheet: down to `U`, and up again. -/
def off (q : ({v // p v ∈ U} × I) × I) : DoubleCyl U p :=
  if (q.2 : ℝ) ≤ 1 / 2 then D.down (⟨p q.1.1, q.1.1.2⟩, first q.2)
  else cyl q.1.1 (second q.2 * q.1.2)

lemma continuous_off : Continuous D.off := by
  have hp := D.continuous_p
  refine Continuous.if_le ?_ ?_ (by fun_prop) (by fun_prop) ?_
  · have h : Continuous fun q : ({v // p v ∈ U} × I) × I ↦ (⟨p q.1.1, q.1.1.2⟩ : U) :=
      Continuous.subtype_mk (by fun_prop) _
    exact D.continuous_down.comp (h.prodMk (continuous_first.comp continuous_snd))
  · exact continuous_cyl.comp ((by fun_prop : Continuous fun q : ({v // p v ∈ U} × I) × I ↦
      q.1.1).prodMk ((continuous_second.comp continuous_snd).mul
        (continuous_snd.comp continuous_fst)))
  · intro q hq
    rw [first_of_half_le hq.ge, second_of_le_half hq.le, zero_mul, cyl_zero,
      D.down_eq_left (zero_mul _)]

open Classical in
/-- The homotopy on the cylinder. -/
def mid (q : ({v // p v ∈ U} × I) × I) : DoubleCyl U p :=
  if (q.1.1 : V) ∈ D.sheet then cyl q.1.1 (param (D.l (p q.1.1)) q.1.2 q.2) else D.off q

lemma continuous_mid [T2Space V] : Continuous D.mid := by
  have hp := D.continuous_p
  have hcoe : Continuous fun q : ({v // p v ∈ U} × I) × I ↦ (q.1.1 : V) := by fun_prop
  rw [continuous_iff_continuousAt]
  intro q
  by_cases h : (q.1.1 : V) ∈ D.sheet
  · refine ContinuousAt.congr (f := fun q ↦ cyl q.1.1 (param (D.l (p q.1.1)) q.1.2 q.2)) ?_ ?_
    · have hl : Continuous fun q : ({v // p v ∈ U} × I) × I ↦ D.l (p q.1.1) := by fun_prop
      exact (continuous_cyl.comp ((by fun_prop : Continuous fun q : ({v // p v ∈ U} × I) × I ↦
        q.1.1).prodMk (continuous_param.comp ((hl.prodMk (by fun_prop :
          Continuous fun q : ({v // p v ∈ U} × I) × I ↦ q.1.2)).prodMk
            continuous_snd)))).continuousAt
    · filter_upwards [(D.isOpen_sheet.preimage hcoe).mem_nhds h] with q hq
      exact (ite_eq_left hq).symm
  · refine ContinuousAt.congr D.continuous_off.continuousAt ?_
    have : (q.1.1 : V) ∉ D.sheet ∩ p ⁻¹' D.C := fun h' ↦ h h'.1
    filter_upwards [(D.isClosed_sheet_inter.isOpen_compl.preimage hcoe).mem_nhds this] with q hq
    by_cases hs : (q.1.1 : V) ∈ D.sheet
    · have hl : D.l (p q.1.1) = 0 := D.l_zero _ fun hC ↦ hq ⟨hs, hC⟩
      rw [mid, ite_eq_left hs, hl, param_zero, off]
      split_ifs with hq2
      · rw [second_of_le_half hq2, zero_mul, cyl_zero, D.down_eq_left (by rw [hl, mul_zero])]
      · rfl
    · exact (ite_eq_right hs).symm

open Classical in
/-- The homotopy on `V`. -/
def top (q : V × I) : DoubleCyl U p :=
  if h : p q.1 ∈ U then D.mid ((⟨q.1, h⟩, 1), q.2) else right q.1

lemma top_of_mem {v : V} (h : p v ∈ U) (τ : I) : D.top (v, τ) = D.mid ((⟨v, h⟩, 1), τ) :=
  dite_eq_left h

lemma top_of_notMem {v : V} (h : p v ∉ U) (τ : I) : D.top (v, τ) = right v := dite_eq_right h

lemma continuous_top [T2Space V] : Continuous D.top := by
  have hp := D.continuous_p
  rw [continuous_iff_continuousAt]
  rintro ⟨v, τ⟩
  by_cases hU : p v ∈ U
  · have hopen : IsOpen {q : V × I | p q.1 ∈ U} := D.isOpen_U.preimage (by fun_prop)
    refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds hU)
    rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun q : {q : V × I | p q.1 ∈ U} ↦
        D.mid ((⟨q.1.1, q.2⟩, 1), q.1.2) := D.continuous_mid.comp (by fun_prop)
    exact this.congr fun q ↦ by
      change _ = D.top q.1
      rw [top, dite_eq_left (show p q.1.1 ∈ U from q.2)]
  · refine ContinuousAt.congr (f := fun q : V × I ↦ right q.1) (by fun_prop) ?_
    have h₁ : ∀ᶠ q : V × I in 𝓝 (v, τ), q.1 ∈ D.sheet :=
      (D.isOpen_sheet.preimage continuous_fst).mem_nhds (D.mem_sheet_of_notMem hU)
    have h₂ : ∀ᶠ q : V × I in 𝓝 (v, τ), p q.1 ∈ D.N :=
      (D.isOpen_N.preimage (by fun_prop : Continuous fun q : V × I ↦ p q.1)).mem_nhds
        (D.compl_subset hU)
    filter_upwards [h₁, h₂] with q hs hN
    by_cases h : p q.1 ∈ U
    · rw [top, dite_eq_left h, mid, ite_eq_left hs, D.l_one _ hN, param_top, cyl_one]
    · exact (D.top_of_notMem h _).symm

lemma mid_bot (w : {v // p v ∈ U}) (τ : I) :
    D.mid ((w, 0), τ) = D.down (⟨p w, w.2⟩, first τ) := by
  by_cases h : (w : V) ∈ D.sheet
  · rw [mid, ite_eq_left h, param_bot, D.down_of_mem h.1]
    congr 1
    exact Subtype.ext h.2.symm
  · rw [mid, ite_eq_right h, off]
    split_ifs with hτ
    · rfl
    · rw [first_of_half_le (not_le.mp hτ).le, D.down_eq_left (zero_mul _), mul_zero, cyl_zero]

/-- The homotopy on the double mapping cylinder. -/
def homotopyFun (q : DoubleCyl U p × I) : DoubleCyl U p :=
  Quot.lift (fun a ↦ (Sum.elim (fun u ↦ D.down (u, first q.2))
    (Sum.elim (fun w ↦ D.mid (w, q.2)) fun v ↦ D.top (v, q.2)) a)) (by
      rintro _ _ (w | w)
      · exact D.mid_bot w q.2
      · exact (D.top_of_mem w.2 q.2).symm) q.1

lemma continuous_homotopyFun [T2Space V] : Continuous D.homotopyFun := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_left ?_
  refine (Homeomorph.sumProdDistrib.symm.isQuotientMap.continuous_iff).2 ?_
  refine continuous_sum_dom.2 ⟨D.continuous_down.comp (by fun_prop), ?_⟩
  refine (Homeomorph.sumProdDistrib.symm.isQuotientMap.continuous_iff).2 ?_ 
  exact continuous_sum_dom.2 ⟨D.continuous_mid, D.continuous_top⟩

lemma mid_start (w : {v // p v ∈ U} × I) : D.mid (w, 0) = D.down (⟨p w.1, w.1.2⟩, 1) := by
  by_cases h : (w.1 : V) ∈ D.sheet
  · rw [mid, ite_eq_left h, param_start, D.down_of_mem h.1, one_mul]
    congr 1
    exact Subtype.ext h.2.symm
  · rw [mid, ite_eq_right h, off, ite_eq_left (by norm_num), first_zero]

lemma mid_end (w : {v // p v ∈ U} × I) : D.mid (w, 1) = cyl w.1 w.2 := by
  by_cases h : (w.1 : V) ∈ D.sheet
  · rw [mid, ite_eq_left h, param_end]
  · rw [mid, ite_eq_right h, off, ite_eq_right (by norm_num), second_one, one_mul]

lemma homotopyFun_zero (q : DoubleCyl U p) : D.homotopyFun (q, 0) = D.inv (proj q) := by
  obtain ⟨u | w | v⟩ := q
  · exact (congrArg (fun k ↦ D.down (u, k)) first_zero).trans (D.inv_of_mem u.2).symm
  · exact (D.mid_start w).trans (D.inv_of_mem w.1.2).symm
  · by_cases h : p v ∈ U
    · exact (D.top_of_mem h 0).trans ((D.mid_start _).trans (D.inv_of_mem h).symm)
    · exact (D.top_of_notMem h 0).trans
        ((congrArg right (D.unique v h).symm).trans (D.inv_of_notMem h).symm)

lemma homotopyFun_one (q : DoubleCyl U p) : D.homotopyFun (q, 1) = q := by
  obtain ⟨u | w | v⟩ := q
  · exact D.down_eq_left (by rw [first_one, zero_mul])
  · exact D.mid_end w
  · by_cases h : p v ∈ U
    · exact (D.top_of_mem h 1).trans ((D.mid_end _).trans (cyl_one _))
    · exact D.top_of_notMem h 1

/-- The homotopy equivalence of a datum. -/
def homotopyEquiv [T2Space V] : ContinuousMap.HomotopyEquiv (DoubleCyl U p) X where
  toFun := ⟨proj, continuous_proj D.continuous_p⟩
  invFun := ⟨D.inv, D.continuous_inv⟩
  left_inv := ⟨{
    toFun := fun q ↦ D.homotopyFun (q.2, q.1)
    continuous_toFun := D.continuous_homotopyFun.comp continuous_swap
    map_zero_left := D.homotopyFun_zero
    map_one_left := D.homotopyFun_one }⟩
  right_inv := by
    rw [show (⟨proj, continuous_proj D.continuous_p⟩ : C(DoubleCyl U p, X)).comp
      ⟨D.inv, D.continuous_inv⟩ = .id X from ContinuousMap.ext D.proj_inv]

end Datum

end DoubleCyl

/-! ### The section -/

/-- **A section of a local homeomorphism over a closed set extends to a neighbourhood**, when every
point of the closed set has exactly one preimage and the base is paracompact and normal (the case
needed here of Godement's theorem on sections of a sheaf over a closed set). -/
theorem exists_section_of_isLocalHomeomorph [ParacompactSpace X] [NormalSpace X] [Nonempty V]
    {p : V → X} (hp : IsLocalHomeomorph p) {Z : Set X} (hZ : IsClosed Z)
    (hu : ∀ z ∈ Z, ∃! v, p v = z) :
    ∃ (O : Set X) (s : X → V), IsOpen O ∧ Z ⊆ O ∧ ContinuousOn s O ∧ ∀ x ∈ O, p (s x) = x := by
  choose! g hg hgu using hu
  choose e he hpe using fun z : Z ↦ hp (g z)
  have hN : ∀ z : Z, (z : X) ∈ (e z).target := fun z ↦ by
    have := (e z).map_source (he z)
    rwa [← hpe, hg z z.2] at this
  have hsec : ∀ (z : Z) (x), x ∈ (e z).target → p ((e z).symm x) = x := fun z x hx ↦ by
    rw [hpe z]; exact (e z).right_inv hx
  obtain ⟨v, vo, hZv, vf, vu⟩ := precise_refinement_set hZ (fun z : Z ↦ (e z).target)
    (fun z ↦ (e z).open_target) fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, hN ⟨z, hz⟩⟩
  obtain ⟨w, hZw, wo, wv⟩ := exists_subset_iUnion_closure_subset hZ vo
    (fun x _ ↦ vf.point_finite x) hZv
  have wf : LocallyFinite fun i ↦ closure (w i) := vf.subset wv
  have wt : ∀ i, closure (w i) ⊆ (e i).target := fun i ↦ (wv i).trans (vu i)
  let O : Set X := {x | (∃ i, x ∈ w i) ∧
    ∀ i j, x ∈ closure (w i) → x ∈ closure (w j) → (e i).symm x = (e j).symm x}
  have hO : IsOpen O := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨⟨i₀, hi₀⟩, hx⟩
    have hfin : {i | x ∈ closure (w i)}.Finite := wf.point_finite x
    have hagree : ∀ i ∈ {i | x ∈ closure (w i)}, ∀ j ∈ {i | x ∈ closure (w i)},
        ∀ᶠ y in 𝓝 x, (e i).symm y = (e j).symm y := by
      intro i hi j hj
      obtain ⟨B, hB, hvB, hinj⟩ := hp.isLocallyInjective ((e i).symm x)
      have hci := (e i).symm.continuousAt (wt i hi)
      have hcj := (e j).symm.continuousAt (wt j hj)
      filter_upwards [hci (hB.mem_nhds hvB), hcj (hB.mem_nhds (by rwa [← hx i j hi hj])),
        (e i).open_target.mem_nhds (wt i hi), (e j).open_target.mem_nhds (wt j hj)]
        with y h₁ h₂ h₃ h₄
      exact hinj h₁ h₂ ((hsec i y h₃).trans (hsec j y h₄).symm)
    have hall := (Filter.eventually_all_finite hfin).2 fun i hi ↦
      (Filter.eventually_all_finite hfin).2 fun j hj ↦ hagree i hi j hj
    filter_upwards [(wo i₀).mem_nhds hi₀, hall,
      wf.eventually_subset (fun _ ↦ isClosed_closure) x] with y hy hy' hs
    exact ⟨⟨i₀, hy⟩, fun i j hi hj ↦ hy' i (hs hi) j (hs hj)⟩
  classical
  let s : X → V := fun x ↦ if h : ∃ i, x ∈ w i then (e h.choose).symm x else Classical.arbitrary V
  have hs : ∀ x ∈ O, ∀ i, x ∈ w i → s x = (e i).symm x := fun x hx i hi ↦ by
    have h : ∃ i, x ∈ w i := ⟨i, hi⟩
    have : s x = (e h.choose).symm x := dite_eq_left h
    rw [this]
    exact hx.2 _ _ (subset_closure h.choose_spec) (subset_closure hi)
  refine ⟨O, s, hO, fun z hz ↦ ⟨mem_iUnion.1 (hZw hz), fun i j hi hj ↦ ?_⟩, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · exact (hgu z hz _ (hsec i z (wt i hi))).trans (hgu z hz _ (hsec j z (wt j hj))).symm
  · obtain ⟨i, hi⟩ := hx.1
    refine ContinuousAt.continuousWithinAt
      (((e i).symm.continuousAt (wt i (subset_closure hi))).congr ?_)
    filter_upwards [hO.mem_nhds hx, (wo i).mem_nhds hi] with y hy hyi using (hs y hy i hyi).symm
  · obtain ⟨i, hi⟩ := hx.1
    rw [hs x hx i hi]
    exact hsec i x (wt i (subset_closure hi))

/-- The data of the homotopy equivalence exist. -/
theorem DoubleCyl.nonempty_datum [ParacompactSpace X] [NormalSpace X] [Nonempty V]
    {U : Set X} (hU : IsOpen U) {p : V → X} (hp : IsLocalHomeomorph p)
    (hu : ∀ x ∉ U, ∃! v, p v = x) : Nonempty (DoubleCyl.Datum U p) := by
  obtain ⟨O, s, hO, hZO, hs, hsec⟩ :=
    exists_section_of_isLocalHomeomorph hp hU.isClosed_compl hu
  obtain ⟨W, hW, hZW, hWO⟩ := normal_exists_closure_subset hU.isClosed_compl hO hZO
  obtain ⟨N, hN, hZN, hNW⟩ := normal_exists_closure_subset hU.isClosed_compl hW hZW
  obtain ⟨f, hf₀, hf₁, hf⟩ := exists_continuous_zero_one_of_isClosed hW.isClosed_compl
    (isClosed_closure (s := N)) (disjoint_left.2 fun x hx hx' ↦ hx (hNW hx'))
  exact ⟨{
    s, O, N
    C := closure W
    l := ⟨fun x ↦ ⟨f x, hf x⟩, by fun_prop⟩
    isOpen_U := hU
    isOpen_O := hO
    isOpen_N := hN
    isClosed_C := isClosed_closure
    N_subset := (subset_closure.trans hNW).trans (subset_closure.trans hWO)
    C_subset := hWO
    compl_subset := hZN
    l_one := fun x hx ↦ Subtype.ext (hf₁ (subset_closure hx))
    l_zero := fun x hx ↦ Subtype.ext (hf₀ fun h ↦ hx (subset_closure h))
    continuousOn := hs
    section_ := hsec
    unique := fun v hv ↦ (hu _ hv).unique (hsec _ (hZO hv)) rfl
    continuous_p := hp.continuous
    locInj := hp.isLocallyInjective }⟩

/-- **The double mapping cylinder of a topological Nisnevich square is homotopy equivalent to the
base, by the projection**: `U` open in a paracompact normal space `X`, `p : V ⟶ X` a local
homeomorphism from a Hausdorff space with exactly one preimage of each point outside `U`. -/
theorem DoubleCyl.exists_homotopyEquiv [ParacompactSpace X] [NormalSpace X] [T2Space V]
    {U : Set X} (hU : IsOpen U) {p : V → X} (hp : IsLocalHomeomorph p)
    (hu : ∀ x ∉ U, ∃! v, p v = x) :
    ∃ e : ContinuousMap.HomotopyEquiv (DoubleCyl U p) X,
      e.toFun = ⟨DoubleCyl.proj, DoubleCyl.continuous_proj hp.continuous⟩ := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hall : ∀ x, x ∈ U := fun x ↦ by
      by_contra h
      exact hV.elim (hu x h).choose
    let π : C(DoubleCyl U p, X) := ⟨DoubleCyl.proj, DoubleCyl.continuous_proj hp.continuous⟩
    let i : C(X, DoubleCyl U p) := ⟨fun x ↦ DoubleCyl.left ⟨x, hall x⟩, by fun_prop⟩
    have h₁ : i.comp π = .id _ := by
      ext ⟨u | w | v⟩
      · rfl
      · exact hV.elim w.1
      · exact hV.elim v
    have h₂ : π.comp i = .id _ := rfl
    exact ⟨⟨π, i, by rw [h₁], by rw [h₂]⟩, rfl⟩
  · obtain ⟨D⟩ := DoubleCyl.nonempty_datum hU hp hu
    exact ⟨D.homotopyEquiv, rfl⟩

end AtlasOfSpheres

end
