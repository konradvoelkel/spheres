import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
import TauCeti.Topology.Homotopy.HomotopyGroup.Map

/-!
# The operation of a self-homotopy of the identity on the homotopy groups

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `H : I × X → X` be a homotopy from the identity to the identity (`SelfHomotopy X`) that fixes
the point `x`. For a class `a ∈ π_{m+1}(X, x)`, represented by `g`, the map `(t, w) ↦ H(t, g w)` on
`S¹ × S^{m+1}` is `g` on `pt × S^{m+1}` and constant on `S¹ × pt`. Its difference to
`(t, w) ↦ g w` is a class in `π_{m+2}(X, x)`: `SelfHomotopy.pi H hx a`.

The formula (`SelfHomotopy.twist`) is the loop `t ↦ H(t, g) · g⁻¹` in the space of cubes, joined to
the constant cube at both ends by the usual contraction of `g · g⁻¹`. In the coordinates `t, s, w`
let `c = min(m(t), 2s, 2 - 2s)`; for `s ≤ 1/2` the value is `H(a(t), g(c, w))`, for `s ≥ 1/2` it
is `g(c, w)`, where `a` runs from `0` to `1` on `[1/3, 2/3]` and `m` rises from `0` to
`1` on `[0, 1/3]` and falls back on `[2/3, 1]`.

* `SelfHomotopy.pi_transport`: compatible with the change of base point along a path of fixed
  points.
* `SelfHomotopy.map_pi`: natural in the space.
* `SelfHomotopy.pi_mul`: a homomorphism on `π_{m+1}` for `m ≥ 1`.
* `SelfHomotopy.pi_refl`: the constant homotopy gives the trivial class.

Not here: additivity on `π₁`, and the class of a concatenation of two homotopies.
-/

open scoped unitInterval Topology Topology.Homotopy
open TauCeti

noncomputable section

namespace AtlasOfSpheres

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- *A homotopy from the identity of `X` to itself.* -/
structure SelfHomotopy (X : Type*) [TopologicalSpace X] extends C(I × X, X) where
  /-- it starts at the identity -/
  zero' : ∀ x, toFun (0, x) = x
  /-- it ends at the identity -/
  one' : ∀ x, toFun (1, x) = x

namespace SelfHomotopy

instance : CoeFun (SelfHomotopy X) fun _ ↦ I × X → X :=
  ⟨fun H ↦ H.toFun⟩

variable (H : SelfHomotopy X)

theorem zero (x : X) : H (0, x) = x :=
  H.zero' x

theorem one (x : X) : H (1, x) = x :=
  H.one' x

theorem continuous : Continuous H :=
  H.continuous_toFun

/-- The constant homotopy. -/
def refl (X : Type*) [TopologicalSpace X] : SelfHomotopy X where
  toFun p := p.2
  zero' _ := rfl
  one' _ := rfl

/-! ## The coordinates -/

/-- The time: `0` up to `1/3`, `1` from `2/3` on. -/
def time (t : I) : I :=
  Set.projIcc 0 1 zero_le_one (3 * (t : ℝ) - 1)

/-- The height: up from `0` to `1` on `[0, 1/3]`, down from `1` to `0` on `[2/3, 1]`. -/
def height (t : I) : I :=
  Set.projIcc 0 1 zero_le_one (min (3 * (t : ℝ)) (3 - 3 * t))

/-- The first coordinate in the small cube: up on the first half of `s`, down on the second. -/
def peak (t s : I) : I :=
  min (height t) (Set.projIcc 0 1 zero_le_one (min (2 * (s : ℝ)) (2 - 2 * s)))

theorem continuous_time : Continuous time :=
  continuous_projIcc.comp (by fun_prop)

theorem continuous_height : Continuous height :=
  continuous_projIcc.comp (by fun_prop)

theorem continuous_peak : Continuous fun p : I × I ↦ peak p.1 p.2 :=
  (continuous_height.comp continuous_fst).min (continuous_projIcc.comp (by fun_prop))

theorem height_zero : height 0 = 0 :=
  Set.projIcc_of_le_left _ (by simp)

theorem height_one : height 1 = 0 :=
  Set.projIcc_of_le_left _ (by simp)

theorem min_zero (c : I) : min c 0 = 0 :=
  min_eq_right (Subtype.mk_le_mk.2 c.prop.1)

theorem zero_min (c : I) : min 0 c = 0 :=
  min_eq_left (Subtype.mk_le_mk.2 c.prop.1)

theorem one_min (c : I) : min 1 c = c :=
  min_eq_right (Subtype.mk_le_mk.2 c.prop.2)

/-- On the boundary of the square the coordinate is `0`. -/
theorem peak_boundary {t s : I} (h : (t = 0 ∨ t = 1) ∨ s = 0 ∨ s = 1) : peak t s = 0 := by
  rcases h with (rfl | rfl) | rfl | rfl
  · rw [peak, height_zero, zero_min]
  · rw [peak, height_one, zero_min]
  · rw [peak, Set.projIcc_of_le_left _ (by simp)]
    exact min_zero _
  · rw [peak, Set.projIcc_of_le_left _ (by simp)]
    exact min_zero _

theorem peak_half {t s : I} (hs : (s : ℝ) = 1 / 2) : peak t s = height t := by
  rw [peak, Set.projIcc_of_right_le _ (by rw [hs]; norm_num)]
  exact min_eq_left (Subtype.mk_le_mk.2 (height t).prop.2)

/-- Where the height is not `1`, the time is `0` or `1`. -/
theorem time_or_height (t : I) : time t = 0 ∨ time t = 1 ∨ height t = 1 := by
  by_cases h₁ : (t : ℝ) ≤ 1 / 3
  · exact .inl (Set.projIcc_of_le_left _ (by linarith))
  by_cases h₂ : 2 / 3 ≤ (t : ℝ)
  · exact .inr (.inl (Set.projIcc_of_right_le _ (by linarith)))
  · exact .inr (.inr (Set.projIcc_of_right_le _ (le_min (by linarith) (by linarith))))

/-! ## The formula -/

variable {m : ℕ}

/-- The point of the smaller cube: the first coordinate replaced. -/
def low (z : Fin (m + 2) → I) (c : I) : Fin (m + 1) → I :=
  Function.update (fun i ↦ z i.succ) 0 c

theorem continuous_low : Continuous fun q : (Fin (m + 2) → I) × I ↦ low q.1 q.2 :=
  Continuous.update (f := fun (q : (Fin (m + 2) → I) × I) (i : Fin (m + 1)) ↦ q.1 i.succ)
    (continuous_pi fun i ↦ (continuous_apply i.succ).comp continuous_fst) 0 continuous_snd

/-- The projection of the large cube to the small one. -/
def proj (z : Fin (m + 2) → I) : Fin (m + 1) → I :=
  low z (peak (z 0) (z 1))

theorem continuous_coordinate : Continuous fun z : Fin (m + 2) → I ↦ peak (z 0) (z 1) := by
  have h₀ : Continuous fun z : Fin (m + 2) → I ↦ z 0 := continuous_apply 0
  have h₁ : Continuous fun z : Fin (m + 2) → I ↦ z 1 := continuous_apply 1
  exact continuous_peak.comp (g := fun p : I × I ↦ peak p.1 p.2)
    (f := fun z : Fin (m + 2) → I ↦ (z 0, z 1)) (h₀.prodMk h₁)

theorem continuous_proj : Continuous (proj (m := m)) :=
  continuous_low.comp (continuous_id.prodMk continuous_coordinate)

/-- *The formula*: see the header. -/
def twist (g : (Fin (m + 1) → I) → X) (z : Fin (m + 2) → I) : X :=
  if (z 1 : ℝ) ≤ 1 / 2 then H (time (z 0), g (proj z)) else g (proj z)

theorem low_mem_boundary_of_eq {z : Fin (m + 2) → I} {c : I} (hc : c = 0 ∨ c = 1) :
    low z c ∈ Cube.boundary (Fin (m + 1)) :=
  ⟨0, by rwa [low, Function.update_self]⟩

theorem low_mem_boundary {z : Fin (m + 2) → I} {c : I} {i : Fin (m + 1)} (hi : i ≠ 0)
    (h : z i.succ = 0 ∨ z i.succ = 1) : low z c ∈ Cube.boundary (Fin (m + 1)) :=
  ⟨i, by rwa [low, Function.update_of_ne hi]⟩

/-- With the first coordinate cut off anywhere, the boundary goes to the boundary. -/
theorem low_min_mem_boundary (r : I) {z : Fin (m + 2) → I} (hz : z ∈ Cube.boundary (Fin (m + 2))) :
    low z (min r (peak (z 0) (z 1))) ∈ Cube.boundary (Fin (m + 1)) := by
  obtain ⟨i, hi⟩ := hz
  induction i using Fin.cases with
  | zero => exact low_mem_boundary_of_eq (.inl (by rw [peak_boundary (.inl hi), min_zero]))
  | succ i =>
    by_cases h : i = 0
    · subst h
      have hi' : z 1 = 0 ∨ z 1 = 1 := hi
      exact low_mem_boundary_of_eq (.inl (by rw [peak_boundary (.inr hi'), min_zero]))
    · exact low_mem_boundary h hi

theorem proj_mem_boundary {z : Fin (m + 2) → I} (hz : z ∈ Cube.boundary (Fin (m + 2))) :
    proj z ∈ Cube.boundary (Fin (m + 1)) := by
  have h := low_min_mem_boundary 1 hz
  rwa [one_min] at h

/-- On the boundary of the large cube the value is the one on the boundary of the small cube. -/
theorem twist_boundary {g : (Fin (m + 1) → I) → X} {x : X}
    (hg : ∀ w ∈ Cube.boundary (Fin (m + 1)), g w = x) (hx : ∀ t, H (t, x) = x)
    {z : Fin (m + 2) → I} (hz : z ∈ Cube.boundary (Fin (m + 2))) : H.twist g z = x := by
  rw [twist, hg _ (proj_mem_boundary hz), hx, ite_self]

/-- The formula is continuous in families. -/
theorem continuous_twist {P : Type*} [TopologicalSpace P] {g : P → (Fin (m + 1) → I) → X}
    {x : P → X} (hc : Continuous fun q : P × (Fin (m + 1) → I) ↦ g q.1 q.2)
    (hg : ∀ p, ∀ w ∈ Cube.boundary (Fin (m + 1)), g p w = x p) (hx : ∀ p t, H (t, x p) = x p) :
    Continuous fun q : P × (Fin (m + 2) → I) ↦ H.twist (g q.1) q.2 := by
  have h₁ : Continuous fun q : P × (Fin (m + 2) → I) ↦ g q.1 (proj q.2) :=
    hc.comp (continuous_fst.prodMk (continuous_proj.comp continuous_snd))
  have h₂ : Continuous fun q : P × (Fin (m + 2) → I) ↦ time (q.2 0) :=
    continuous_time.comp ((continuous_apply 0).comp continuous_snd)
  have h₃ : Continuous fun q : P × (Fin (m + 2) → I) ↦ (q.2 1 : ℝ) :=
    continuous_subtypeVal.comp ((continuous_apply 1).comp continuous_snd)
  refine Continuous.if_le (H.continuous.comp (h₂.prodMk h₁)) h₁ h₃ continuous_const ?_
  intro q hq
  change H (time (q.2 0), g q.1 (proj q.2)) = g q.1 (proj q.2)
  rcases time_or_height (q.2 0) with h | h | h
  · rw [h, H.zero]
  · rw [h, H.one]
  · have h' : proj q.2 ∈ Cube.boundary (Fin (m + 1)) :=
      low_mem_boundary_of_eq (.inr ((peak_half hq).trans h))
    rw [hg _ _ h', hx]

/-! ## On generalized loops and homotopy groups -/

variable {x y : X}

/-- The operation on generalized loops. -/
def loop (hx : ∀ t, H (t, x) = x) (g : Ω^ (Fin (m + 1)) X x) : Ω^ (Fin (m + 2)) X x :=
  ⟨⟨H.twist g, (H.continuous_twist (P := Unit) (g := fun _ ↦ g) (x := fun _ ↦ x)
      (g.val.continuous.comp continuous_snd) (fun _ ↦ g.property) (fun _ ↦ hx)).comp
      ((continuous_const (y := ())).prodMk continuous_id)⟩,
    fun _ ↦ H.twist_boundary g.property hx⟩

/-- A homotopy along a path of fixed points gives such a homotopy of the images. -/
def loopAlong {γ : Path x y} (hγ : ∀ s t, H (t, γ s) = γ s) (hx : ∀ t, H (t, x) = x)
    (hy : ∀ t, H (t, y) = y) {f : Ω^ (Fin (m + 1)) X x} {g : Ω^ (Fin (m + 1)) X y}
    (K : GenLoop.HomotopyAlong γ f g) :
    GenLoop.HomotopyAlong γ (H.loop hx f) (H.loop hy g) where
  toFun q := H.twist (fun w ↦ K.toHomotopy (q.1, w)) q.2
  continuous_toFun := H.continuous_twist (g := fun s w ↦ K.toHomotopy (s, w)) (x := γ)
    K.toHomotopy.continuous K.map_boundary hγ
  map_zero_left z := congrArg (fun g ↦ H.twist g z) (funext K.toHomotopy.map_zero_left)
  map_one_left z := congrArg (fun g ↦ H.twist g z) (funext K.toHomotopy.map_one_left)
  map_boundary s _ hz := H.twist_boundary (K.map_boundary s) (hγ s) hz

theorem loop_homotopic (hx : ∀ t, H (t, x) = x) {f g : Ω^ (Fin (m + 1)) X x}
    (h : GenLoop.Homotopic f g) : GenLoop.Homotopic (H.loop hx f) (H.loop hx g) := by
  obtain ⟨K⟩ := h
  have K' := H.loopAlong (γ := Path.refl x) (fun _ ↦ hx) hx hx
    (GenLoop.HomotopyAlong.ofHomotopyRel K)
  exact ((K'.homotopic_transport).trans (GenLoop.homotopic_transport_refl _).symm).symm

/-- *The operation `π_{m+1}(X, x) → π_{m+2}(X, x)`* of a self-homotopy of the identity that fixes
the base point. -/
def pi (hx : ∀ t, H (t, x) = x) : π_ (m + 1) X x → π_ (m + 2) X x :=
  Quotient.map (H.loop hx) fun _ _ ↦ H.loop_homotopic hx

theorem pi_mk (hx : ∀ t, H (t, x) = x) (g : Ω^ (Fin (m + 1)) X x) :
    H.pi hx (⟦g⟧ : π_ (m + 1) X x) = ⟦H.loop hx g⟧ :=
  rfl

/-- The operation depends only on the values of the homotopy. -/
theorem pi_congr {H H' : SelfHomotopy X} (h : ∀ q, H q = H' q) (hx : ∀ t, H (t, x) = x)
    (hx' : ∀ t, H' (t, x) = x) (a : π_ (m + 1) X x) : H.pi hx a = H'.pi hx' a := by
  induction a using Quotient.inductionOn with
  | h g =>
    rw [pi_mk, pi_mk]
    refine congrArg _ (_root_.GenLoop.ext _ _ fun z ↦ ?_)
    change H.twist g z = H'.twist g z
    rw [twist, twist, h]

/-- The operation commutes with the change of base point along a path of fixed points. -/
theorem pi_transport {γ : Path x y} (hγ : ∀ s t, H (t, γ s) = γ s) (hx : ∀ t, H (t, x) = x)
    (hy : ∀ t, H (t, y) = y) (a : π_ (m + 1) X x) :
    H.pi hy (homotopyGroupTransport γ a) = homotopyGroupTransport γ (H.pi hx a) := by
  induction a using Quotient.inductionOn with
  | h f =>
    rw [homotopyGroupTransport_mk, pi_mk, pi_mk, homotopyGroupTransport_mk]
    exact Quotient.sound
      (H.loopAlong hγ hx hy (GenLoop.collarHomotopyAlong γ f)).homotopic_transport

/-- The operation is natural in the space. -/
theorem map_pi (H' : SelfHomotopy Y) (φ : C(X, Y)) (hφ : ∀ t x, φ (H (t, x)) = H' (t, φ x))
    {y : Y} (hxy : φ x = y) (hx : ∀ t, H (t, x) = x) (hy : ∀ t, H' (t, y) = y)
    (a : π_ (m + 1) X x) :
    HomotopyGroup.map φ hxy (H.pi hx a) =
      H'.pi hy (HomotopyGroup.map φ hxy a) := by
  induction a using Quotient.inductionOn with
  | h f =>
    rw [pi_mk, HomotopyGroup.map_mk, HomotopyGroup.map_mk, pi_mk]
    refine congrArg _ (_root_.GenLoop.ext _ _ fun z ↦ ?_)
    change φ (H.twist f z) = H'.twist (fun w ↦ φ (f w)) z
    rw [twist, twist, apply_ite φ, hφ]

theorem low_update (z : Fin (m + 3) → I) (c v : I) :
    low (Function.update z 2 v) c = Function.update (low z c) 1 v := by
  have h : (fun i : Fin (m + 2) ↦ Function.update z 2 v i.succ) =
      Function.update (fun i ↦ z i.succ) 1 v :=
    Function.update_comp_eq_of_injective z (Fin.succ_injective _) 1 v
  rw [low, low, h, Function.update_comm (by simp)]

theorem loop_transAt (hx : ∀ t, H (t, x) = x) (f g : Ω^ (Fin (m + 2)) X x) :
    H.loop hx (_root_.GenLoop.transAt 1 f g) =
      _root_.GenLoop.transAt 2 (H.loop hx f) (H.loop hx g) := by
  refine _root_.GenLoop.ext _ _ fun z ↦ ?_
  have h0 (v : I) : Function.update z 2 v 0 = z 0 :=
    Function.update_of_ne (Fin.ne_of_val_ne (Nat.zero_ne_add_one 1)) _ _
  have h1 (v : I) : Function.update z 2 v 1 = z 1 :=
    Function.update_of_ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 2)) _ _
  have h2 (c : I) : low z c 1 = z 2 := Function.update_of_ne (by simp) _ _
  change H.twist (fun w ↦ if (w 1 : ℝ) ≤ 1 / 2
      then f (Function.update w 1 (Set.projIcc 0 1 zero_le_one (2 * (w 1 : ℝ))))
      else g (Function.update w 1 (Set.projIcc 0 1 zero_le_one (2 * (w 1 : ℝ) - 1)))) z =
    if (z 2 : ℝ) ≤ 1 / 2
      then H.twist f (Function.update z 2 (Set.projIcc 0 1 zero_le_one (2 * (z 2 : ℝ))))
      else H.twist g (Function.update z 2 (Set.projIcc 0 1 zero_le_one (2 * (z 2 : ℝ) - 1)))
  simp only [twist, proj, h0, h1, h2, low_update]
  split_ifs <;> rfl

/-- On `π_{m+1}` with `m ≥ 1` the operation is a homomorphism. -/
theorem pi_mul (hx : ∀ t, H (t, x) = x) (a b : π_ (m + 2) X x) :
    H.pi hx (a * b) = H.pi hx a * H.pi hx b := by
  induction a using Quotient.inductionOn with
  | h f =>
  induction b using Quotient.inductionOn with
  | h g =>
    exact (congrArg (H.pi hx) (HomotopyGroup.mul_spec (i := (1 : Fin (m + 2))))).trans
      ((congrArg (Quotient.mk _) (H.loop_transAt hx g f)).trans
        (HomotopyGroup.mul_spec (i := (2 : Fin (m + 3)))).symm)

/-- The constant homotopy gives the trivial class: cut the first coordinate off at `r → 0`. -/
theorem pi_refl (a : π_ (m + 1) X x) : (refl X).pi (fun _ ↦ rfl) a = 1 := by
  induction a using Quotient.inductionOn with
  | h g =>
    refine Eq.trans (Eq.symm (Quotient.sound ?_)) HomotopyGroup.one_def.symm
    have hp : Continuous fun q : I × (Fin (m + 2) → I) ↦ peak (q.2 0) (q.2 1) :=
      continuous_coordinate.comp continuous_snd
    let K : C(I × (Fin (m + 2) → I), X) :=
      ⟨fun q ↦ g (low q.2 (min q.1 (peak (q.2 0) (q.2 1)))),
        g.val.continuous.comp (continuous_low.comp (continuous_snd.prodMk (continuous_fst.min hp)))⟩
    have h0 (z : Fin (m + 2) → I) : K (0, z) = x :=
      (congrArg (fun c ↦ g (low z c)) (zero_min _)).trans
        (g.property (low z 0) (low_mem_boundary_of_eq (.inl rfl)))
    have h1 (z : Fin (m + 2) → I) : K (1, z) = (refl X).twist g z :=
      (congrArg (fun c ↦ g (low z c)) (one_min _)).trans (ite_self (g (proj z))).symm
    exact ⟨⟨⟨K, h0, h1⟩, fun r z hz ↦ g.property _ (low_min_mem_boundary r hz)⟩⟩

end SelfHomotopy

end AtlasOfSpheres
