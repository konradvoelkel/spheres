import AtlasOfSpheres.Theory.Equivariant.EquivariantFreudenthal
import AtlasOfSpheres.Theory.Equivariant.EquivariantTrivialTarget
import AtlasOfSpheres.Theory.Equivariant.EquivariantDegreeRow
import AtlasOfSpheres.Theory.Classical.Freudenthal
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# The `C₂`-equivariant stable stem `0` in the weights `0`, `1`, `2`

With the equivariant suspension theorem (`EquivariantFreudenthal.lean`) a group
`π^{C₂}_{a,b}(S^{p,q})` in the stable range is the stable stem `π^{C₂}_{a-p,b-q}`, as a group
(`c2Pi_addEquiv_c2StablePi`: the stabilization `c2Stab` is additive, `c2Stab_mul`), and at the edge
of the range it maps onto it. Three unstable values that were proved before then give three cells
of the stable table in the stem `0`:

* `π^{C₂}_{0,0} ≅ ℤ ⊕ π^s_0` (`c2StablePi_zero_zero`), from the equivariant degree
  `π^{C₂}_{4,2}(S^{4,2}) ≅ ℤ ⊕ ℤ` (`c2_degree_main`); rationally it is `ℚ ⊕ ℚ`
  (`c2StablePi_zero_zero_rat`);
* `π^{C₂}_{0,1} = 0` (`c2StablePi_zero_one`), from `π^{C₂}_{2,1}(S^{2,0}) = 0`
  (`subsingleton_c2Pi_zero_one`), which is at the edge of the range;
* `π^{C₂}_{0,2} ≅ ℤ` (`c2StablePi_zero_two`), from `π^{C₂}_{4,2}(S^{4,0}) ≅ π_4(S^4)`
  (`c2PiTwoEquiv`).
-/

namespace AtlasOfSpheres

theorem C2Pi.cast_mul {p q a b p' q' a' b' : ℕ} [NeZero (a - b)] [NeZero (a' - b')] (hp : p = p')
    (hq : q = q') (ha : a = a') (hb : b = b') (x y : C2Pi p q a b) :
    C2Pi.cast hp hq ha hb (x * y) = C2Pi.cast hp hq ha hb x * C2Pi.cast hp hq ha hb y := by
  subst hp hq ha hb
  rfl

theorem c2SuspensionIter_mul (p q a b : ℕ) (hq : q ≤ p) (hb : b ≤ a) [NeZero (a - b)] (k : ℕ)
    (x y : C2Pi p q a b) :
    haveI : NeZero (a + k - b) := ⟨by have := NeZero.ne (a - b); omega⟩
    c2SuspensionIter p q a b hq hb k (x * y) =
      c2SuspensionIter p q a b hq hb k x * c2SuspensionIter p q a b hq hb k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h0 := NeZero.ne (a - b)
    have : NeZero (a + k - b) := ⟨by omega⟩
    have : NeZero (a + k + 1 - b) := ⟨by omega⟩
    show c2Suspension (p + k) q (a + k) b (by omega) (by omega) (c2SuspensionIter p q a b hq hb k (x * y)) = _
    rw [ih, ← coe_c2SuspensionHom, map_mul]
    rfl

theorem c2SignSuspensionIter_mul (p q a b : ℕ) [NeZero (a - b)] (l : ℕ) (x y : C2Pi p q a b) :
    haveI : NeZero (a + l - (b + l)) := ⟨by have := NeZero.ne (a - b); omega⟩
    c2SignSuspensionIter p q a b l (x * y) =
      c2SignSuspensionIter p q a b l x * c2SignSuspensionIter p q a b l y := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have h0 := NeZero.ne (a - b)
    have : NeZero (a + l - (b + l)) := ⟨by omega⟩
    have : NeZero (a + l + 1 - (b + l + 1)) := ⟨by omega⟩
    show c2SignSuspension (p + l) (q + l) (a + l) (b + l) (c2SignSuspensionIter p q a b l (x * y)) = _
    rw [ih, ← coe_c2SignSuspensionHom, map_mul]
    rfl

/-- **The stabilization is additive.** -/
theorem c2Stab_mul {p q a b : ℕ} {s w : ℤ} [NeZero (a - b)] (hq : q ≤ p) (hb : b ≤ a)
    (hs : (a : ℤ) - p = s) (hw : (b : ℤ) - q = w) (x y : C2Pi p q a b) :
    c2Stab p q a b s w hq hb hs hw (x * y) =
      c2Stab p q a b s w hq hb hs hw x + c2Stab p q a b s w hq hb hs hw y := by
  have hne := NeZero.ne (a - b)
  have hi := c2Stab_indices p q a b s w hq hs hw
  simp only at hi
  obtain ⟨e1, e2, e3, e4⟩ := hi
  have h2 := c2StableStart_two_le s w
  set n := c2StabIndex p q
  set l := (c2StableStart s w).2.1 + n - q
  set k := (c2StableStart s w).1 + 2 * n - p - l
  have : NeZero (a + k - b) := ⟨by omega⟩
  have : NeZero (a + k + l - (b + l)) := ⟨by omega⟩
  have : NeZero ((c2StableStart s w).2.2.1 + 2 * n - ((c2StableStart s w).2.2.2 + n)) :=
    ⟨by omega⟩
  show (C2StablePi.ι s w n).hom (Additive.ofMul (C2Pi.cast e1 e2 e3 e4
    (c2SignSuspensionIter (p + k) q (a + k) b l (c2SuspensionIter p q a b hq hb k (x * y))))) = _
  rw [c2SuspensionIter_mul, c2SignSuspensionIter_mul, C2Pi.cast_mul]
  exact map_add (C2StablePi.ι s w n).hom _ _

/-- In the stable range the group `π^{C₂}_{a,b}(S^{p,q})` is the stable stem `π^{C₂}_{a-p,b-q}`,
as a group. -/
theorem c2Pi_addEquiv_c2StablePi {p q a b : ℕ} {s w : ℤ} [NeZero (a - b)] (hq : q ≤ p)
    (hb : b ≤ a) (hs : (a : ℤ) - p = s) (hw : (b : ℤ) - q = w) (h : C2StableRange p q a b) :
    Nonempty (Additive (C2Pi p q a b) ≃+ C2StablePi s w) :=
  ⟨AddEquiv.ofBijective (AddMonoidHom.mk' (M := Additive (C2Pi p q a b)) (G := C2StablePi s w)
    (fun x ↦ c2Stab p q a b s w hq hb hs hw x.toMul)
    fun x y ↦ c2Stab_mul hq hb hs hw x.toMul y.toMul)
    ((c2SuspensionsBijective.c2Stab_bijective c2StableRange_closed hq hb hs hw h).comp
      Additive.toMul.bijective)⟩

/-- At the edge of the stable range, a trivial group `π^{C₂}_{a,b}(S^{p,q})` makes the stable stem
`π^{C₂}_{a-p,b-q}` trivial. -/
theorem subsingleton_c2StablePi {p q a b : ℕ} {s w : ℤ} (hq : q ≤ p) (hb : b ≤ a)
    (hs : (a : ℤ) - p = s) (hw : (b : ℤ) - q = w) (h : C2EdgeRange p q a b)
    [Subsingleton (C2Pi p q a b)] : Subsingleton (C2StablePi s w) :=
  (c2SuspensionsSurjective.c2Stab_surjective c2SuspensionsBijective hq hb hs hw h).subsingleton

/-- `π^{C₂}_{0,0} ≅ ℤ ⊕ π^s_0`: the degree on the fixed points and the degree. -/
theorem c2StablePi_zero_zero : Nonempty (C2StablePi 0 0 ≃+ ℤ × StableStem 0) := by
  obtain ⟨e⟩ := c2_degree_main 4 1 le_rfl (by norm_num)
  obtain ⟨e'⟩ := c2Pi_addEquiv_c2StablePi (p := 4) (q := 2) (a := 4) (b := 2) (s := 0) (w := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
  obtain ⟨e₀⟩ := spherePi_self 0
  exact ⟨(e'.symm.trans e).trans ((AddEquiv.refl ℤ).prodCongr
    (e₀.symm.trans (AddEquiv.ofBijective (stableStemι 0 0)
      (Freudenthal.bijective_stableStemι le_rfl))))⟩

/-- Rationally `π^{C₂}_{0,0}` is `ℚ ⊕ ℚ`. -/
theorem c2StablePi_zero_zero_rat : Nonempty (TensorProduct ℤ (C2StablePi 0 0) ℚ ≃+ ℚ × ℚ) := by
  obtain ⟨e⟩ := c2StablePi_zero_zero
  obtain ⟨e₀⟩ := spherePi_self 0
  let e' : C2StablePi 0 0 ≃+ ℤ × ℤ := e.trans ((AddEquiv.refl ℤ).prodCongr
    ((AddEquiv.ofBijective (stableStemι 0 0) (Freudenthal.bijective_stableStemι le_rfl)).symm.trans
      e₀))
  exact ⟨(((TensorProduct.congr e'.toIntLinearEquiv (LinearEquiv.refl ℤ ℚ)).trans
    (TensorProduct.prodLeft ℤ ℤ ℤ ℤ ℚ)).trans
    ((TensorProduct.lid ℤ ℚ).prodCongr (TensorProduct.lid ℤ ℚ))).toAddEquiv⟩

/-- `π^{C₂}_{0,1} = 0`. -/
theorem c2StablePi_zero_one : Nonempty (C2StablePi 0 1 ≃+ Unit) := by
  have := subsingleton_c2Pi_zero_one 2 2
  have := subsingleton_c2StablePi (p := 2) (q := 0) (a := 2) (b := 1) (s := 0) (w := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
  exact ⟨addEquivUnitOfSubsingleton _⟩

/-- `π^{C₂}_{0,2} ≅ ℤ`. -/
theorem c2StablePi_zero_two : Nonempty (C2StablePi 0 2 ≃+ ℤ) := by
  obtain ⟨e⟩ := spherePi_self' 4 (by norm_num)
  obtain ⟨e'⟩ := c2Pi_addEquiv_c2StablePi (p := 4) (q := 0) (a := 4) (b := 2) (s := 0) (w := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
  exact ⟨e'.symm.trans ((c2PiTwoEquiv 4 4 (by norm_num)).toAdditive.trans e)⟩

end AtlasOfSpheres
