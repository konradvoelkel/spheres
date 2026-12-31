import AtlasOfSpheres.Theory.Motivic.SplitCayleyPlane
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.StdBasis

/-!
# The automorphisms of the split Albert algebra

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.
## Main definitions and results

* `sharp`, the adjoint `x ↦ x^♯` of the split Albert algebra, a quadratic map; `cross`, its
  polarization. The points of the plane are the `x` with `diagSum x = 1` and `x^♯ = 0`
  (`isRankOne_iff_sharp`).
* `F4 R`: *the `R`-linear bijections of the split Albert algebra over `R` that preserve the unit
  and the adjoint*. They preserve the trace (`F4.diagSum_eq`) and act on the points of the plane
  (`F4.isRankOne`).
* `F4.map`: base change along a ring map, with `F4.map_id`, `F4.map_map`, and uniqueness
  (`F4.eq_map`). So `R ↦ F4 R` is a functor to groups.

## Which group this is

The definition uses the unit and the adjoint and not the product `(xy + yx)/2`, which needs `1/2`;
nothing in it or in the proofs divides by `2` or by `3`. That these maps are the automorphisms of
the quadratic Jordan algebra, that they preserve the cubic norm, and that the functor is represented
by a smooth, connected group scheme over `ℤ`, the split group of type F₄, is expected but
*not proved here*. The name `F4` is a name for the group defined here. It is not
the compact real group `AtlasOfSpheres.F4` of `ExceptionalGroups.lean`.

## Generality

Every commutative ring, `2` and `3` invertible or not.

## References

None was read for this file. The split Albert algebra is TauCeti's `AlbertAlgebra/Basic.lean`.
-/

universe u

namespace AtlasOfSpheres.OP2

open TauCeti Matrix

section Sharp

variable {R : Type*} [CommRing R]

/-- *The adjoint* `x ↦ x^♯` of the split Albert algebra, a quadratic map over every ring. -/
def sharp (A : AlbertAlgebra R) : AlbertAlgebra R :=
  ⟨fun i ↦ A.diag (i + 1) * A.diag (i + 2) - Octonion.norm (A.offDiag i),
    fun i ↦ Octonion.conj (A.offDiag (i + 1) * A.offDiag (i + 2)) - A.diag i • A.offDiag i⟩

/-- The sum of the diagonal. -/
def diagSum (A : AlbertAlgebra R) : R := A.diag 0 + A.diag 1 + A.diag 2

/-- Rank one and trace one: the trace is one and the adjoint vanishes. -/
lemma isRankOne_iff_sharp (A : AlbertAlgebra R) : IsRankOne A ↔ diagSum A = 1 ∧ sharp A = 0 := by
  constructor
  · intro h
    exact ⟨h.trace, AlbertAlgebra.ext (funext fun i ↦ sub_eq_zero.2 (h.diag i))
      (funext fun i ↦ sub_eq_zero.2 (h.off i))⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, fun i ↦ sub_eq_zero.1 (congrFun (congrArg AlbertAlgebra.diag h') i),
      fun i ↦ sub_eq_zero.1 (congrFun (congrArg AlbertAlgebra.offDiag h') i)⟩

/-- The polarization of the adjoint. -/
def cross (x y : AlbertAlgebra R) : AlbertAlgebra R := sharp (x + y) - sharp x - sharp y

/-- The bilinear form of the norm of the octonions. -/
def normB (x y : Octonion R) : R := x.a * y.b + y.a * x.b - x.v ⬝ᵥ y.w - y.v ⬝ᵥ x.w

lemma norm_add' (x y : Octonion R) :
    Octonion.norm (x + y) = Octonion.norm x + Octonion.norm y + normB x y := by
  simp only [Octonion.norm_def, normB, Octonion.add_a, Octonion.add_b, Octonion.add_v,
    Octonion.add_w, add_dotProduct, dotProduct_add]
  ring

lemma cross_diag (x y : AlbertAlgebra R) (i : Fin 3) : (cross x y).diag i =
    x.diag (i + 1) * y.diag (i + 2) + y.diag (i + 1) * x.diag (i + 2) -
      normB (x.offDiag i) (y.offDiag i) := by
  change (x.diag (i + 1) + y.diag (i + 1)) * (x.diag (i + 2) + y.diag (i + 2)) -
    Octonion.norm (x.offDiag i + y.offDiag i) - (_ - _) - (_ - _) = _
  rw [norm_add']
  ring

lemma cross_offDiag (x y : AlbertAlgebra R) (i : Fin 3) : (cross x y).offDiag i =
    Octonion.conj (x.offDiag (i + 1) * y.offDiag (i + 2)) +
      Octonion.conj (y.offDiag (i + 1) * x.offDiag (i + 2)) - x.diag i • y.offDiag i -
        y.diag i • x.offDiag i := by
  change Octonion.conj ((x.offDiag (i + 1) + y.offDiag (i + 1)) *
    (x.offDiag (i + 2) + y.offDiag (i + 2))) - (x.diag i + y.diag i) • (x.offDiag i + y.offDiag i) -
      (_ - _) - (_ - _) = _
  simp only [add_mul, mul_add, map_add, add_smul, smul_add]
  abel

lemma cross_comm (x y : AlbertAlgebra R) : cross x y = cross y x := by
  rw [cross, cross, add_comm x y]
  abel

lemma normB_add (x y z : Octonion R) : normB (x + y) z = normB x z + normB y z := by
  simp only [normB, Octonion.add_a, Octonion.add_b, Octonion.add_v, Octonion.add_w,
    add_dotProduct, dotProduct_add]
  ring

lemma normB_smul (r : R) (x z : Octonion R) : normB (r • x) z = r * normB x z := by
  simp only [normB, Octonion.smul_a, Octonion.smul_b, Octonion.smul_v, Octonion.smul_w,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

lemma cross_add (x y z : AlbertAlgebra R) : cross (x + y) z = cross x z + cross y z := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · change _ = (cross x z).diag i + (cross y z).diag i
    simp only [cross_diag]
    change (x.diag _ + y.diag _) * _ + _ * (x.diag _ + y.diag _) -
      normB (x.offDiag i + y.offDiag i) _ = _
    rw [normB_add]
    ring
  · change _ = (cross x z).offDiag i + (cross y z).offDiag i
    simp only [cross_offDiag]
    change Octonion.conj ((x.offDiag _ + y.offDiag _) * _) +
      Octonion.conj (_ * (x.offDiag _ + y.offDiag _)) - (x.diag i + y.diag i) • _ -
        _ • (x.offDiag i + y.offDiag i) = _
    simp only [add_mul, mul_add, map_add, add_smul, smul_add]
    abel

lemma cross_smul (r : R) (x z : AlbertAlgebra R) : cross (r • x) z = r • cross x z := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · change _ = r * (cross x z).diag i
    simp only [cross_diag]
    change (r * x.diag _) * _ + _ * (r * x.diag _) - normB (r • x.offDiag i) _ = _
    rw [normB_smul]
    ring
  · change _ = r • (cross x z).offDiag i
    simp only [cross_offDiag]
    change Octonion.conj ((r • x.offDiag _) * _) + Octonion.conj (_ * (r • x.offDiag _)) -
      (r * x.diag i) • _ - _ • (r • x.offDiag i) = _
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_add, smul_sub, mul_smul]
    rw [smul_comm (z.diag i) r]

lemma sharp_add (x y : AlbertAlgebra R) : sharp (x + y) = sharp x + sharp y + cross x y := by
  rw [cross]
  abel

lemma sharp_smul (r : R) (x : AlbertAlgebra R) : sharp (r • x) = (r * r) • sharp x := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · change (r * x.diag _) * (r * x.diag _) - Octonion.norm (r • x.offDiag i) =
      (r * r) * (x.diag _ * x.diag _ - Octonion.norm (x.offDiag i))
    rw [Octonion.norm_smul]
    ring
  · change Octonion.conj ((r • x.offDiag _) * (r • x.offDiag _)) -
        (r * x.diag i) • (r • x.offDiag i) =
      (r * r) • (Octonion.conj (x.offDiag _ * x.offDiag _) - x.diag i • x.offDiag i)
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_sub, smul_smul]
    congr 2
    ring

/-- The trace is determined by the unit and the adjoint. -/
lemma cross_one (x : AlbertAlgebra R) : cross x 1 = diagSum x • 1 - x := by
  have n (z : Octonion R) : normB z 0 = 0 := by simp [normB]
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · rw [cross_diag]
    change x.diag _ * 1 + 1 * x.diag _ - normB _ 0 = diagSum x * 1 - x.diag i
    rw [n, diagSum]
    fin_cases i
    · change x.diag 1 * 1 + 1 * x.diag 2 - 0 = _ * 1 - x.diag 0
      ring
    · change x.diag 2 * 1 + 1 * x.diag 0 - 0 = _ * 1 - x.diag 1
      ring
    · change x.diag 0 * 1 + 1 * x.diag 1 - 0 = _ * 1 - x.diag 2
      ring
  · rw [cross_offDiag]
    change Octonion.conj (_ * 0) + Octonion.conj (0 * _) - x.diag i • 0 - (1 : R) • x.offDiag i =
      diagSum x • 0 - x.offDiag i
    simp

/-! ## The group -/

variable (R) in
/-- *The automorphisms of the split Albert algebra*: the linear bijections that preserve the unit
and the adjoint. -/
def F4 : Subgroup (AlbertAlgebra R ≃ₗ[R] AlbertAlgebra R) where
  carrier := {g | g 1 = 1 ∧ ∀ x, g (sharp x) = sharp (g x)}
  one_mem' := ⟨rfl, fun _ ↦ rfl⟩
  mul_mem' {g _} hg hh := ⟨(congrArg g hh.1).trans hg.1, fun x ↦
    (congrArg g (hh.2 x)).trans (hg.2 _)⟩
  inv_mem' {g} hg := ⟨g.injective ((g.apply_symm_apply 1).trans hg.1.symm), fun x ↦
    g.injective ((g.apply_symm_apply _).trans
      ((congrArg sharp (g.apply_symm_apply x)).symm.trans (hg.2 _).symm))⟩

variable {g : AlbertAlgebra R ≃ₗ[R] AlbertAlgebra R}

lemma F4.map_cross (hg : g ∈ F4 R) (x y : AlbertAlgebra R) : g (cross x y) = cross (g x) (g y) := by
  rw [cross, cross, map_sub, map_sub, hg.2, hg.2, hg.2, map_add]

lemma F4.diagSum_eq (hg : g ∈ F4 R) (x : AlbertAlgebra R) : diagSum (g x) = diagSum x := by
  have h := F4.map_cross hg x 1
  rw [hg.1, cross_one, cross_one, map_sub, map_smul, hg.1] at h
  have k : diagSum x • (1 : AlbertAlgebra R) = diagSum (g x) • 1 := sub_left_injective h
  have k' : diagSum x * 1 = diagSum (g x) * 1 := congrFun (congrArg AlbertAlgebra.diag k) 0
  rw [mul_one, mul_one] at k'
  exact k'.symm

/-- The automorphisms act on the plane. -/
lemma F4.isRankOne (hg : g ∈ F4 R) {A : AlbertAlgebra R} (h : IsRankOne A) : IsRankOne (g A) := by
  rw [isRankOne_iff_sharp] at h ⊢
  exact ⟨(F4.diagSum_eq hg A).trans h.1, by rw [← hg.2, h.2, map_zero]⟩

end Sharp

/-! ## Base change -/

section BaseChange

variable {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)

lemma map_sharp (A : AlbertAlgebra R) : OP2.map f (sharp A) = sharp (OP2.map f A) := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · change f (_ * _ - Octonion.norm _) = f _ * f _ - Octonion.norm (Octonion.map f _)
    rw [norm_map, map_sub, map_mul]
  · change Octonion.map f (Octonion.conj _ - _ • _) =
      Octonion.conj (Octonion.map f _ * Octonion.map f _) - f _ • Octonion.map f _
    rw [map_sub, ← map_mul, conj_map]
    exact congrArg _ (Octonion.map_smul f _ _)

lemma map_one' : OP2.map f (1 : AlbertAlgebra R) = 1 :=
  AlbertAlgebra.ext (funext fun _ ↦ map_one f) (funext fun _ ↦ map_zero (Octonion.map f))

/-- Base change along `f`, a semilinear map. -/
def mapL : AlbertAlgebra R →ₛₗ[f] AlbertAlgebra T where
  toFun := OP2.map f
  map_add' _ _ := AlbertAlgebra.ext (funext fun _ ↦ map_add f _ _)
    (funext fun _ ↦ map_add (Octonion.map f) _ _)
  map_smul' _ _ := AlbertAlgebra.ext (funext fun _ ↦ map_mul f _ _)
    (funext fun _ ↦ Octonion.map_smul f _ _)

lemma mapL_apply (x : AlbertAlgebra R) : mapL f x = OP2.map f x := rfl

lemma map_cross' (x y : AlbertAlgebra R) :
    OP2.map f (cross x y) = cross (OP2.map f x) (OP2.map f y) := by
  have h : OP2.map f (sharp (x + y) - sharp x - sharp y) =
      OP2.map f (sharp (x + y)) - OP2.map f (sharp x) - OP2.map f (sharp y) :=
    (map_sub (mapL f) _ _).trans (congrArg (· - _) (map_sub (mapL f) _ _))
  have k : OP2.map f (x + y) = OP2.map f x + OP2.map f y := map_add (mapL f) _ _
  rw [cross, h, map_sharp, map_sharp, map_sharp, k, cross]

/-- The coordinates of an octonion. -/
def octCrd (x : Octonion R) : Fin 8 → R :=
  ![x.a, x.b, x.v 0, x.v 1, x.v 2, x.w 0, x.w 1, x.w 2]

/-- The octonion with given coordinates. -/
def ofCrd (c : Fin 8 → R) : Octonion R := ⟨c 0, c 1, ![c 2, c 3, c 4], ![c 5, c 6, c 7]⟩

variable (R) in
/-- The 27 coordinates of the Albert algebra. -/
def crdEquiv : AlbertAlgebra R ≃ₗ[R] (Fin 3 ⊕ Fin 3 × Fin 8 → R) where
  toFun A := Sum.elim A.diag fun p ↦ octCrd (A.offDiag p.1) p.2
  invFun c := ⟨fun i ↦ c (.inl i), fun i ↦ ofCrd fun j ↦ c (.inr (i, j))⟩
  map_add' x y := by
    funext i
    rcases i with i | ⟨i, j⟩
    · rfl
    · fin_cases j <;> rfl
  map_smul' r x := by
    funext i
    rcases i with i | ⟨i, j⟩
    · rfl
    · fin_cases j <;> rfl
  left_inv A := AlbertAlgebra.ext rfl (funext fun i ↦ Octonion.ext rfl rfl
    (funext fun j ↦ by fin_cases j <;> rfl) (funext fun j ↦ by fin_cases j <;> rfl))
  right_inv c := by
    funext i
    rcases i with i | ⟨i, j⟩
    · rfl
    · fin_cases j <;> rfl

lemma crdEquiv_map (A : AlbertAlgebra R) (i) :
    crdEquiv T (OP2.map f A) i = f (crdEquiv R A i) := by
  rcases i with i | ⟨i, j⟩
  · rfl
  · fin_cases j <;> rfl

variable (R) in
/-- The basis of the coordinates. -/
noncomputable def bas : Module.Basis (Fin 3 ⊕ Fin 3 × Fin 8) R (AlbertAlgebra R) :=
  .ofEquivFun (crdEquiv R)

lemma map_bas (i) : OP2.map f (bas R i) = bas T i := by
  refine (crdEquiv T).injective (funext fun j ↦ ?_)
  rw [crdEquiv_map, bas, bas, Module.Basis.coe_ofEquivFun, Module.Basis.coe_ofEquivFun,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, Pi.single_apply, Pi.single_apply]
  split_ifs
  · exact map_one f
  · exact map_zero f

/-- The base change of a linear map. -/
noncomputable def baseMap (g : AlbertAlgebra R →ₗ[R] AlbertAlgebra R) :
    AlbertAlgebra T →ₗ[T] AlbertAlgebra T :=
  (bas T).constr T fun i ↦ OP2.map f (g (bas R i))

lemma baseMap_map (g : AlbertAlgebra R →ₗ[R] AlbertAlgebra R) (x : AlbertAlgebra R) :
    baseMap f g (OP2.map f x) = OP2.map f (g x) := by
  have h : (baseMap f g).comp (mapL f) = (mapL f).comp g := (bas R).ext fun i ↦ by
    change baseMap f g (OP2.map f (bas R i)) = OP2.map f (g (bas R i))
    rw [map_bas, baseMap, Module.Basis.constr_basis]
  exact LinearMap.congr_fun h x

/-- Linear maps that agree on the elements defined over `R` are equal. -/
lemma linearMap_ext {M : Type*} [AddCommGroup M] [Module T M] {g h : AlbertAlgebra T →ₗ[T] M}
    (e : ∀ x : AlbertAlgebra R, g (OP2.map f x) = h (OP2.map f x)) : g = h :=
  (bas T).ext fun i ↦ by rw [← map_bas f, e]

/-- An additive property that is stable under scalars and holds for the elements defined over `R`
holds for all. -/
lemma induction_map {p : AlbertAlgebra T → Prop} (h : ∀ x : AlbertAlgebra R, p (OP2.map f x))
    (ha : ∀ x y, p x → p y → p (x + y)) (hs : ∀ (r : T) x, p x → p (r • x)) (y) : p y := by
  have z : p 0 := by
    have := hs 0 _ (h 0)
    rwa [zero_smul] at this
  rw [← (bas T).sum_repr y]
  exact Finset.sum_induction _ p ha z fun i _ ↦ hs _ _ (map_bas f i ▸ h _)

lemma baseMap_sharp {g : AlbertAlgebra R →ₗ[R] AlbertAlgebra R}
    (hg : ∀ x, g (sharp x) = sharp (g x)) (y : AlbertAlgebra T) :
    baseMap f g (sharp y) = sharp (baseMap f g y) := by
  let G := baseMap f g
  have c₀ (x x' : AlbertAlgebra R) : G (cross (OP2.map f x) (OP2.map f x')) =
      cross (G (OP2.map f x)) (G (OP2.map f x')) := by
    rw [← map_cross', baseMap_map, baseMap_map, baseMap_map, ← map_cross', cross, cross, map_sub,
      map_sub, hg, hg, hg, map_add]
  have c₁ (x : AlbertAlgebra R) (z) :
      G (cross z (OP2.map f x)) = cross (G z) (G (OP2.map f x)) := by
    refine induction_map f (p := fun z ↦ G (cross z (OP2.map f x)) = cross (G z) (G (OP2.map f x)))
      (fun x' ↦ c₀ x' x) (fun a b ha hb ↦ ?_) (fun r a ha ↦ ?_) z
    · rw [cross_add, map_add, ha, hb, map_add, cross_add]
    · rw [cross_smul, map_smul, ha, map_smul, cross_smul]
  have c₂ (w z) : G (cross w z) = cross (G w) (G z) := by
    refine induction_map f (p := fun w ↦ G (cross w z) = cross (G w) (G z))
      (fun x ↦ ?_) (fun a b ha hb ↦ ?_) (fun r a ha ↦ ?_) w
    · rw [cross_comm, c₁, cross_comm]
    · rw [cross_add, map_add, ha, hb, map_add, cross_add]
    · rw [cross_smul, map_smul, ha, map_smul, cross_smul]
  refine induction_map f (p := fun y ↦ G (sharp y) = sharp (G y)) (fun x ↦ ?_)
    (fun a b ha hb ↦ ?_) (fun r a ha ↦ ?_) y
  · rw [← map_sharp, baseMap_map, baseMap_map, hg, map_sharp]
  · rw [sharp_add, map_add, map_add, ha, hb, c₂, map_add, sharp_add]
  · rw [sharp_smul, map_smul, ha, map_smul, sharp_smul]

/-- An automorphism from a linear map and its inverse. -/
def F4.mk' (g h : AlbertAlgebra R →ₗ[R] AlbertAlgebra R) (gh : ∀ x, g (h x) = x)
    (hg : ∀ x, h (g x) = x) (h1 : g 1 = 1) (hs : ∀ x, g (sharp x) = sharp (g x)) : F4 R :=
  ⟨{ g with invFun := h, left_inv := hg, right_inv := gh }, h1, hs⟩

lemma baseMap_comp (g h : AlbertAlgebra R →ₗ[R] AlbertAlgebra R) (gh : ∀ x, g (h x) = x) (y) :
    baseMap f g (baseMap f h y) = y := by
  have : (baseMap f g).comp (baseMap f h) = LinearMap.id := linearMap_ext f fun x ↦ by
    change baseMap f g (baseMap f h _) = _
    rw [baseMap_map, baseMap_map, gh]
    rfl
  exact LinearMap.congr_fun this y

/-- Automorphisms that agree on the elements defined over `R` are equal. -/
lemma F4.ext_map {g h : F4 T} (e : ∀ x : AlbertAlgebra R, g.1 (OP2.map f x) = h.1 (OP2.map f x)) :
    g = h :=
  Subtype.ext (LinearEquiv.toLinearMap_injective (linearMap_ext f e))

/-- The base change of an automorphism. -/
noncomputable def F4.mapFun (g : F4 R) : F4 T :=
  F4.mk' (baseMap f g.1.toLinearMap) (baseMap f g.1.symm.toLinearMap)
    (baseMap_comp f _ _ g.1.apply_symm_apply) (baseMap_comp f _ _ g.1.symm_apply_apply)
    (by
      rw [← map_one' f, baseMap_map]
      exact congrArg _ g.2.1)
    (baseMap_sharp f g.2.2)

lemma F4.mapFun_apply (g : F4 R) (x : AlbertAlgebra R) :
    (F4.mapFun f g).1 (OP2.map f x) = OP2.map f (g.1 x) := baseMap_map f g.1.toLinearMap x

lemma F4.mul_apply (g h : F4 R) (x : AlbertAlgebra R) : (g * h).1 x = g.1 (h.1 x) := rfl

lemma F4.one_apply (x : AlbertAlgebra R) : (1 : F4 R).1 x = x := rfl

/-- *Base change of automorphisms.* -/
noncomputable def F4.map : F4 R →* F4 T where
  toFun := F4.mapFun f
  map_one' := F4.ext_map f fun x ↦ by rw [F4.mapFun_apply, F4.one_apply, F4.one_apply]
  map_mul' g h := F4.ext_map f fun x ↦ by
    rw [F4.mapFun_apply, F4.mul_apply, F4.mul_apply, F4.mapFun_apply, F4.mapFun_apply]

lemma F4.map_apply (g : F4 R) (x : AlbertAlgebra R) :
    (F4.map f g).1 (OP2.map f x) = OP2.map f (g.1 x) := F4.mapFun_apply f g x

/-- The base change is the only automorphism that agrees with the given one. -/
lemma F4.eq_map {g : F4 R} {h : F4 T}
    (e : ∀ x, h.1 (OP2.map f x) = OP2.map f (g.1 x)) : h = F4.map f g :=
  F4.ext_map f fun x ↦ (e x).trans (F4.map_apply f g x).symm

lemma F4.map_id (g : F4 R) : F4.map (RingHom.id R) g = g :=
  (F4.eq_map _ fun _ ↦ rfl).symm

lemma F4.map_map {U : Type*} [CommRing U] (k : T →+* U) (g : F4 R) :
    F4.map k (F4.map f g) = F4.map (k.comp f) g :=
  F4.eq_map _ fun x ↦ (F4.map_apply k _ (OP2.map f x)).trans
    (congrArg (OP2.map k) (F4.map_apply f g x))

end BaseChange

end AtlasOfSpheres.OP2
