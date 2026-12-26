module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.HigherHomotopy
public import TauCeti.AlgebraicTopology.StableHomotopy.StableStem
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Sphere2

/-!
# The classical spheres of the atlas, on TauCeti

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data.
The atlas's classical objects are real definitions here, taken from
mathlib and from TauCeti (`github.com/TauCetiProject/TauCeti`, pinned in `lakefile.toml`; SPEC
§5.4):

* `Sphere n`: the unit sphere `Sⁿ ⊆ ℝⁿ⁺¹`, based at TauCeti's north pole `e_last`;
* `SpherePi n i`: mathlib's homotopy group `πᵢ(Sⁿ)` at that base point;
* `StableStem k`: TauCeti's stable stem `π^s_k = colim_j πₖ₊ⱼ₊₂(Sʲ⁺²)` along its suspension
  homomorphisms for `k ≥ 0`, and the colimit of the same kind, `negStableStem`, for `k < 0` (its
  vanishing is the theorem `stableStem_subsingleton_of_neg`, not a definition);
* `stabClassical n i k`: the stabilization `πᵢ(Sⁿ) → π^s_{i-n}`, the colimit inclusion (after one
  suspension for `n = 1` and for `i = 1`), and `0` where it is not that map.

The base point is TauCeti's so that its suspension homomorphisms and stable stems apply without a
change of base point; `sphereMove` moves base points where a TauCeti result is stated elsewhere.

TauCeti declarations used (keep this list current when the pin moves; a renamed one breaks the
build here, never silently):
`TauCeti.sphereNorthPole`, `TauCeti.stableStem`, `TauCeti.stableStem.ι`,
`TauCeti.sphereSuspensionHom`, `TauCeti.subsingleton_homotopyGroup_sphere_of_lt`,
`TauCeti.homotopyGroupSphereAddEquiv`, `TauCeti.EuclideanSpace.subsingleton_homotopyGroup_sphere`,
`TauCeti.EuclideanSpace.sphereHomeomorphCircle`, `Circle.fundamentalGroupMulEquiv`,
`TauCeti.sphereHomeomorphOfFinrankEq`, `TauCeti.hopfSphere2`,
`TauCeti.hopfSphere2HomotopyGroupMulEquiv`,
`TauCeti.nonempty_addEquiv_int_homotopyGroup_three_sphere2`, `HomotopyGroup.homeomorphMulEquivOfEq`.
-/

@[expose] public section

namespace AtlasOfSpheres

open Metric Module

/-! ## Spheres and their homotopy groups -/

/-- The unit sphere `Sⁿ ⊆ ℝⁿ⁺¹` (mathlib). -/
abbrev Sphere (n : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The base point of `Sⁿ`: TauCeti's north pole, the last basis vector `e_n`. -/
noncomputable abbrev Sphere.pt (n : ℕ) : Sphere n := TauCeti.sphereNorthPole n

/-- `πᵢ(Sⁿ)`, mathlib's homotopy group at the base point (a group for `i ≥ 1`). -/
abbrev SpherePi (n i : ℕ) : Type := HomotopyGroup.Pi i (Sphere n) (Sphere.pt n)

/-! ## The stable stems -/

/-- The sequence `πⱼ₊₂(Sᵐ⁺³⁺ʲ) → πⱼ₊₃(Sᵐ⁺⁴⁺ʲ) → ⋯` of suspension homomorphisms, for the stem
`k = -(m + 1)`: TauCeti's `stableStemSequence`, shifted to negative stems (TauCeti defines `k ≥ 0`
only). It starts in degree 2, so that every term is abelian; omitting finitely many terms does not
change the colimit. -/
noncomputable def negStableStemSequence (m : ℕ) : CategoryTheory.Functor ℕ AddCommGrpCat.{0} :=
  CategoryTheory.Functor.ofSequence
    (X := fun j ↦ AddCommGrpCat.of (Additive (SpherePi (m + 3 + j) (j + 2))))
    fun j ↦
      haveI : NeZero (m + 3 + j) := ⟨by omega⟩
      AddCommGrpCat.ofHom (TauCeti.sphereSuspensionHom (m + 3 + j) (j + 1)).toAdditive

/-- The stable stem `π^s_k` for `k = -(m + 1) < 0`: the colimit of `negStableStemSequence m`, built
like TauCeti's stable stems. Its vanishing is a theorem (`stableStem_subsingleton_of_neg`), from the
connectivity of spheres, not part of the definition. -/
noncomputable def negStableStem (m : ℕ) : AddCommGrpCat.{0} :=
  CategoryTheory.Limits.colimit (negStableStemSequence m)

/-- The colimit inclusion `πⱼ₊₂(Sᵐ⁺³⁺ʲ) → π^s_{-(m+1)}`. -/
noncomputable def negStableStem.ι (m j : ℕ) : (negStableStemSequence m).obj j ⟶ negStableStem m :=
  CategoryTheory.Limits.colimit.ι (negStableStemSequence m) j

/-- The stable stem `π^s_k`, for every integer `k`: the colimit in `AddCommGrpCat` of the groups
`πₖ₊ₙ(Sⁿ)` under suspension. For `k ≥ 0` it is TauCeti's `stableStem k`, for `k < 0` the colimit
`negStableStem` of the same kind. -/
def StableStem : ℤ → Type
  | .ofNat k => TauCeti.stableStem k
  | .negSucc m => negStableStem m

noncomputable instance : (k : ℤ) → AddCommGroup (StableStem k)
  | .ofNat k => inferInstanceAs (AddCommGroup (TauCeti.stableStem k))
  | .negSucc m => inferInstanceAs (AddCommGroup (negStableStem m))

/-- `πᵢ(Sⁿ)` along an equality of degrees. -/
noncomputable def SpherePi.castHom {n i i' : ℕ} [NeZero i] [NeZero i'] (h : i = i') :
    Additive (SpherePi n i) →+ Additive (SpherePi n i') := by
  subst h; exact AddMonoidHom.id _

/-- `πᵢ(Sⁿ)` along equalities of dimension and degree. -/
noncomputable def SpherePi.castHom₂ {n n' i i' : ℕ} [NeZero i] [NeZero i'] (hn : n = n')
    (hi : i = i') : Additive (SpherePi n i) →+ Additive (SpherePi n' i') := by
  subst hn hi; exact AddMonoidHom.id _

/-- `π^s_k` along an equality of stems. -/
noncomputable def StableStem.castHom {k k' : ℤ} (h : k = k') : StableStem k →+ StableStem k' := by
  subst h; exact AddMonoidHom.id _

/-- The colimit inclusion `πₖ₊ⱼ₊₂(Sʲ⁺²) → π^s_k` (TauCeti's `stableStem.ι`). -/
noncomputable def stableStemι (k j : ℕ) :
    Additive (SpherePi (j + 2) (k + j + 2)) →+ StableStem (k : ℤ) :=
  (TauCeti.stableStem.ι k j).hom

/-- The stable stem as a cocone over its sequence, with TauCeti's structure maps `stableStem.ι` as
legs. TauCeti does not expose that `stableStem.ι` is the colimit inclusion; this cocone and
`isColimitStableStemCocone` give the colimit property from its stated universal property. -/
noncomputable def stableStemCocone (k : ℕ) :
    CategoryTheory.Limits.Cocone (TauCeti.stableStemSequence k) where
  pt := TauCeti.stableStem k
  ι := CategoryTheory.NatTrans.ofSequence
    (G := (CategoryTheory.Functor.const ℕ).obj (TauCeti.stableStem k))
    (TauCeti.stableStem.ι k) fun j ↦ by
      rw [CategoryTheory.Functor.const_obj_map, TauCeti.stableStemSequence_map_succ]
      exact (TauCeti.stableStem.sphereSuspensionHom_comp_ι k j).trans
        (CategoryTheory.Category.comp_id _).symm

/-- `stableStemCocone` is a colimit cocone, by TauCeti's universal property of the stable stem
(`stableStem.desc`, `stableStem.ι_desc`, `stableStem.hom_ext`). -/
noncomputable def isColimitStableStemCocone (k : ℕ) :
    CategoryTheory.Limits.IsColimit (stableStemCocone k) where
  desc s := TauCeti.stableStem.desc k (fun j ↦ s.ι.app j) fun _ ↦ s.w _
  fac _ j := TauCeti.stableStem.ι_desc k _ _ j
  uniq _ _ hm := TauCeti.stableStem.hom_ext k fun j ↦
    (hm j).trans (TauCeti.stableStem.ι_desc k _ _ j).symm

/-- The colimit inclusion `πᵢ(Sⁿ) → π^s_{i-n}` for `2 ≤ i < n`. -/
noncomputable def negStableStemι (n i : ℕ) [NeZero i] (h : 2 ≤ i ∧ i < n) :
    Additive (SpherePi n i) →+ StableStem ((i : ℤ) - n) :=
  (StableStem.castHom (k := Int.negSucc (n - i - 1)) (k' := (i : ℤ) - n)
    (by rw [Int.negSucc_eq]; omega)).comp
    ((negStableStem.ι (n - i - 1) (i - 2)).hom.comp
      (SpherePi.castHom₂ (n' := n - i - 1 + 3 + (i - 2)) (i' := i - 2 + 2) (by omega) (by omega)))

/-- The stabilization `πᵢ(Sⁿ) → π^s_k` for `k = i - n`: for `n ≥ 2` the colimit inclusion, into
TauCeti's stable stem for `i ≥ n` and into `negStableStem` for `2 ≤ i < n`; for `i = 1 < n` and for
`n = 1`, one suspension (`π₁(Sⁿ) → π₂(Sⁿ⁺¹)`, `πᵢ(S¹) → πᵢ₊₁(S²)`) followed by it. It is `0` where
`k ≠ i - n`, where it is not a stabilization, and for `n = 0`, which no statement uses. This is the
map of the atlas map `stab_classical`. -/
noncomputable def stabClassical : (n i : ℕ) → [NeZero i] → (k : ℤ) →
    Additive (SpherePi n i) →+ StableStem k
  | 0, _, _, _ => 0
  | 1, i, _, k =>
    if hk : k = (i : ℤ) - 1 then
      (StableStem.castHom (k := ((i - 1 : ℕ) : ℤ)) (k' := k)
        (by have := NeZero.ne i; omega)).comp ((stableStemι (i - 1) 0).comp
        ((TauCeti.sphereSuspensionHom 1 (i - 1)).toAdditive.comp
          (SpherePi.castHom (n := 1) (by have := NeZero.ne i; omega))))
    else 0
  | j + 2, i, _, k =>
    if h : j + 2 ≤ i ∧ k = (i : ℤ) - (j + 2 : ℕ) then
      (StableStem.castHom (k := ((i - (j + 2) : ℕ) : ℤ)) (k' := k) (by omega)).comp
        ((stableStemι (i - (j + 2)) j).comp
        (SpherePi.castHom (n := j + 2) (by omega)))
    else if h2 : 2 ≤ i ∧ i < j + 2 ∧ k = (i : ℤ) - (j + 2 : ℕ) then
      (StableStem.castHom (k := (i : ℤ) - (j + 2 : ℕ)) (k' := k) h2.2.2.symm).comp
        (negStableStemι (j + 2) i ⟨h2.1, h2.2.1⟩)
    else if h1 : i = 1 ∧ k = (1 : ℤ) - (j + 2 : ℕ) then
      (StableStem.castHom (k := Int.negSucc j) (k' := k)
        (by rw [Int.negSucc_eq]; omega)).comp
        ((negStableStem.ι j 0).hom.comp
        ((SpherePi.castHom₂ (n := j + 2 + 1) (n' := j + 3 + 0) (i := 2) (i' := 0 + 2) rfl rfl).comp
        ((TauCeti.sphereSuspensionHom (j + 2) 0).toAdditive.comp
          (SpherePi.castHom (n := j + 2) (i := i) (i' := 1) h1.1))))
    else 0

/-! ## Helpers for proofs -/

/-- A subsingleton additive group is `Unit`. -/
def addEquivUnitOfSubsingleton (A : Type*) [AddGroup A] [Subsingleton A] : A ≃+ Unit where
  toFun _ := ()
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := rfl
  map_add' _ _ := rfl

section Move

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A linear isometry equivalence restricts to a homeomorphism of the unit sphere. -/
noncomputable def sphereHomeomorphOfLinearIsometryEquiv (L : E ≃ₗᵢ[ℝ] E) :
    sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
  L.toHomeomorph.subtype fun x ↦ by simp

/-- The reflection in the hyperplane orthogonal to `x - y` moves `x` to `y` on the unit sphere:
spheres are homogeneous, so the base point of `πᵢ(Sⁿ)` can be moved by a homeomorphism. -/
noncomputable def sphereMove (x y : sphere (0 : E) 1) :
    sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
  sphereHomeomorphOfLinearIsometryEquiv (Submodule.reflection (ℝ ∙ ((x : E) - (y : E)))ᗮ)

/-- `sphereMove x y` sends $`x` to $`y`. -/
theorem sphereMove_apply (x y : sphere (0 : E) 1) :
    sphereMove x y x = y := by
  apply Subtype.ext
  change Submodule.reflection (ℝ ∙ ((x : E) - (y : E)))ᗮ (x : E) = (y : E)
  have hx : ‖(x : E)‖ = 1 := by simp
  have hy : ‖(y : E)‖ = 1 := by simp
  exact Submodule.reflection_sub (hx.trans hy.symm)

end Move

/-- The real dimension of `ℂ²` is that of `ℝ⁴`: the unit sphere of `ℂ²` is `S³`. -/
theorem finrank_complexTwo :
    finrank ℝ (EuclideanSpace ℂ (Fin 2)) = finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin 2)), Complex.finrank_real_complex]
  simp

/-- The unit sphere of `ℂ²` is `S³`. -/
noncomputable def sphereComplexTwoHomeomorph :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ Sphere 3 :=
  TauCeti.sphereHomeomorphOfFinrankEq finrank_complexTwo

/-! ## TauCeti's results, in the atlas's terms

The proofs of the generated statements (in the human-owned regions of the stub files) use these. -/

/-- `πᵢ(Sⁿ) = 0` for `i < n` (TauCeti: cellular approximation). -/
theorem spherePi_unit_of_lt {n i : ℕ} [NeZero i] (h : i < n) :
    Nonempty (Additive (SpherePi n i) ≃+ Unit) := by
  have : Subsingleton (Additive (SpherePi n i)) :=
    TauCeti.subsingleton_homotopyGroup_sphere_of_lt (n := n) (by simp) (by simpa using h) _
  exact ⟨addEquivUnitOfSubsingleton _⟩

/-- `π^s_k = 0` for `k < 0`: every element of the colimit comes from some `πⱼ₊₂(Sᵐ⁺³⁺ʲ)`, which is
`0` (TauCeti: cellular approximation). -/
theorem stableStem_subsingleton_of_neg {k : ℤ} (hk : k < 0) : Subsingleton (StableStem k) := by
  obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hk.le
  cases m with
  | zero => simp at hk
  | succ m =>
    change Subsingleton (negStableStem m)
    have h0 : ∀ z : negStableStem m, z = 0 := by
      intro z
      obtain ⟨j, a, rfl⟩ :=
        CategoryTheory.Limits.Concrete.colimit_exists_rep (negStableStemSequence m) z
      have : Subsingleton (Additive (SpherePi (m + 3 + j) (j + 2))) :=
        TauCeti.subsingleton_homotopyGroup_sphere_of_lt (n := m + 3 + j) (by simp)
          (by simp; omega) _
      have ha : a = 0 := Subsingleton.elim (α := Additive (SpherePi (m + 3 + j) (j + 2))) a 0
      rw [ha]; exact map_zero _
    exact ⟨fun x y => (h0 x).trans (h0 y).symm⟩

/-- `π^s_k ≅ 0` for `k < 0`. -/
theorem stableStem_unit_of_neg {k : ℤ} (hk : k < 0) : Nonempty (StableStem k ≃+ Unit) :=
  have := stableStem_subsingleton_of_neg hk
  ⟨addEquivUnitOfSubsingleton _⟩

/-- `πₙ(Sⁿ) ≅ ℤ` for `n ≥ 2` (TauCeti: the degree). -/
theorem spherePi_self (m : ℕ) : Nonempty (Additive (SpherePi (m + 2) (m + 2)) ≃+ ℤ) :=
  ⟨TauCeti.homotopyGroupSphereAddEquiv (n := m) (EuclideanSpace.basisFun (Fin (m + 3)) ℝ) _⟩

/-- `πᵢ(S¹) = 0` for `i ≥ 2` (TauCeti: the universal cover `ℝ → S¹`). -/
theorem spherePi_one_unit {i : ℕ} [NeZero i] (h : 2 ≤ i) :
    Nonempty (Additive (SpherePi 1 i) ≃+ Unit) := by
  have : Nontrivial (Fin i) := Fin.nontrivial_iff_two_le.2 h
  have : Subsingleton (Additive (SpherePi 1 i)) :=
    TauCeti.EuclideanSpace.subsingleton_homotopyGroup_sphere (N := Fin i) _
  exact ⟨addEquivUnitOfSubsingleton _⟩

/-- `π₁(S¹) ≅ ℤ` (TauCeti: the winding number, on the complex unit circle). -/
theorem spherePi_one_one : Nonempty (Additive (SpherePi 1 1) ≃+ ℤ) :=
  ⟨(MulEquiv.toAdditive
    (((HomotopyGroup.homeomorphMulEquivOfEq TauCeti.EuclideanSpace.sphereHomeomorphCircle rfl).trans
      HomotopyGroup.pi1MulEquivFundamentalGroup).trans
      (Circle.fundamentalGroupMulEquiv _))).trans (AddEquiv.additiveMultiplicative ℤ)⟩

/-- `π₃(S²) ≅ ℤ` (TauCeti: the Hopf map). -/
theorem spherePi_two_three : Nonempty (Additive (SpherePi 2 3) ≃+ ℤ) :=
  TauCeti.nonempty_addEquiv_int_homotopyGroup_three_sphere2 (Sphere.pt 2)

/-- `πᵢ(S²) ≅ πᵢ(S³)` for `i ≥ 3` (TauCeti: the long exact sequence of the Hopf fibration
`S¹ → S³ → S²`), with `S³` the unit sphere of `ℂ²` moved to `Sphere 3`. -/
theorem spherePi_two_addEquiv_three {i : ℕ} [NeZero i] (h : 3 ≤ i) :
    Nonempty (Additive (SpherePi 2 i) ≃+ Additive (SpherePi 3 i)) := by
  let e3 := sphereComplexTwoHomeomorph
  let v := e3.symm (Sphere.pt 3)
  have hN : 3 ≤ Nat.card (Fin i) := by simpa using h
  let hopf := TauCeti.hopfSphere2HomotopyGroupMulEquiv (N := Fin i) hN v
  let toS2 : HomotopyGroup (Fin i) TauCeti.Sphere2 (TauCeti.hopfSphere2 v) ≃* SpherePi 2 i :=
    HomotopyGroup.homeomorphMulEquivOfEq (sphereMove _ (Sphere.pt 2)) (sphereMove_apply _ _)
  let toS3 : HomotopyGroup (Fin i) (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) v ≃* SpherePi 3 i :=
    HomotopyGroup.homeomorphMulEquivOfEq e3 (e3.apply_symm_apply _)
  exact ⟨(toS2.symm.trans (hopf.symm.trans toS3)).toAdditive⟩

end AtlasOfSpheres
