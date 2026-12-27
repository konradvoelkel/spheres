import AtlasOfSpheres.Theory.Equivariant.EquivariantFixedSection

/-!
# The equivariant square, and the splitting of the geometric fixed points

For $`f : S^n \to S^m` the smash product $`f \wedge f` commutes with the exchange of the two
factors, so it is a $`C_2`-map $`S^{n + n\sigma} \to S^{m + m\sigma}` with fixed points $`f`.
Therefore the fixed-point map $`\pi^{C_2}_{s,w} \to \pi_{s-w}` is onto for $`s \geq 2w`, and for
$`s > 2w` it has a section that is a homomorphism.

*Proof.*

1. The rotation $`(x, y) \mapsto ((x - y)/\sqrt 2, (x + y)/\sqrt 2)` turns the exchange on
   $`S^m \wedge S^m` into the action on $`S^{m + m\sigma}` (`swapSmash`). On the diagonal it gives a
   map $`S^m \to S^m` that never meets the antipode, so it is the identity on homotopy groups
   (`map_diagMap`).
2. For a loop $`\beta \in \Omega^b S^m` let $`(v, y) \mapsto \beta(v + y) \wedge \beta(v - y)`,
   with coordinates cut off at the boundary of the cube. This is a continuous map
   $`\Omega^b S^m \to \Omega^b \operatorname{Map}_*(S^{b\sigma}, S^{m + m\sigma})^{C_2}`
   (`squareMap`); at $`y = 0` it is the diagonal.
3. On $`\pi_K` for an index set $`K` this is a map
   $`\pi_{K+b}(S^m) \to \pi^{C_2}_{K+2b,b}(S^{2m,m})`. It is a homomorphism if $`K` is not empty,
   because it is induced by a map of spaces.

## Main results

* `AtlasOfSpheres.swapSmash`, `AtlasOfSpheres.squareMap`: the square of a point and of a loop.
* `AtlasOfSpheres.southHom_squarePi`: the fixed points of the square of $`f` are $`f`.
* `AtlasOfSpheres.surjective_c2FixedPoints_of_two_mul_le`,
  `AtlasOfSpheres.exists_section_c2FixedPoints`: the unstable statements.
* `AtlasOfSpheres.surjective_c2StableFixedPoints`,
  `AtlasOfSpheres.exists_section_c2StableFixedPoints`: the stable ones.

*Generality.* The square is there for all spheres. On the line $`s = 2w` the section is not a
homomorphism in general: the square of a sum has a further term from the transfer.

No source was read for this file. The statements are the atlas map rules `fixed_points_split` and
`fixed_points_onto_2w`.
-/

open MulAction Topology ContinuousMap Set TauCeti
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

open RepSphere

/-! ## The smash product of a sphere with itself -/

section Rot

variable {m n : ℕ} (e : Fin n ≃ Fin m)

/-- The rotation $`(a, b) \mapsto ((a - b)/\sqrt 2, (a + b)/\sqrt 2)` in coordinates. -/
def rotVec (x : PSph (Fin m ⊕ Fin m)) : EuclideanSpace ℝ (Option (Fin n ⊕ Fin m)) :=
  WithLp.toLp 2 fun o ↦ Option.elim o ((x : EuclideanSpace ℝ (Option (Fin m ⊕ Fin m))) none)
    (Sum.elim
      (fun j ↦ ((x : EuclideanSpace ℝ (Option (Fin m ⊕ Fin m))) (some (.inl (e j))) -
        (x : EuclideanSpace ℝ (Option (Fin m ⊕ Fin m))) (some (.inr (e j)))) / √2)
      fun i ↦ ((x : EuclideanSpace ℝ (Option (Fin m ⊕ Fin m))) (some (.inl i)) +
        (x : EuclideanSpace ℝ (Option (Fin m ⊕ Fin m))) (some (.inr i))) / √2)

/-- The rotated vector is on the unit sphere. -/
lemma rotVec_mem (x : PSph (Fin m ⊕ Fin m)) :
    rotVec e x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Option (Fin n ⊕ Fin m))) 1 := by
  apply mem_sphere_of_sum_sq
  refine Eq.trans ?_ (sum_sq_of_mem_sphere x)
  rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_sum_type]
  simp only [rotVec, Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
  rw [Equiv.sum_comp e fun i ↦
      (((x : EuclideanSpace ℝ (Option (Fin m ⊕ Fin m))) (some (.inl i)) -
        (x : EuclideanSpace ℝ (Option (Fin m ⊕ Fin m))) (some (.inr i))) / √2) ^ 2,
    ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_pow, div_pow, Real.sq_sqrt zero_le_two]
  ring

/-- The rotation as a map of spheres. -/
def rotSph : C(PSph (Fin m ⊕ Fin m), PSph (Fin n ⊕ Fin m)) :=
  ⟨fun x ↦ ⟨rotVec e x, rotVec_mem e x⟩, by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun o ↦ ?_)) _
    have hc (o : Option (Fin m ⊕ Fin m)) : Continuous fun x : PSph (Fin m ⊕ Fin m) ↦
        (x : EuclideanSpace ℝ (Option (Fin m ⊕ Fin m))) o := PSph.continuous_coord o
    rcases o with _ | j | i
    · exact hc none
    · exact Continuous.div_const (Continuous.sub (G := ℝ) (hc (some (.inl (e j))))
        (hc (some (.inr (e j))))) _
    · exact Continuous.div_const (Continuous.add (M := ℝ) (hc (some (.inl i)))
        (hc (some (.inr i)))) _⟩

/-- A trivial coordinate of the rotated smash product. -/
lemma rotSph_smash_inr (x y : PSph (Fin m)) (i : Fin m) :
    (rotSph e (PSph.smash _ _ (x, y)) : EuclideanSpace ℝ (Option (Fin n ⊕ Fin m))) (some (.inr i)) =
      (2 * PSph.dep y * (x : EuclideanSpace ℝ (Option (Fin m))) (some i) / PSph.den x y +
        2 * PSph.dep x * (y : EuclideanSpace ℝ (Option (Fin m))) (some i) / PSph.den x y) / √2 :=
  rfl

/-- A sign coordinate of the rotated smash product. -/
lemma rotSph_smash_inl (x y : PSph (Fin m)) (j : Fin n) :
    (rotSph e (PSph.smash _ _ (x, y)) : EuclideanSpace ℝ (Option (Fin n ⊕ Fin m))) (some (.inl j)) =
      (2 * PSph.dep y * (x : EuclideanSpace ℝ (Option (Fin m))) (some (e j)) / PSph.den x y -
        2 * PSph.dep x * (y : EuclideanSpace ℝ (Option (Fin m))) (some (e j)) / PSph.den x y) /
          √2 :=
  rfl

/-- The last coordinate of the rotated smash product. -/
lemma rotSph_smash_none (x y : PSph (Fin m)) :
    (rotSph e (PSph.smash _ _ (x, y)) : EuclideanSpace ℝ (Option (Fin n ⊕ Fin m))) none =
      1 - 2 * PSph.dep x * PSph.dep y / PSph.den x y :=
  rfl

/-- A sphere as a pointed sphere. -/
def sphPSph (m : ℕ) : Sphere m ≃ₜ PSph (Fin m) := sphereCongrIndex finSuccEquivLast

/-- The last coordinate. -/
lemma sphPSph_none (x : Sphere m) :
    (sphPSph m x : EuclideanSpace ℝ (Option (Fin m))) none =
      (x : EuclideanSpace ℝ (Fin (m + 1))) (Fin.last m) :=
  (sphereCongrIndex_apply _ _ _).trans (by simp)

/-- The other coordinates. -/
lemma sphPSph_some (x : Sphere m) (i : Fin m) :
    (sphPSph m x : EuclideanSpace ℝ (Option (Fin m))) (some i) =
      (x : EuclideanSpace ℝ (Fin (m + 1))) i.castSucc :=
  (sphereCongrIndex_apply _ _ _).trans (by simp)

/-- The base point goes to the pole, and only it. -/
lemma sphPSph_eq_pole_iff (x : Sphere m) : sphPSph m x = PSph.pole _ ↔ x = Sphere.pt m := by
  rw [← PSph.dep_eq_zero_iff, PSph.dep, sphPSph_none, sub_eq_zero, eq_comm]
  exact TauCeti.eq_sphereNorthPole_iff.symm

/-- *The smash product* $`(x, y) \mapsto x \wedge y`, $`S^m \times S^m \to S^{m + m\sigma}`,
equivariant for the exchange of $`x` and $`y`. -/
def swapSmash : C(Sphere m × Sphere m, RepSphere m n) :=
  ⟨fun z ↦ (toPSph m n).symm (rotSph e (PSph.smash _ _ (sphPSph m z.1, sphPSph m z.2))), by
    fun_prop⟩

/-- The formula for `swapSmash`. -/
lemma toPSph_swapSmash (x y : Sphere m) :
    toPSph m n (swapSmash e (x, y)) = rotSph e (PSph.smash _ _ (sphPSph m x, sphPSph m y)) :=
  (toPSph m n).apply_symm_apply _

/-- The wedge goes to the base point. -/
lemma swapSmash_eq_pt {x y : Sphere m} (h : x = Sphere.pt m ∨ y = Sphere.pt m) :
    swapSmash e (x, y) = pt m n := by
  apply (toPSph m n).injective
  rw [toPSph_swapSmash, toPSph_pt, (PSph.smash_eq_pole_iff _ _).2
    (h.imp (sphPSph_eq_pole_iff _).2 (sphPSph_eq_pole_iff _).2)]
  refine Subtype.ext (PiLp.ext fun o ↦ ?_)
  rcases o with _ | j | i <;> simp [rotSph, rotVec]

/-- The exchange of the factors is the action of the generator of $`C_2`. -/
lemma swapSmash_swap (x y : Sphere m) :
    swapSmash e (y, x) = (-1 : C₂) • swapSmash e (x, y) := by
  apply (toPSph m n).injective
  rw [toPSph_smul, toPSph_swapSmash, toPSph_swapSmash]
  have hd : PSph.den (sphPSph m y) (sphPSph m x) = PSph.den (sphPSph m x) (sphPSph m y) := by
    unfold PSph.den; ring
  refine Subtype.ext (PiLp.ext fun o ↦ ?_)
  rcases o with _ | j | i
  · rw [PSph.sgn_none, rotSph_smash_none, rotSph_smash_none, hd]; ring
  · rw [PSph.sgn_some, rotSph_smash_inl, rotSph_smash_inl, hd]; simp [repSign]; ring
  · rw [PSph.sgn_some, rotSph_smash_inr, rotSph_smash_inr, hd]; simp [repSign]; ring

/-- The diagonal is fixed. -/
lemma swapSmash_diag_mem (x : Sphere m) :
    swapSmash e (x, x) ∈ fixedPoints C₂ (RepSphere m n) := fun u ↦ by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact one_smul _ _
  · exact (swapSmash_swap e x x).symm

/-- The diagonal, $`S^m \to (S^{m + m\sigma})^{C_2} = S^m`. -/
def diagMap : C(Sphere m, Sphere m) :=
  ⟨fun x ↦ fixedPointsHomeomorph m n ⟨swapSmash e (x, x), swapSmash_diag_mem e x⟩, by fun_prop⟩

/-- The diagonal is based. -/
lemma diagMap_pt : diagMap e (Sphere.pt m) = Sphere.pt m := by
  have h : swapSmash e (Sphere.pt m, Sphere.pt m) = pt m n := swapSmash_eq_pt e (.inl rfl)
  exact (congrArg (fixedPointsHomeomorph m n) (Subtype.ext h)).trans fixedPointsHomeomorph_pt

/-- The coordinates of the diagonal. -/
lemma diagMap_coord (x : Sphere m) (k : Fin (m + 1)) :
    (diagMap e x : EuclideanSpace ℝ (Fin (m + 1))) k =
      (rotSph e (PSph.smash _ _ (sphPSph m x, sphPSph m x)) :
        EuclideanSpace ℝ (Option (Fin n ⊕ Fin m)))
        (repIndex m n (.inr k)) := by
  rw [← toPSph_swapSmash, toPSph_apply, Equiv.symm_apply_apply]
  rfl

/-- The diagonal is nowhere antipodal to the identity. -/
lemma diagMap_ne_neg (x : Sphere m) :
    (diagMap e x : EuclideanSpace ℝ (Fin (m + 1))) ≠ -(x : EuclideanSpace ℝ (Fin (m + 1))) := by
  have hd0 := PSph.dep_nonneg (sphPSph m x)
  have hd : 0 ≤ PSph.den (sphPSph m x) (sphPSph m x) := by
    have := PSph.two_dep_left_le_den (sphPSph m x) (sphPSph m x); linarith
  refine sphere_ne_neg_of_sign (fun i ↦ ?_) ?_
  · have hk : repIndex m n (.inr i.castSucc) = some (.inr i) := by simp [repIndex]
    rw [diagMap_coord, hk, rotSph_smash_inr, sphPSph_some]
    have h2 := mul_self_nonneg ((x : EuclideanSpace ℝ (Fin (m + 1))) i.castSucc)
    have : 0 ≤ PSph.dep (sphPSph m x) / PSph.den (sphPSph m x) (sphPSph m x) / √2 := by positivity
    calc (0 : ℝ) ≤ 4 * (PSph.dep (sphPSph m x) / PSph.den (sphPSph m x) (sphPSph m x) / √2) *
          ((x : EuclideanSpace ℝ (Fin (m + 1))) i.castSucc *
            (x : EuclideanSpace ℝ (Fin (m + 1))) i.castSucc) := by positivity
      _ = _ := by ring
  · change diagMap e x = Sphere.pt m ↔ x = Sphere.pt m
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ diagMap_pt e⟩
    have h1 : swapSmash e (x, x) = pt m n := congrArg Subtype.val
      ((fixedPointsHomeomorph m n).injective (h.trans fixedPointsHomeomorph_pt.symm))
    have h2 := congrArg (fun z ↦ (toPSph m n z : EuclideanSpace ℝ (Option (Fin n ⊕ Fin m))) none) h1
    rw [toPSph_swapSmash, toPSph_pt] at h2
    have h3 : PSph.smash _ _ (sphPSph m x, sphPSph m x) = PSph.pole _ := by
      rw [← PSph.dep_eq_zero_iff, PSph.dep, sub_eq_zero]; exact h2.symm
    exact ((PSph.smash_eq_pole_iff _ _).1 h3).elim (sphPSph_eq_pole_iff x).1
      (sphPSph_eq_pole_iff x).1

/-- *The diagonal is the identity on homotopy groups.* -/
lemma map_diagMap {M : Type} [Finite M] (a : HomotopyGroup M (Sphere m) (Sphere.pt m)) :
    HomotopyGroup.map (diagMap e) (diagMap_pt e) a = a := by
  induction a using Quotient.inductionOn with | h γ => ?_
  refine Quotient.sound ?_
  exact sphere_homotopicRel_of_ne_neg _ _ (fun t ↦ diagMap_ne_neg e (γ t)) _ fun t ht ↦
    ((congrArg (diagMap e) (γ.2 t ht)).trans (diagMap_pt e)).trans (γ.2 t ht).symm

end Rot

/-! ## The square of a loop -/

section Square

variable {m n b : ℕ} (e : Fin n ≃ Fin m)

/-- The coordinates $`v + (2y - 1)`, cut off to the unit cube. -/
def cutAdd : C((I^(Fin b)) × (I^(Fin b)), I^(Fin b)) :=
  ⟨fun z i ↦ projIcc 0 1 zero_le_one ((z.1 i : ℝ) + (2 * (z.2 i : ℝ) - 1)), by
    refine continuous_pi fun i ↦ continuous_projIcc.comp ?_
    fun_prop⟩

/-- The two points are on the boundary, one or the other, if `v` or `y` is. -/
lemma cutAdd_boundary (v y : I^(Fin b))
    (h : v ∈ Cube.boundary (Fin b) ∨ y ∈ Cube.boundary (Fin b)) :
    cutAdd (v, y) ∈ Cube.boundary (Fin b) ∨
      cutAdd (v, fun i ↦ σ (y i)) ∈ Cube.boundary (Fin b) := by
  have h0 (r : ℝ) (hr : r ≤ 0) : projIcc (0 : ℝ) 1 zero_le_one r = 0 := projIcc_of_le_left _ hr
  have h1 (r : ℝ) (hr : 1 ≤ r) : projIcc (0 : ℝ) 1 zero_le_one r = 1 := projIcc_of_right_le _ hr
  have hs (i) : ((σ (y i) : I) : ℝ) = 1 - y i := rfl
  rcases h with ⟨i, hi | hi⟩ | ⟨i, hi | hi⟩
  · rcases le_total (y i : ℝ) (1 / 2) with hy | hy
    · exact .inl ⟨i, .inl (h0 _ (by simp only [hi, Icc.coe_zero]; linarith))⟩
    · exact .inr ⟨i, .inl (h0 _ (by simp only [hs, hi, Icc.coe_zero]; linarith))⟩
  · rcases le_total (y i : ℝ) (1 / 2) with hy | hy
    · exact .inr ⟨i, .inr (h1 _ (by simp only [hs, hi, Icc.coe_one]; linarith))⟩
    · exact .inl ⟨i, .inr (h1 _ (by simp only [hi, Icc.coe_one]; linarith))⟩
  · exact .inl ⟨i, .inl (h0 _ (by simp only [hi, Icc.coe_zero]; linarith [(v i).2.2]))⟩
  · exact .inl ⟨i, .inr (h1 _ (by simp only [hi, Icc.coe_one]; linarith [(v i).2.1]))⟩

/-- $`(\beta, v, y) \mapsto \beta(v + y') \wedge \beta(v - y')` with $`y' = 2y - 1`. -/
def squareFun : C((Ω^ (Fin b) (Sphere m) (Sphere.pt m) × (I^(Fin b))) × (I^(Fin b)),
    RepSphere m n) :=
  ⟨fun z ↦ swapSmash e (z.1.1 (cutAdd (z.1.2, z.2)), z.1.1 (cutAdd (z.1.2, fun i ↦ σ (z.2 i)))), by
    have hβ : Continuous fun z : (Ω^ (Fin b) (Sphere m) (Sphere.pt m) × (I^(Fin b))) ×
        (I^(Fin b)) ↦ (z.1.1.1 : C(I^(Fin b), Sphere m)) :=
      continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)
    refine (swapSmash e).continuous.comp (Continuous.prodMk (hβ.eval ?_) (hβ.eval ?_))
    · exact cutAdd.continuous.comp (by fun_prop)
    · exact cutAdd.continuous.comp (by fun_prop)⟩

/-- The square is constant on the boundary. -/
lemma squareFun_boundary (β : Ω^ (Fin b) (Sphere m) (Sphere.pt m)) (v y : I^(Fin b))
    (h : v ∈ Cube.boundary (Fin b) ∨ y ∈ Cube.boundary (Fin b)) :
    squareFun e ((β, v), y) = pt m n :=
  swapSmash_eq_pt e ((cutAdd_boundary v y h).imp (β.2 _) (β.2 _))

/-- The square is equivariant. -/
lemma squareFun_symm (β : Ω^ (Fin b) (Sphere m) (Sphere.pt m)) (v y : I^(Fin b)) :
    squareFun e ((β, v), fun i ↦ σ (y i)) = (-1 : C₂) • squareFun e ((β, v), y) := by
  refine Eq.trans ?_ (swapSmash_swap e _ _)
  simp [squareFun]

/-- The loops $`y \mapsto \beta(v + y') \wedge \beta(v - y')`. -/
def squareLoop : C(Ω^ (Fin b) (Sphere m) (Sphere.pt m) × (I^(Fin b)),
    Ω^ (Fin b) (RepSphere m n) (pt m n)) :=
  ⟨fun z ↦ ⟨(squareFun e).curry z, fun y hy ↦ squareFun_boundary e z.1 z.2 y (.inr hy)⟩,
    (squareFun e).curry.continuous.subtype_mk _⟩

/-- The same as a map on $`S^{b\sigma}`. -/
def squareSign : C(Ω^ (Fin b) (Sphere m) (Sphere.pt m) × (I^(Fin b)),
    SignMaps (RepSphere m n) (pt m n) b) :=
  signFamily ⟨fun z ↦ sphereEval b (z.2, squareLoop e z.1), by fun_prop⟩
    (fun _ ↦ sphereEval_pt _)
    fun z ↦ c2_equivariant_of_neg_one (f := fun y ↦ sphereEval b (y, squareLoop e z)) fun y ↦ by
      by_cases hy : y = pt 0 b
      · rw [hy, pt_mem_fixedPoints, sphereEval_pt, pt_mem_fixedPoints]
      · obtain ⟨s, rfl⟩ := exists_repCube_eq b y hy
        rw [← repCube_symm, sphereEval_repCube, sphereEval_repCube]
        exact squareFun_symm e z.1 z.2 s

/-- *The square of a loop*, $`\Omega^b S^m \to \Omega^b \operatorname{Map}_*(S^{b\sigma},
S^{m + m\sigma})^{C_2}`. -/
def squareMap : C(Ω^ (Fin b) (Sphere m) (Sphere.pt m),
    Ω^ (Fin b) (SignMaps (RepSphere m n) (pt m n) b)
      (BasedEquivariantMaps.const pt_mem_fixedPoints)) :=
  ⟨fun β ↦ ⟨(squareSign e).curry β, fun v hv ↦ Subtype.ext (ContinuousMap.ext fun y ↦ by
      change sphereEval b (y, squareLoop e (β, v)) = pt m n
      have h : squareLoop e (β, v) = GenLoop.const :=
        GenLoop.ext _ _ fun y ↦ squareFun_boundary e β v y (.inl hv)
      rw [h, sphereEval_const])⟩,
    (squareSign e).curry.continuous.subtype_mk _⟩

/-- The square of the constant loop is constant. -/
lemma squareMap_const : squareMap (n := n) (b := b) e GenLoop.const = GenLoop.const :=
  GenLoop.ext _ _ fun v ↦ Subtype.ext (ContinuousMap.ext fun y ↦ by
    change sphereEval b (y, squareLoop e (GenLoop.const, v)) = pt m n
    have h : squareLoop (n := n) e (GenLoop.const, v) = GenLoop.const :=
      GenLoop.ext _ _ fun y ↦ swapSmash_eq_pt e (.inl rfl)
    rw [h, sphereEval_const])

/-- The south pole is the middle of the cube. -/
lemma repCube_half (b : ℕ) :
    repCube b (fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩) = southPole 0 b := by
  set s : I^(Fin b) := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩ with hs
  have h1 : (-1 : C₂) • repCube b s = repCube b s := by
    rw [← repCube_symm]
    exact congrArg _ (funext fun i ↦ Subtype.ext (by simp [hs]; norm_num))
  have hf : repCube b s ∈ fixedPoints C₂ (RepSphere 0 b) := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact one_smul _ _
    · exact h1
  have h0 := (mem_fixedPoints_iff _).1 hf
  have hsq := sum_sq_eq_one (repCube b s)
  rw [Fintype.sum_sum_type] at hsq
  simp only [h0] at hsq
  have hne : repCube b s ≠ pt 0 b := fun h ↦ by
    have h2 : TauCeti.cubeToSphere b s = TauCeti.sphereNorthPole b := by
      have := congrArg (underlyingHomeomorph 0 b) h
      rw [underlyingHomeomorph_pt] at this
      exact ((underlyingHomeomorph 0 b).apply_symm_apply _).symm.trans this
    obtain ⟨i, hi | hi⟩ := TauCeti.cubeToSphere_eq_sphereNorthPole_iff.1 h2
    · have := congrArg Subtype.val hi; norm_num [hs] at this
    · have := congrArg Subtype.val hi; norm_num [hs] at this
  have hz : (toSphere (repCube b s) : RepSpace 0 b) (.inr 0) = 1 ∨
      (toSphere (repCube b s) : RepSpace 0 b) (.inr 0) = -1 := by simpa using hsq
  have hext (z : RepSphere 0 b) (hz0 : ∀ j, (toSphere z : RepSpace 0 b) (.inl j) = 0)
      (hz1 : (toSphere (repCube b s) : RepSpace 0 b) (.inr 0) =
        (toSphere z : RepSpace 0 b) (.inr 0)) : repCube b s = z := by
    refine RepSphere.ext (PiLp.ext fun k ↦ ?_)
    rcases k with j | i
    · rw [h0, hz0]
    · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact hz1
  rcases hz with h | h
  · exact absurd (hext (pt 0 b) (by simp [pt]) (h.trans (by simp [pt]))) hne
  · exact hext _ (by simp [southPole]) (h.trans (by simp [southPole]))

/-- The value of the square at the south pole is the diagonal of the loop. -/
lemma squareMap_south (β : Ω^ (Fin b) (Sphere m) (Sphere.pt m)) (v : I^(Fin b)) :
    ((squareMap (n := n) e β v).1 (southPole 0 b)) = swapSmash e (β v, β v) := by
  change sphereEval b (southPole 0 b, squareLoop e (β, v)) = _
  rw [← repCube_half, sphereEval_repCube]
  have h (y : I^(Fin b)) (hy : ∀ i, (2 * (y i : ℝ) - 1) = 0) : cutAdd (v, y) = v :=
    funext fun i ↦ by
      change projIcc 0 1 zero_le_one ((v i : ℝ) + (2 * (y i : ℝ) - 1)) = v i
      rw [hy, add_zero, projIcc_val]
  change swapSmash e (β (cutAdd (v, _)), β (cutAdd (v, _))) = _
  rw [h _ (by norm_num), h _ (by intro i; simp; norm_num)]

end Square

/-! ## The square on homotopy groups -/

section Groups

variable (p q b : ℕ) (e : Fin q ≃ Fin (p - q)) (K : Type) [DecidableEq K]

/-- The square as a map $`\pi_{K+b}(S^{p-q}) \to \pi_{K+b}(\operatorname{Map}_*(S^{b\sigma},
S^{p,q})^{C_2})`. -/
def squarePi (x : HomotopyGroup (K ⊕ Fin b) (Sphere (p - q)) (Sphere.pt (p - q))) :
    RepPi p q b (K ⊕ Fin b) :=
  HomotopyGroup.loopSpaceEquiv (HomotopyGroup.map (squareMap e) (squareMap_const e)
    (HomotopyGroup.loopSpaceEquiv.symm x))

/-- *The fixed points of the square of* $`f` *are* $`f`. -/
theorem southHom_squarePi [Finite K] [Nonempty (K ⊕ Fin b)]
    (x : HomotopyGroup (K ⊕ Fin b) (Sphere (p - q)) (Sphere.pt (p - q))) :
    southHom p q (K ⊕ Fin b) b (squarePi p q b e K x) = x := by
  obtain ⟨y, rfl⟩ := HomotopyGroup.loopSpaceEquiv.surjective x
  rw [squarePi, Equiv.symm_apply_apply]
  refine Eq.trans ?_ (map_diagMap e _)
  induction y using Quotient.inductionOn with | h ζ => ?_
  rw [HomotopyGroup.map_mk, HomotopyGroup.loopSpaceEquiv_mk, HomotopyGroup.loopSpaceEquiv_mk,
    HomotopyGroup.map_mk]
  refine congrArg (Quotient.mk _) (GenLoop.ext _ _ fun w ↦ ?_)
  refine congrArg (fixedPointsHomeomorph (p - q) q) (Subtype.ext ?_)
  exact squareMap_south e (ζ fun i ↦ w (.inl i)) fun i ↦ w (.inr i)

/-- With a further loop coordinate the square is a homomorphism. -/
def squareHom [Nonempty K] :
    HomotopyGroup (K ⊕ Fin b) (Sphere (p - q)) (Sphere.pt (p - q)) →* RepPi p q b (K ⊕ Fin b) :=
  HomotopyGroup.loopSpaceMulEquiv.toMonoidHom.comp
    ((HomotopyGroup.mapHom (squareMap e) (squareMap_const e)).comp
      HomotopyGroup.loopSpaceMulEquiv.symm.toMonoidHom)

/-- The homomorphism `squareHom` is the map `squarePi`. -/
lemma squareHom_apply [Nonempty K]
    (x : HomotopyGroup (K ⊕ Fin b) (Sphere (p - q)) (Sphere.pt (p - q))) :
    squareHom p q b e K x = squarePi p q b e K x := by
  change HomotopyGroup.loopSpaceMulEquiv (HomotopyGroup.map _ _
    (HomotopyGroup.loopSpaceMulEquiv.symm x)) = _
  rw [HomotopyGroup.loopSpaceMulEquiv_apply, HomotopyGroup.loopSpaceMulEquiv_symm_apply]
  rfl

variable {K} in
/-- The fixed-point map and a change of the index type. -/
lemma c2FixedPoints_congr (a : ℕ) [Nonempty (K ⊕ Fin b)] (o : K ⊕ Fin b ≃ Fin (a - b))
    (x : RepPi p q b (K ⊕ Fin b)) :
    c2FixedPoints p q a b (HomotopyGroup.congrEquiv o x) =
      HomotopyGroup.congrEquiv o (southHom p q (K ⊕ Fin b) b x) := by
  induction x using Quotient.inductionOn with | h γ => rfl

/-- *The fixed-point map* $`\pi^{C_2}_{a,b}(S^{2q,q}) \to \pi_{a-b}(S^q)` *is onto for*
$`a \geq 2b`. -/
theorem surjective_c2FixedPoints_of_two_mul_le {a : ℕ} (hp : p = 2 * q) (hb : 1 ≤ b)
    (h : 2 * b ≤ a) : Function.Surjective (c2FixedPoints p q a b) := fun x ↦ by
  have : Nonempty (Fin (a - b - b) ⊕ Fin b) := ⟨.inr ⟨0, hb⟩⟩
  let o : Fin (a - b - b) ⊕ Fin b ≃ Fin (a - b) := finSumFinEquiv.trans (finCongr (by omega))
  refine ⟨HomotopyGroup.congrEquiv o (squarePi p q b (finCongr (by omega)) _
    ((HomotopyGroup.congrEquiv o).symm x)), ?_⟩
  rw [c2FixedPoints_congr, southHom_squarePi, Equiv.apply_symm_apply]

/-- *The fixed-point map* $`\pi^{C_2}_{a,b}(S^{2q,q}) \to \pi_{a-b}(S^q)` *splits for*
$`a > 2b`. -/
theorem exists_section_c2FixedPoints {a : ℕ} [NeZero (a - b)] (hp : p = 2 * q) (h : 2 * b < a) :
    ∃ g : SpherePi (p - q) (a - b) →* C2Pi p q a b, ∀ x, c2FixedPoints p q a b (g x) = x := by
  have : Nonempty (Fin (a - b - b)) := ⟨⟨0, by omega⟩⟩
  let o : Fin (a - b - b) ⊕ Fin b ≃ Fin (a - b) := finSumFinEquiv.trans (finCongr (by omega))
  refine ⟨(HomotopyGroup.congrMulEquiv o).toMonoidHom.comp
    ((squareHom p q b (finCongr (by omega)) _).comp
      (HomotopyGroup.congrMulEquiv o).symm.toMonoidHom), fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (HomotopyGroup.congrMulEquiv o).surjective x
  change c2FixedPoints p q a b (HomotopyGroup.congrMulEquiv o (squareHom p q b _ _
    ((HomotopyGroup.congrMulEquiv o).symm (HomotopyGroup.congrMulEquiv o y)))) = _
  rw [MulEquiv.symm_apply_apply, squareHom_apply, HomotopyGroup.congrMulEquiv_apply,
    c2FixedPoints_congr, southHom_squarePi, HomotopyGroup.congrMulEquiv_apply]

end Groups

/-! ## The stable stems -/

/-- The start of the stabilizing sequence is $`\pi^{C_2}_{A,B}(S^{2Q,Q})`. -/
lemma c2StableStart_eq_two_mul (s w : ℤ) : (c2StableStart s w).1 = 2 * (c2StableStart s w).2.1 :=
  rfl

/-- *Geometric fixed points are onto* on and above the line $`s = 2w`. -/
theorem surjective_c2StableFixedPoints {s w : ℤ} (h : 2 * w ≤ s) :
    Function.Surjective (c2StableFixedPoints s w) := fun z ↦ by
  have hst := c2StableStart_stem s w
  have hk := c2StableStart_stem_sub s w
  have hP := c2StableStart_eq_two_mul s w
  have h2 := c2StableStart_two_le s w
  obtain ⟨N, hN⟩ := exists_stabClassical_eq z
  let n := N + (c2StableStart s w).2.1 + 2
  have : NeZero ((c2StableStart s w).2.2.1 + 2 * n - ((c2StableStart s w).2.2.2 + n)) :=
    ⟨by omega⟩
  obtain ⟨y, hy⟩ := hN ((c2StableStart s w).1 + 2 * n - ((c2StableStart s w).2.1 + n))
    ((c2StableStart s w).2.2.1 + 2 * n - ((c2StableStart s w).2.2.2 + n)) (by omega) (by omega)
  obtain ⟨x, rfl⟩ := surjective_c2FixedPoints_of_two_mul_le _ _ _ (by omega) (by omega)
    (by omega) y
  exact ⟨(C2StablePi.ι s w n).hom (Additive.ofMul x),
    (c2StableFixedPoints_ι s w n (by omega) _).trans hy⟩

/-- *Geometric fixed points split* above the line $`s = 2w`. -/
theorem exists_section_c2StableFixedPoints {s w : ℤ} (h : 2 * w < s) :
    ∃ g : StableStem (s - w) →+ C2StablePi s w,
      (c2StableFixedPoints s w).comp g = AddMonoidHom.id _ := by
  have hst := c2StableStart_stem s w
  have hk := c2StableStart_stem_sub s w
  have hP := c2StableStart_eq_two_mul s w
  have h2 := c2StableStart_two_le s w
  let n := (s - w).toNat + (c2StableStart s w).2.1 + 2
  have hn : n = (s - w).toNat + (c2StableStart s w).2.1 + 2 := rfl
  have : NeZero ((c2StableStart s w).2.2.1 + 2 * n - ((c2StableStart s w).2.2.2 + n)) :=
    ⟨by omega⟩
  obtain ⟨g, hg⟩ := exists_section_c2FixedPoints ((c2StableStart s w).1 + 2 * n)
    ((c2StableStart s w).2.1 + n) ((c2StableStart s w).2.2.2 + n)
    (a := (c2StableStart s w).2.2.1 + 2 * n) (by omega) (by omega)
  let E := AddEquiv.ofBijective _ (Freudenthal.bijective_stabClassical
    (n := (c2StableStart s w).1 + 2 * n - ((c2StableStart s w).2.1 + n))
    (i := (c2StableStart s w).2.2.1 + 2 * n - ((c2StableStart s w).2.2.2 + n)) (k := s - w)
    (by omega) (by omega))
  refine ⟨((C2StablePi.ι s w n).hom.comp g.toAdditive).comp E.symm.toAddMonoidHom,
    AddMonoidHom.ext fun z ↦ ?_⟩
  refine (c2StableFixedPoints_ι s w n (by omega) _).trans ?_
  refine Eq.trans ?_ (E.apply_symm_apply z)
  exact congrArg E (congrArg Additive.ofMul (hg _))

end AtlasOfSpheres
