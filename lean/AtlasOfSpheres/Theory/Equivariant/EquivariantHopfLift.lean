import AtlasOfSpheres.ForTauCeti.Topology.Homotopy.HomotopyGroup.LoopSpaceFlip
import AtlasOfSpheres.Theory.Equivariant.EquivariantTrivialTarget
import AtlasOfSpheres.Theory.Equivariant.SignHopf

/-!
# A lift of the fibre inclusion `Ω^{2k+1}X → Map_*(S^{(2k+1)σ}, X)^{C₂}` to maps on `S^{(2k+2)σ}`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `C₂` act trivially on `X` and write `M_b = Map_*(S^{bσ}, X)^{C₂}`. The fibration
`M_{b+1} → M_b` of `EquivariantFibration.lean` has fibre `Ω^{b+1}X`; for `b = 2k` the inclusion of
the fibre is `i : Ω^{2k+1}X → M_{2k+1}`. A based map `γ : S^{2k+1} → X` gives the `C₂`-map

$$\Lambda(\gamma) = \gamma \circ \mathrm{signHopf}\,k : S^{(2k+2)\sigma} \to X,$$

for the map `signHopf k : S^{(2k+2)σ} → S^{2k+1}` of `SignHopf.lean`, which is constant on the
orbits. Two facts are proved.

* `restrictEquator_hopfLift`: **the restriction of `Λ(γ)` to the equator `S^{(2k+1)σ}` is
  `i(γ)`**, as maps, not up to homotopy, for every `k`. So on homotopy groups `i` factors through
  `π_N(M_{2k+2}) → π_N(M_{2k+1})` (`mapHom_restrictEquator_comp_hopfLiftHom`).
* `hopfLiftHom_mul_self`: **for odd `k`, every class in the image of `Λ` on homotopy groups has
  order at most two.** The path `signHopfPath` goes through `C₂`-invariant based maps from
  `signHopf k` to `signHopf k` followed by the antipodal action on `S^{(2k+1)σ}`, which on loops
  `γ : I^{2k+1}/∂ → X` is the flip of all `2k + 1` coordinates (`sphereEval_neg_one_smul`).
  Hence `Λ` is homotopic to `Λ` composed with that flip, which induces the inverse on
  `π_N(Ω^{2k+1}X)` (`HomotopyGroup.map_flipOn`), as `2k + 1` is odd.

`EquivariantStableFour.lean` draws the consequence: where `i` is surjective with a kernel of
squares, `Λ` descends to a section of `π_N(M_{2k+2}) → π_N(M_{2k+1})`.

## Generality

Any space `X` with the trivial action of `C₂` and any base point; any index type `N` for the
homotopy groups (`N` nonempty for the statements about groups). The evaluation
`sphereEval : S^{bσ} × Ω^b X → X` and its behaviour under the antipodal action are for every `b`.
The lift and its restriction to the equator are for every `k`, the order two for odd `k`, where
the path `signHopfPath` exists. It needs a trivial action on `X`: `Λ(γ)` is constant on the
orbits of `C₂`.

## References

No source was read for this file; the construction and the proofs are ours.
-/

open MulAction Topology ContinuousMap Set
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

open RepSphere

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

/-! ## Evaluating a generalized loop on the sphere `S^{bσ}` -/

section SphereEval

variable {b : ℕ}

/-- The evaluation `(s, γ) ↦ γ(s)` of generalized loops on the cube. -/
def genLoopEval (b : ℕ) : C((Fin b → I) × Ω^ (Fin b) X x₀, X) :=
  ⟨fun w ↦ w.2 w.1, (continuous_subtypeVal.comp continuous_snd).eval continuous_fst⟩

/-- A generalized loop sends the boundary of the cube to the base point. -/
lemma genLoopEval_boundary (s : Fin b → I) (hs : s ∈ Cube.boundary (Fin b))
    (γ : Ω^ (Fin b) X x₀) : genLoopEval b (s, γ) = x₀ := γ.2 s hs

/-- **The evaluation of generalized loops on the sphere `S^{bσ}`**: a generalized loop
`γ : I^b/∂ → X` is a based map on the sphere along the cube map `I^b → S^{bσ}`. -/
def sphereEval (b : ℕ) : C(RepSphere 0 b × Ω^ (Fin b) X x₀, X) :=
  ⟨fun q ↦ descendFun x₀ (genLoopEval b) q.1 q.2,
    continuous_descendFun x₀ (genLoopEval b) genLoopEval_boundary⟩

/-- On the image of the cube the evaluation on the sphere is the evaluation on the cube. -/
@[simp]
lemma sphereEval_repCube (s : Fin b → I) (γ : Ω^ (Fin b) X x₀) :
    sphereEval b (repCube b s, γ) = γ s :=
  descendFun_repCube x₀ (genLoopEval b) genLoopEval_boundary s γ

/-- The evaluation at the base point of the sphere is the base point. -/
@[simp]
lemma sphereEval_pt (γ : Ω^ (Fin b) X x₀) : sphereEval b (pt 0 b, γ) = x₀ :=
  descendFun_pt x₀ (genLoopEval b) γ

/-- The evaluation of the constant loop is the base point. -/
@[simp]
lemma sphereEval_const (y : RepSphere 0 b) :
    sphereEval b (y, (GenLoop.const : Ω^ (Fin b) X x₀)) = x₀ := by
  by_cases hy : y = pt 0 b
  · rw [hy, sphereEval_pt]
  · obtain ⟨s, rfl⟩ := exists_repCube_eq b y hy
    rw [sphereEval_repCube]
    rfl

/-- **The antipodal action on `S^{bσ}` is the flip of all coordinates of the loop**:
$\gamma(-y) = (\gamma \circ \mathrm{flip})(y)$, since the cube map turns the flip
$s_i \mapsto 1 - s_i$ of all coordinates into the action of `-1`. -/
theorem sphereEval_neg_one_smul (y : RepSphere 0 b) (γ : Ω^ (Fin b) X x₀) :
    sphereEval b ((-1 : C₂) • y, γ) = sphereEval b (y, GenLoop.flipOn Finset.univ γ) := by
  by_cases hy : y = pt 0 b
  · rw [hy, pt_mem_fixedPoints, sphereEval_pt, sphereEval_pt]
  · obtain ⟨s, rfl⟩ := exists_repCube_eq b y hy
    rw [← repCube_symm, sphereEval_repCube, sphereEval_repCube, GenLoop.flipOn_apply]
    exact congrArg γ (funext fun i ↦ by
      rw [GenLoop.flipCube_apply, ite_eq_left (Finset.mem_univ i)])

end SphereEval

/-! ## The lift -/

variable [MulAction C₂ X] (htriv : ∀ (g : C₂) (z : X), g • z = z) (k : ℕ)

/-- **The lift** $\Lambda(\gamma) = \gamma \circ \mathrm{signHopf}\,k$ of a based map
`γ : S^{2k+1} → X` to a based map of `C₂`-spaces `S^{(2k+2)σ} → X`, for a trivial action on
`X`. -/
def hopfLift : C(Ω^ (Fin (2 * k + 1)) X x₀, SignMaps X x₀ (2 * k + 1 + 1)) :=
  signFamily (T := Ω^ (Fin (2 * k + 1)) X x₀)
    ⟨fun z ↦ sphereEval (2 * k + 1) (signHopf k z.2, z.1),
      (sphereEval (2 * k + 1)).continuous.comp
        (((signHopf k).continuous.comp continuous_snd).prodMk continuous_fst)⟩
    (fun γ ↦ by
      change sphereEval (2 * k + 1) (signHopf k (pt 0 (2 * k + 1 + 1)), γ) = x₀
      rw [signHopf_pt, sphereEval_pt])
    (fun γ u y ↦ by
      change sphereEval (2 * k + 1) (signHopf k (u • y), γ) =
        u • sphereEval (2 * k + 1) (signHopf k y, γ)
      rw [htriv, signHopf_smul])

/-- The value of the lift: $\Lambda(\gamma)(x) = \gamma(\mathrm{signHopf}\,k\,(x))$. -/
lemma hopfLift_apply (γ : Ω^ (Fin (2 * k + 1)) X x₀) (x : RepSphere 0 (2 * k + 1 + 1)) :
    (hopfLift htriv k γ).1 x = sphereEval (2 * k + 1) (signHopf k x, γ) := rfl

/-- The lift sends the constant loop to the constant map. -/
lemma hopfLift_const :
    hopfLift htriv k (GenLoop.const : Ω^ (Fin (2 * k + 1)) X x₀) =
      BasedEquivariantMaps.const fun g ↦ htriv g x₀ :=
  Subtype.ext <| ContinuousMap.ext fun x ↦ by
    rw [hopfLift_apply, sphereEval_const]
    rfl

section Odd

variable (hk : Odd k)

/-- **The homotopy of the lift**, for odd `k`: at the time `t`, a based map `γ : S^{2k+1} → X`
goes to `γ` after the stage `t` of the path `signHopfPath` of maps `S^{(2k+2)σ} → S^{2k+1}`.
Every stage is a based map of `C₂`-spaces `S^{(2k+2)σ} → X`, since the stages of the path are
constant on the orbits and the action on `X` is trivial. -/
def hopfFamily : C(I × Ω^ (Fin (2 * k + 1)) X x₀, SignMaps X x₀ (2 * k + 1 + 1)) :=
  signFamily (T := I × Ω^ (Fin (2 * k + 1)) X x₀)
    ⟨fun z ↦ sphereEval (2 * k + 1) (signHopfPath k hk (z.1.1, z.2), z.1.2),
      (sphereEval (2 * k + 1)).continuous.comp
        (((signHopfPath k hk).continuous.comp (by fun_prop)).prodMk (by fun_prop))⟩
    (fun z ↦ by
      change sphereEval (2 * k + 1) (signHopfPath k hk (z.1, pt 0 (2 * k + 1 + 1)), z.2) = x₀
      rw [signHopfPath_pt, sphereEval_pt])
    (fun z u y ↦ by
      change sphereEval (2 * k + 1) (signHopfPath k hk (z.1, u • y), z.2) =
        u • sphereEval (2 * k + 1) (signHopfPath k hk (z.1, y), z.2)
      rw [htriv, signHopfPath_smul])

/-- The value of a stage of the homotopy of the lift. -/
lemma hopfFamily_apply (t : I) (γ : Ω^ (Fin (2 * k + 1)) X x₀)
    (x : RepSphere 0 (2 * k + 1 + 1)) :
    (hopfFamily htriv k hk (t, γ)).1 x = sphereEval (2 * k + 1) (signHopfPath k hk (t, x), γ) :=
  rfl

/-- The homotopy starts at the lift. -/
lemma hopfFamily_zero (γ : Ω^ (Fin (2 * k + 1)) X x₀) :
    hopfFamily htriv k hk (0, γ) = hopfLift htriv k γ :=
  Subtype.ext <| ContinuousMap.ext fun x ↦ by
    rw [hopfFamily_apply, hopfLift_apply, signHopfPath_zero]

/-- Every stage of the homotopy sends the constant loop to the constant map. -/
lemma hopfFamily_const (t : I) :
    hopfFamily htriv k hk (t, (GenLoop.const : Ω^ (Fin (2 * k + 1)) X x₀)) =
      BasedEquivariantMaps.const fun g ↦ htriv g x₀ :=
  Subtype.ext <| ContinuousMap.ext fun x ↦ by
    rw [hopfFamily_apply, sphereEval_const]
    rfl

/-- **The end of the homotopy is the lift of the loop with all `2k + 1` coordinates flipped.**
Proof: the path `signHopfPath` ends at `signHopf k` followed by the action of `-1` on
`S^{(2k+1)σ}` (`signHopfPath_one`), and that action is the flip of all coordinates of the loop
(`sphereEval_neg_one_smul`). -/
theorem hopfFamily_one (γ : Ω^ (Fin (2 * k + 1)) X x₀) :
    hopfFamily htriv k hk (1, γ) = hopfLift htriv k (GenLoop.flipOn Finset.univ γ) :=
  Subtype.ext <| ContinuousMap.ext fun x ↦ by
    rw [hopfFamily_apply, hopfLift_apply, signHopfPath_one, sphereEval_neg_one_smul]

end Odd

/-- **The restriction of the lift to the equator is the inclusion of the fibre**
`Ω^{2k+1}X → Map_*(S^{(2k+1)σ}, X)^{C₂}`, as maps. Proof: both sides are `C₂`-maps on
`S^{(2k+1)σ}`, so it is enough to compare them on the upper hemisphere; there `signHopf k` of the
equator is the projection to the cube followed by the cube map (`signHopf_equator`), and both
sides are `γ` of that projection. -/
theorem restrictEquator_hopfLift [ContinuousConstSMul C₂ X] (γ : Ω^ (Fin (2 * k + 1)) X x₀) :
    restrictEquator (2 * k + 1) (hopfLift htriv k γ) =
      signFiberIncl (fun g ↦ htriv g x₀) (2 * k) γ :=
  signMaps_ext fun x hx ↦ by
    rw [restrictEquator_apply, hopfLift_apply, signHopf_equator k x hx, sphereEval_repCube]
    exact (signFiberIncl_apply _ (2 * k) γ hx).symm

/-! ## On homotopy groups -/

section HomotopyGroup

variable {N : Type*}

/-- **For odd `k`, the lift is homotopic, relative to the constant loop, to the lift of the
flipped loop**, by the homotopy `hopfFamily`. -/
theorem hopfLift_homotopicRel (hk : Odd k) :
    (hopfLift (x₀ := x₀) htriv k).HomotopicRel
      ((hopfLift htriv k).comp (GenLoop.flipOn Finset.univ)) {GenLoop.const} :=
  ⟨{  toFun := hopfFamily htriv k hk
      continuous_toFun := (hopfFamily htriv k hk).continuous
      map_zero_left := hopfFamily_zero htriv k hk
      map_one_left := hopfFamily_one htriv k hk
      prop' := fun t γ hγ ↦ by
        rw [Set.mem_singleton_iff.1 hγ]
        exact (hopfFamily_const htriv k hk t).trans (hopfLift_const htriv k).symm }⟩

variable [DecidableEq N] [Nonempty N]

/-- The map induced by the lift on homotopy groups, `π_N(Ω^{2k+1}X) → π_N(M_{2k+2})`. -/
def hopfLiftHom :
    HomotopyGroup N (Ω^ (Fin (2 * k + 1)) X x₀) GenLoop.const →*
      EquivariantHomotopyGroup C₂ (RepSphere 0 (2 * k + 1 + 1)) (pt 0 (2 * k + 1 + 1)) X x₀ N
        (fun g ↦ htriv g x₀) :=
  HomotopyGroup.mapHom (hopfLift htriv k) (hopfLift_const htriv k)

/-- **On homotopy groups, the restriction to the equator after the lift is the map induced by
the inclusion of the fibre**: `π_N(Ω^{2k+1}X) → π_N(M_{2k+2}) → π_N(M_{2k+1})` is
`signFiberMapHom`. -/
theorem mapHom_restrictEquator_comp_hopfLiftHom [ContinuousConstSMul C₂ X] :
    (HomotopyGroup.mapHom (restrictEquator (2 * k + 1)) rfl).comp
        (hopfLiftHom (x₀ := x₀) (N := N) htriv k) =
      signFiberMapHom (N := N) (fun g ↦ htriv g x₀) (2 * k) :=
  MonoidHom.ext fun a ↦
    (HomotopyGroup.map_comp_apply _ _ _ _ a).trans
      (HomotopyGroup.map_congr (ContinuousMap.ext (restrictEquator_hopfLift htriv k)) _ _ a)

/-- **For odd `k`, every class in the image of the lift has order at most two.** Proof: the lift
is homotopic to the lift of the flipped loop (`hopfLift_homotopicRel`), and the flip of the
`2k + 1` coordinates of the loops induces the inverse on `π_N(Ω^{2k+1}X)`
(`HomotopyGroup.map_flipOn`). So `Λ(a) = Λ(a⁻¹) = Λ(a)⁻¹`. -/
theorem hopfLiftHom_mul_self (hk : Odd k)
    (a : HomotopyGroup N (Ω^ (Fin (2 * k + 1)) X x₀) GenLoop.const) :
    hopfLiftHom (N := N) htriv k a * hopfLiftHom (N := N) htriv k a = 1 := by
  have h1 : hopfLiftHom (N := N) htriv k a =
      HomotopyGroup.map ((hopfLift htriv k).comp (GenLoop.flipOn Finset.univ))
        (hopfLift_const htriv k) a :=
    congrFun (HomotopyGroup.map_eq_of_homotopicRel (hopfLift_const htriv k)
      (Set.mem_singleton _) (hopfLift_homotopicRel htriv k hk)) a
  have h2 : HomotopyGroup.map (GenLoop.flipOn (Finset.univ : Finset (Fin (2 * k + 1))))
      (GenLoop.flipOn_const _) a = a⁻¹ := by
    rw [HomotopyGroup.map_flipOn, Finset.card_univ, Fintype.card_fin,
      (odd_two_mul_add_one k).neg_one_pow, zpow_neg_one]
  have h3 : hopfLiftHom (N := N) htriv k a = (hopfLiftHom (N := N) htriv k a)⁻¹ := by
    conv_lhs => rw [h1]
    rw [← map_inv, ← h2]
    exact (HomotopyGroup.map_comp_apply _ (hopfLift_const htriv k) _ (GenLoop.flipOn_const _)
      a).symm
  exact mul_eq_one_iff_eq_inv.2 h3

end HomotopyGroup

end AtlasOfSpheres
