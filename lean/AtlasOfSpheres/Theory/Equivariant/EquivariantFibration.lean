module

public import AtlasOfSpheres.ForTauCeti.Topology.Homotopy.SerreFibration.FiberSequence
public import AtlasOfSpheres.Theory.Equivariant.EquivariantRestriction
public import TauCeti.Topology.Homotopy.Extension.Cube
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
public import TauCeti.Topology.Homotopy.SerreFibration.Exact
public import TauCeti.Topology.MappingSpace.Fibration

/-!
# The fibration of equivariant maps on `S^{(b+1)σ}` over those on `S^{bσ}`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `X` be a `C₂`-space, `x₀` a fixed point, and `M_b = SignMaps X x₀ b = Map_*(S^{bσ}, X)^{C₂}`.
The restriction `M_{b+1} → M_b` to the equator is a Hurewicz fibration
(`isHurewiczFibration_restrictEquator`): a homotopy on the equator is lifted on the upper
hemisphere, where the restriction `C(I^{b+1}, X) → C(∂I^{b+1}, X)` is a fibration (TauCeti), and
extended equivariantly. Its fibre over the constant map is the space `Ω^{b+1} X` of generalized
loops of the underlying space (`signFiberHomeomorph`): the values on the upper hemisphere. So

  `Ω^{b+1} X → M_{b+1} → M_b`

is a fibre sequence (`isFiberSequence_restrictEquator`, with the inclusion `signFiberIncl` of the
fibre), and its long exact sequence, with all consequences, is that of `TauCeti.IsFiberSequence`:

  `π_{n+1}(M_b) → π_n(Ω^{b+1} X) → π_n(M_{b+1}) → π_n(M_b)`

(`mem_range_signBoundary_iff`, `mem_range_signFiberMap_iff`, `mem_range_restrictEquator_iff` are
the three places of it, kept under their names), where `π_n(Ω^{b+1} X) ≅ π_{n+b+1}(X)` by the
exponential law (TauCeti). For `X = S^{p,q}` and `n = a - b - 1` the groups `π_n(M_{b+1})` and
`π_n(M_b)` are `C2Pi p q a (b + 1)` and `C2Pi p q (a - 1) b`.

## Generality

Any `C₂`-space `X` on which every element acts continuously, and any fixed base point. The proof
of the fibration uses that the group has two elements: a `C₂`-map on `S^{(b+1)σ}` is given by its
values on the upper hemisphere. For a group `G` and a representation `V ⊕ L` the same statement
holds with the unit sphere of `L` in place of the two hemispheres; it is not proved here.

The sequence is used by the rows of the `C₂` table with a trivial action on the target
(`EquivariantTrivialTarget.lean`, `EquivariantSignRow.lean`) and by the stable stems in weights
`3` and `4` (`EquivariantStableThree.lean`, `EquivariantStableFour.lean`).
-/

@[expose] public section

open MulAction Topology ContinuousMap Set
open scoped unitInterval Topology.Homotopy

namespace AtlasOfSpheres

open RepSphere

universe u w

variable {X : Type u} [TopologicalSpace X] [MulAction C₂ X] {x₀ : X}

/-- **Restriction to the equator is a Hurewicz fibration**. -/
theorem isHurewiczFibration_restrictEquator [ContinuousConstSMul C₂ X] (b : ℕ) :
    TauCeti.IsHurewiczFibration.{w} (restrictEquator (X := X) (x₀ := x₀) b) := by
  refine TauCeti.isHurewiczFibration_iff.2 ⟨(restrictEquator b).continuous, fun A _ f H hH ↦ ?_⟩
  -- the homotopy on the boundary of the hemisphere
  let h (c : Cube.boundary (Fin (b + 1))) : {x : RepSphere 0 (b + 1) // height x = 0} :=
    ⟨hemisphere c, (height_hemisphere_eq_zero_iff _).2 c.2⟩
  have hh : Continuous h := (hemisphere.continuous.comp continuous_subtypeVal).subtype_mk _
  let H' : C(I × A, C(Cube.boundary (Fin (b + 1)), X)) :=
    ContinuousMap.curry ⟨fun z ↦ (H z.1).1 (dropHeight (h z.2)),
      continuous_signMaps_eval (H.continuous.comp continuous_fst)
        (continuous_dropHeight.comp (hh.comp continuous_snd))⟩
  let f' : C(A, C(I^(Fin (b + 1)), X)) :=
    ((ContinuousMap.continuous_precomp hemisphere).comp
      (continuous_subtypeVal.comp f.continuous) |> fun hc ↦ ⟨_, hc⟩)
  obtain ⟨G, hG₁, hG₀⟩ :=
    (TauCeti.isHurewiczFibration_iff.1
    (TauCeti.hasHomotopyExtensionProperty_cubeBoundary.isHurewiczFibration_restrict
    (X := X) Cube.isClosed_boundary)).2 A f' H' fun a ↦ ContinuousMap.ext fun c ↦ by
      change (H (0, a)).1 (dropHeight (h c)) = (f a).1 (hemisphere c)
      rw [hH a]
      exact congrArg (f a).1 (equator_dropHeight (h c))
  have hG₁' (z : I × A) (c : Cube.boundary (Fin (b + 1))) :
      G z c = (H z).1 (dropHeight (h c)) := ContinuousMap.congr_fun (congrFun hG₁ z) c
  obtain ⟨F, hF, hFH⟩ := exists_signMaps_of_hemisphere (b := b)
    ⟨fun z : (I × A) × RepSphere 0 (b + 1) ↦ G z.1 (toCube z.2), by fun_prop⟩ H fun z x hx ↦ by
      refine (hG₁' z ⟨toCube x, (toCube_mem_boundary_iff x).2 hx⟩).trans ?_
      exact congrArg (fun y ↦ (H z).1 (dropHeight y)) (Subtype.ext (hemisphere_toCube hx.ge))
  refine ⟨F, funext hFH, fun a ↦ signMaps_ext fun x hx ↦ ?_⟩
  refine (hF _ x hx).trans ((ContinuousMap.congr_fun (hG₀ a) (toCube x)).trans ?_)
  exact congrArg (f a).1 (hemisphere_toCube hx)

section Fibre

variable (hx₀ : x₀ ∈ fixedPoints C₂ X) (b : ℕ)

/-- The restriction to the equator as a map of `TopCat`. -/
noncomputable abbrev restrictEquatorHom :
    TopCat.of (SignMaps X x₀ (b + 1)) ⟶ TopCat.of (SignMaps X x₀ b) :=
  TopCat.ofHom (restrictEquator b)

/-- The restriction to the equator is a Serre fibration: it is a Hurewicz fibration. -/
theorem restrictEquator_mem_serreFibrations [ContinuousConstSMul C₂ X] :
    TauCeti.TopCat.serreFibrations (restrictEquatorHom (X := X) (x₀ := x₀) b) :=
  (isHurewiczFibration_restrictEquator.{u, 0} b).mem_serreFibrations

/-- The maps on `S^{(b+1)σ}` that are constant on the equator. -/
noncomputable abbrev SignFiber : TopCat :=
  (restrictEquatorHom (X := X) (x₀ := x₀) b).fiber (BasedEquivariantMaps.const hx₀)

/-- The constant map, as a point of the fibre. -/
noncomputable def SignFiber.pt : SignFiber hx₀ b := ⟨BasedEquivariantMaps.const hx₀, rfl⟩

/-- A map in the fibre sends the equator of `S^{(b+1)σ}` to the base point. -/
lemma signFiber_apply (f : SignFiber hx₀ b) {x : RepSphere 0 (b + 1)} (hx : height x = 0) :
    f.1.1 x = x₀ := by
  have h := congrArg (fun g : SignMaps X x₀ b ↦ g.1 (dropHeight ⟨x, hx⟩)) f.2
  exact (congrArg f.1.1 (equator_dropHeight ⟨x, hx⟩)).symm.trans h

/-- **The fibre of the restriction is `Ω^{b+1}` of the underlying space**: a map that is constant on
the equator is a generalized loop on the upper hemisphere. -/
noncomputable def signFiberHomeomorph [ContinuousConstSMul C₂ X] :
    SignFiber hx₀ b ≃ₜ Ω^ (Fin (b + 1)) X x₀ := by
  let G : C((Ω^ (Fin (b + 1)) X x₀) × RepSphere 0 (b + 1), X) :=
    ⟨fun z ↦ z.1 (toCube z.2), (continuous_subtypeVal.comp continuous_fst).eval
      (toCube.continuous.comp continuous_snd)⟩
  have hF := exists_signMaps_of_hemisphere (x₀ := x₀) G (fun _ ↦ BasedEquivariantMaps.const hx₀)
    fun γ x hx ↦ γ.2 _ ((toCube_mem_boundary_iff x).2 hx)
  exact
  { toFun f := ⟨f.1.1.comp hemisphere, fun c hc ↦
      signFiber_apply hx₀ b f ((height_hemisphere_eq_zero_iff c).2 hc)⟩
    invFun γ := ⟨hF.choose γ, hF.choose_spec.2 γ⟩
    left_inv f := Subtype.ext (signMaps_ext fun x hx ↦ (hF.choose_spec.1 _ x hx).trans
      (congrArg f.1.1 (hemisphere_toCube hx)))
    right_inv γ := GenLoop.ext _ _ fun c ↦ by
      have hc : 0 ≤ height (hemisphere c) := by rw [height_hemisphere]; exact Real.sqrt_nonneg _
      exact (hF.choose_spec.1 _ _ hc).trans (congrArg γ (toCube_hemisphere c))
    continuous_toFun := ((continuous_precomp hemisphere).comp
      (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
    continuous_invFun := hF.choose.continuous.subtype_mk _ }

/-- The identification of the fibre with `Ω^{b+1} X` sends the constant map to the constant
loop. -/
lemma signFiberHomeomorph_pt [ContinuousConstSMul C₂ X] :
    signFiberHomeomorph hx₀ b (SignFiber.pt hx₀ b) = GenLoop.const :=
  rfl

/-- **The inclusion of the fibre** `Ω^{b+1} X → Map_*(S^{(b+1)σ}, X)^{C₂}`: a generalized loop of
the underlying space, put on the upper hemisphere and extended equivariantly. -/
noncomputable def signFiberIncl [ContinuousConstSMul C₂ X] :
    C(Ω^ (Fin (b + 1)) X x₀, SignMaps X x₀ (b + 1)) :=
  (⟨Subtype.val, continuous_subtypeVal⟩ : C(SignFiber hx₀ b, _)).comp
    (signFiberHomeomorph hx₀ b).symm.toContinuousMap

/-- The inclusion of the fibre sends the constant loop to the constant map. -/
lemma signFiberIncl_const [ContinuousConstSMul C₂ X] :
    signFiberIncl hx₀ b GenLoop.const = BasedEquivariantMaps.const hx₀ :=
  congrArg Subtype.val ((signFiberHomeomorph hx₀ b).symm_apply_apply (SignFiber.pt hx₀ b))

/-- On the upper hemisphere the extension of a generalized loop `γ` is `γ` after the projection
of the hemisphere to the cube. -/
lemma signFiberIncl_apply [ContinuousConstSMul C₂ X] (γ : Ω^ (Fin (b + 1)) X x₀)
    {x : RepSphere 0 (b + 1)} (hx : 0 ≤ height x) :
    (signFiberIncl hx₀ b γ).1 x = γ (toCube x) := by
  have h := DFunLike.congr_fun ((signFiberHomeomorph hx₀ b).apply_symm_apply γ) (toCube x)
  rw [← h]
  exact (congrArg (signFiberIncl hx₀ b γ).1 (hemisphere_toCube hx)).symm

/-- **The restriction to the equator is a fibre sequence**
$\Omega^{b+1} X \to \mathrm{Map}_*(S^{(b+1)\sigma}, X)^{C_2} \to
\mathrm{Map}_*(S^{b\sigma}, X)^{C_2}$ over the constant map. Its long exact sequence, with all
consequences, is that of `TauCeti.IsFiberSequence`. -/
theorem isFiberSequence_restrictEquator [ContinuousConstSMul C₂ X] :
    TauCeti.IsFiberSequence (signFiberIncl hx₀ b) (restrictEquator (X := X) (x₀ := x₀) b)
      (BasedEquivariantMaps.const hx₀) :=
  .of_homeomorph (restrictEquator_mem_serreFibrations b) (signFiberHomeomorph hx₀ b) fun _ ↦ rfl

variable {N : Type*} [Finite N] [ContinuousConstSMul C₂ X]

/-- `π_N(Ω^{b+1} X) → π_N(M_{b+1})`: the map induced by the inclusion of the fibre
(`signFiberIncl`). -/
noncomputable def signFiberMap :
    HomotopyGroup N (Ω^ (Fin (b + 1)) X x₀) GenLoop.const →
      EquivariantHomotopyGroup C₂ (RepSphere 0 (b + 1)) (pt 0 (b + 1)) X x₀ N hx₀ :=
  HomotopyGroup.map (signFiberIncl hx₀ b) (signFiberIncl_const hx₀ b)

/-- The boundary map `π_{N+1}(M_b) → π_N(Ω^{b+1} X)`. -/
noncomputable def signBoundary :
    EquivariantHomotopyGroup C₂ (RepSphere 0 b) (pt 0 b) X x₀ (Option N) hx₀ →
      HomotopyGroup N (Ω^ (Fin (b + 1)) X x₀) GenLoop.const :=
  HomotopyGroup.map (signFiberHomeomorph hx₀ b).toContinuousMap (signFiberHomeomorph_pt hx₀ b) ∘
    TauCeti.TopCat.fibrationBoundary (restrictEquator_mem_serreFibrations b) (SignFiber.pt hx₀ b)

/-- The boundary map is the boundary map of the fibre sequence `isFiberSequence_restrictEquator`,
with the first coordinate of the cube `I^(Option N)` as the direction that is lifted. -/
lemma signBoundary_eq_boundaryOf :
    signBoundary (N := N) hx₀ b =
      (isFiberSequence_restrictEquator hx₀ b).boundaryOf (Equiv.refl (Option N)) GenLoop.const :=
  funext fun a ↦ by
    rw [(isFiberSequence_restrictEquator hx₀ b).boundaryOf_eq_fibrationBoundaryOfHomeomorph
      (Equiv.refl (Option N)) (signFiberHomeomorph hx₀ b) (fun _ ↦ rfl)
      (signFiberHomeomorph_pt hx₀ b) a, HomotopyGroup.congrEquiv_refl,
      TauCeti.TopCat.fibrationBoundaryOfHomeomorph_apply]
    rfl

/-- **Exactness at `π_N(Ω^{b+1} X)`**. -/
theorem mem_range_signBoundary_iff {a : HomotopyGroup N (Ω^ (Fin (b + 1)) X x₀) GenLoop.const} :
    a ∈ range (signBoundary hx₀ b) ↔ signFiberMap hx₀ b a =
      (⟦GenLoop.const⟧ : HomotopyGroup _ _ _) := by
  rw [signBoundary_eq_boundaryOf]
  exact (isFiberSequence_restrictEquator hx₀ b).mem_range_boundaryOf_iff (signFiberIncl_const hx₀ b)

/-- **Exactness at `π_N(M_{b+1})`**. -/
theorem mem_range_signFiberMap_iff
    {a : EquivariantHomotopyGroup C₂ (RepSphere 0 (b + 1)) (pt 0 (b + 1)) X x₀ N hx₀} :
    a ∈ range (signFiberMap hx₀ b) ↔
      HomotopyGroup.map (restrictEquator b) rfl a =
        (⟦GenLoop.const⟧ : EquivariantHomotopyGroup C₂ (RepSphere 0 b) (pt 0 b) X x₀ N hx₀) :=
  (isFiberSequence_restrictEquator hx₀ b).mem_range_map_incl_iff (signFiberIncl_const hx₀ b)

/-- **Exactness at `π_{N+1}(M_b)`**. -/
theorem mem_range_restrictEquator_iff
    {a : EquivariantHomotopyGroup C₂ (RepSphere 0 b) (pt 0 b) X x₀ (Option N) hx₀} :
    (a ∈ range (HomotopyGroup.map (N := Option N) (restrictEquator (X := X) (x₀ := x₀) b)
        (x := BasedEquivariantMaps.const hx₀) (y := BasedEquivariantMaps.const hx₀) rfl)) ↔
      signBoundary (N := N) hx₀ b a = (⟦GenLoop.const⟧ : HomotopyGroup _ _ _) := by
  rw [signBoundary_eq_boundaryOf]
  exact (isFiberSequence_restrictEquator hx₀ b).mem_range_map_proj_iff (signFiberIncl_const hx₀ b)

end Fibre

end AtlasOfSpheres
