module

public import AtlasOfSpheres.Theory.Equivariant.EquivariantLoops
public import AtlasOfSpheres.Theory.Equivariant.EquivariantSuspension
public import AtlasOfSpheres.Theory.Equivariant.RepCubeSign
public import AtlasOfSpheres.ForTauCeti.Topology.Homotopy.HomotopyGroup.LoopSpaceFlip

/-!
# Based maps of `C₂`-spaces as a `C₂`-space

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The based maps `Z → X'` of two `C₂`-spaces, with the action by conjugation (`ConjMaps`); for
`Z = S^σ` this is the loop space `Ω^σ X'`. A smash map `X × Z → X'` has an adjoint
`X → Map_*(Z, X')`, a map of `C₂`-spaces (`conjAdjoint`), and the based `C₂`-maps
`S^{bσ} → Map_*(Z, X')` are the based `C₂`-maps `S^{bσ} ∧ Z → X'` (`signConjHomeomorph`); under
this the map induced by the adjoint is `f ↦ f ∧ id_Z` (`signConjHomeomorph_signMapsMap`). Without
the action, `Map_*(S^σ, X')` is the loop space of `X'` (`signLoopHomeomorph`), and in general
`Map_*(S^{cσ}, X)` is the space `Ω^c X` of `c`-fold loops (`conjSphereHomeomorph`), along the cube
map `I^c → S^{cσ}`; its inverse is the evaluation `sphereEval : S^{cσ} × Ω^c X → X` of a loop on
the sphere, under which `-1` on `S^{cσ}` is the flip of all coordinates of the loop
(`sphereEval_neg_one_smul`).
-/

@[expose] public section

open MulAction Topology ContinuousMap Set TauCeti
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

open RepSphere

universe u

variable {Z : Type} [TopologicalSpace Z] [MulAction C₂ Z] {z₀ : Z}
  {X' : Type u} [TopologicalSpace X'] [MulAction C₂ X'] {x₀' : X'}

/-- The based maps `Z → X'` of `C₂`-spaces with fixed base points; the group acts by
conjugation. -/
def ConjMaps (_ : z₀ ∈ fixedPoints C₂ Z) (_ : x₀' ∈ fixedPoints C₂ X') : Type u :=
  {f : C(Z, X') // f z₀ = x₀'}

variable (hz₀ : z₀ ∈ fixedPoints C₂ Z) (hx₀' : x₀' ∈ fixedPoints C₂ X')

namespace ConjMaps

/-- The space of based maps carries the compact-open topology. -/
instance : TopologicalSpace (ConjMaps hz₀ hx₀') :=
  inferInstanceAs (TopologicalSpace {f : C(Z, X') // f z₀ = x₀'})

variable {hz₀ hx₀'} in
/-- The map. -/
def map (f : ConjMaps hz₀ hx₀') : C(Z, X') := f.1

variable {hz₀ hx₀'} in
/-- A based map sends the base point of `Z` to the base point of `X'`. -/
theorem map_base (f : ConjMaps hz₀ hx₀') : f.map z₀ = x₀' := f.2

variable {hz₀ hx₀'} in
/-- Two based maps that agree at every point are equal. -/
theorem ext {f g : ConjMaps hz₀ hx₀'} (h : ∀ z, f.map z = g.map z) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

/-- The constant map. -/
def const : ConjMaps hz₀ hx₀' := ⟨ContinuousMap.const Z x₀', rfl⟩

variable {hz₀ hx₀'} in
/-- Evaluation of a continuous family of based maps at a continuously varying point is
continuous. -/
theorem continuous_map_apply [LocallyCompactSpace Z] {T : Type*} [TopologicalSpace T]
    {f : T → ConjMaps hz₀ hx₀'} (hf : Continuous f) {z : T → Z} (hz : Continuous z) :
    Continuous fun t ↦ (f t).map (z t) :=
  (continuous_subtypeVal.comp hf).eval hz

variable [ContinuousConstSMul C₂ Z] [ContinuousConstSMul C₂ X']

/-- `C₂` acts on based maps by conjugation, `(u • f)(z) = u • f(u⁻¹ • z)`. -/
instance : MulAction C₂ (ConjMaps hz₀ hx₀') where
  smul u f := ⟨(ContinuousMap.mk (fun x ↦ u • x) (continuous_const_smul u)).comp
      (f.map.comp (ContinuousMap.mk (fun z ↦ u⁻¹ • z) (continuous_const_smul u⁻¹))), by
    change u • f.map (u⁻¹ • z₀) = x₀'
    rw [hz₀ u⁻¹, f.map_base]; exact hx₀' u⟩
  one_smul f := ext fun z ↦ by
    change (1 : C₂) • f.map ((1 : C₂)⁻¹ • z) = f.map z
    rw [inv_one, one_smul, one_smul]
  mul_smul u v f := ext fun z ↦ by
    change (u * v) • f.map ((u * v)⁻¹ • z) = u • v • f.map (v⁻¹ • u⁻¹ • z)
    rw [mul_inv_rev, mul_smul, mul_smul]

variable {hz₀ hx₀'} in
/-- The conjugation action is `(u • f)(z) = u • f(u⁻¹ • z)`. -/
theorem smul_apply (u : C₂) (f : ConjMaps hz₀ hx₀') (z : Z) :
    (u • f).map z = u • f.map (u⁻¹ • z) := rfl

/-- The conjugation action of each element of `C₂` on based maps is continuous. -/
instance : ContinuousConstSMul C₂ (ConjMaps hz₀ hx₀') where
  continuous_const_smul u := Continuous.subtype_mk
    ((continuous_postcomp (ContinuousMap.mk (fun x ↦ u • x) (continuous_const_smul u))).comp
      ((continuous_precomp (ContinuousMap.mk (fun z ↦ u⁻¹ • z) (continuous_const_smul u⁻¹))).comp
        continuous_subtypeVal)) _

end ConjMaps

/-- A family of based maps from one map on the product. -/
def conjFamily {T : Type*} [TopologicalSpace T] (F : C(T × Z, X')) (h : ∀ t, F (t, z₀) = x₀') :
    C(T, ConjMaps hz₀ hx₀') :=
  ⟨fun t ↦ ⟨F.curry t, h t⟩, F.curry.continuous.subtype_mk _⟩

/-! ## The adjoint of a smash map -/

section Adjoint

variable [ContinuousConstSMul C₂ Z] [ContinuousConstSMul C₂ X']
  {X : Type u} [TopologicalSpace X] [MulAction C₂ X] {x₀ : X} {sX : C(X × Z, X')}
  (hX : IsSmash C₂ x₀ z₀ x₀' sX)

/-- **The adjoint** `X → Map_*(Z, X')` of a smash map, `x ↦ (z ↦ sX (x, z))`. -/
def conjAdjoint : C(X, ConjMaps hz₀ hx₀') := conjFamily hz₀ hx₀' sX hX.apply_right

omit [ContinuousConstSMul C₂ Z] [ContinuousConstSMul C₂ X'] in
/-- The adjoint of a smash map sends `x` to the map `z ↦ sX (x, z)`. -/
theorem conjAdjoint_apply (x : X) (z : Z) : (conjAdjoint hz₀ hx₀' hX x).map z = sX (x, z) := rfl

/-- The adjoint is a based map of `C₂`-spaces. -/
theorem isBasedEquivariant_conjAdjoint :
    IsBasedEquivariant (conjAdjoint hz₀ hx₀' hX) x₀ (ConjMaps.const hz₀ hx₀') where
  base := ConjMaps.ext fun z ↦ hX.apply_left z
  smul u x := ConjMaps.ext fun z ↦ by
    change sX (u • x, z) = u • sX (x, u⁻¹ • z)
    rw [← hX.map_smul, smul_inv_smul]

/-! ## Maps out of `S^{bσ}` into the based maps are maps out of the smash product -/

variable {W : Type} [TopologicalSpace W] [MulAction C₂ W] {w₀ : W} {b : ℕ}
  {sY : C(RepSphere 0 b × Z, W)} (hY : IsSmash C₂ (pt 0 b) z₀ w₀ sY)

variable (b) in
/-- `(g, y, z) ↦ g y z`, before descending along `sY`. -/
def signConjPre [LocallyCompactSpace Z] :
    C(SignMaps (ConjMaps hz₀ hx₀') (ConjMaps.const hz₀ hx₀') b × (RepSphere 0 b × Z), X') :=
  ⟨fun w ↦ (w.1.1 w.2.1).map w.2.2, ConjMaps.continuous_map_apply
    (continuous_signMaps_eval (f := fun w : SignMaps (ConjMaps hz₀ hx₀')
      (ConjMaps.const hz₀ hx₀') b × (RepSphere 0 b × Z) ↦ w.1) (by fun_prop)
      (y := fun w ↦ w.2.1) (by fun_prop)) (by fun_prop)⟩

include hY in
/-- The map `(g, y, z) ↦ g y z` factors through `id × sY`, that is, it is constant on the fibres
of the smash map. -/
theorem signConjPre_factors [LocallyCompactSpace Z] :
    Function.FactorsThrough (signConjPre hz₀ hx₀' b)
      ((ContinuousMap.id (SignMaps (ConjMaps hz₀ hx₀') (ConjMaps.const hz₀ hx₀') b)).prodMap
        sY) := by
  rintro ⟨g, y, z⟩ ⟨g', y', z'⟩ hab
  simp only [ContinuousMap.prodMap_apply, ContinuousMap.id_apply, Prod.map, Prod.mk.injEq] at hab
  obtain ⟨rfl, hab⟩ := hab
  have key : ∀ y z, sY (y, z) = w₀ → (g.1 y).map z = x₀' := fun y z hw ↦ by
    rcases (hY.eq_basepoint_iff y z).1 hw with rfl | rfl
    · rw [g.2.1]; rfl
    · exact (g.1 y).map_base
  change (g.1 y).map z = (g.1 y').map z'
  by_cases hw : sY (y, z) = w₀
  · rw [key y z hw, key y' z' (hab ▸ hw)]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hY.injOn _ _ hab hw)
    rfl

variable [CompactSpace Z] [LocallyCompactSpace Z] [T2Space W]

/-- `(g, sY (y, z)) ↦ g y z`. -/
def signConjUncurried :
    C(SignMaps (ConjMaps hz₀ hx₀') (ConjMaps.const hz₀ hx₀') b × W, X') :=
  (hY.isQuotientMap_prodMap _).lift (signConjPre hz₀ hx₀' b) (signConjPre_factors hz₀ hx₀' hY)

/-- `signConjUncurried` sends `(g, sY (y, z))` to `g y z`. -/
theorem signConjUncurried_apply (g : SignMaps (ConjMaps hz₀ hx₀') (ConjMaps.const hz₀ hx₀') b)
    (y : RepSphere 0 b) (z : Z) :
    signConjUncurried hz₀ hx₀' hY (g, sY (y, z)) = (g.1 y).map z :=
  DFunLike.congr_fun ((hY.isQuotientMap_prodMap _).lift_comp (signConjPre hz₀ hx₀' b)
    (signConjPre_factors hz₀ hx₀' hY)) (g, (y, z))

variable [LocallyCompactSpace W]

/-- `F ↦ (y ↦ (z ↦ F (sY (y, z))))`. -/
def signConjBack :
    C(BasedEquivariantMaps C₂ W w₀ X' x₀',
      SignMaps (ConjMaps hz₀ hx₀') (ConjMaps.const hz₀ hx₀') b) :=
  signFamily (b := b)
    (conjFamily hz₀ hx₀' ⟨fun w : (BasedEquivariantMaps C₂ W w₀ X' x₀' × RepSphere 0 b) × Z ↦
        w.1.1.1 (sY (w.1.2, w.2)),
      (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)).eval (by fun_prop)⟩
      fun t ↦ by
        change t.1.1 (sY (t.2, z₀)) = x₀'
        rw [hY.apply_right]; exact t.1.2.1)
    (fun F ↦ ConjMaps.ext fun z ↦ by
      change F.1 (sY (pt 0 b, z)) = x₀'
      rw [hY.apply_left]; exact F.2.1)
    fun F u y ↦ ConjMaps.ext fun z ↦ by
      change F.1 (sY (u • y, z)) = u • F.1 (sY (y, u⁻¹ • z))
      rw [← F.2.2, ← hY.map_smul, smul_inv_smul]

omit [CompactSpace Z] [LocallyCompactSpace Z] [T2Space W] in
/-- `signConjBack F` sends `y` to the map `z ↦ F (sY (y, z))`. -/
theorem signConjBack_apply (F : BasedEquivariantMaps C₂ W w₀ X' x₀') (y : RepSphere 0 b) (z : Z) :
    ((signConjBack hz₀ hx₀' hY F).1 y).map z = F.1 (sY (y, z)) := rfl

/-- **The based `C₂`-maps `S^{bσ} → Map_*(Z, X')` are the based `C₂`-maps `S^{bσ} ∧ Z → X'`.** -/
def signConjHomeomorph :
    SignMaps (ConjMaps hz₀ hx₀') (ConjMaps.const hz₀ hx₀') b ≃ₜ
      BasedEquivariantMaps C₂ W w₀ X' x₀' where
  toFun g := ⟨(signConjUncurried hz₀ hx₀' hY).curry g, by
      have h := signConjUncurried_apply hz₀ hx₀' hY g (pt 0 b) z₀
      rw [hY.apply_left] at h
      exact h.trans (g.1 (pt 0 b)).map_base,
    fun u w ↦ by
      obtain ⟨⟨y, z⟩, rfl⟩ := hY.surjective w
      change signConjUncurried hz₀ hx₀' hY (g, u • sY (y, z)) =
        u • signConjUncurried hz₀ hx₀' hY (g, sY (y, z))
      rw [← hY.map_smul, signConjUncurried_apply, signConjUncurried_apply, g.2.2,
        ConjMaps.smul_apply, inv_smul_smul]⟩
  invFun := signConjBack hz₀ hx₀' hY
  left_inv g := Subtype.ext <| ContinuousMap.ext fun y ↦ ConjMaps.ext fun z ↦
    signConjUncurried_apply hz₀ hx₀' hY g y z
  right_inv F := Subtype.ext <| ContinuousMap.ext fun w ↦ by
    obtain ⟨⟨y, z⟩, rfl⟩ := hY.surjective w
    exact signConjUncurried_apply hz₀ hx₀' hY _ y z
  continuous_toFun := (signConjUncurried hz₀ hx₀' hY).curry.continuous.subtype_mk _
  continuous_invFun := (signConjBack hz₀ hx₀' hY).continuous

/-- Under `signConjHomeomorph`, a map `g` goes to `sY (y, z) ↦ g y z`. -/
theorem signConjHomeomorph_apply (g : SignMaps (ConjMaps hz₀ hx₀') (ConjMaps.const hz₀ hx₀') b)
    (y : RepSphere 0 b) (z : Z) :
    (signConjHomeomorph hz₀ hx₀' hY g).1 (sY (y, z)) = (g.1 y).map z :=
  signConjUncurried_apply hz₀ hx₀' hY g y z

/-- **The map induced by the adjoint is `f ↦ f ∧ id_Z`.** -/
theorem signConjHomeomorph_signMapsMap [T2Space Z] (f : SignMaps X x₀ b) :
    signConjHomeomorph hz₀ hx₀' hY
        (signMapsMap (isBasedEquivariant_conjAdjoint hz₀ hx₀' hX) b f) = smashRight hX hY f :=
  Subtype.ext <| ContinuousMap.ext fun w ↦ by
    obtain ⟨⟨y, z⟩, rfl⟩ := hY.surjective w
    exact (signConjHomeomorph_apply hz₀ hx₀' hY _ y z).trans (smashRight_apply hX hY f y z).symm

end Adjoint

/-! ## Without the action: based maps out of `S^σ` are loops -/

section SignLoop

/-- The evaluation `(s, ω) ↦ ω s` of a loop on the interval. -/
def loopEval : C((Fin 1 → I) × Ω^ (Fin 1) X' x₀', X') :=
  ⟨fun w ↦ w.2 w.1, (continuous_subtypeVal.comp continuous_snd).eval continuous_fst⟩

omit [MulAction C₂ X'] in
/-- A loop sends the boundary of the interval to the base point. -/
theorem loopEval_boundary (s : Fin 1 → I) (hs : s ∈ Cube.boundary (Fin 1))
    (ω : Ω^ (Fin 1) X' x₀') : loopEval (s, ω) = x₀' := ω.2 s hs

/-- **Based maps out of `S^σ` are loops**, along the cube map of `S^σ`. -/
def signLoopHomeomorph :
    ConjMaps (pt_mem_fixedPoints (m := 0) (n := 1)) hx₀' ≃ₜ Ω^ (Fin 1) X' x₀' where
  toFun f := ⟨f.map.comp (repCube 1), fun s hs ↦ by
    change f.map (repCube 1 s) = x₀'
    rw [repCube_boundary 1 s hs]; exact f.map_base⟩
  invFun := conjFamily _ hx₀' ⟨fun w : Ω^ (Fin 1) X' x₀' × RepSphere 0 1 ↦
      descendFun x₀' loopEval w.2 w.1,
    (continuous_descendFun x₀' loopEval loopEval_boundary).comp continuous_swap⟩
    fun ω ↦ descendFun_pt x₀' loopEval ω
  left_inv f := ConjMaps.ext fun y ↦ by
    change descendFun x₀' loopEval y _ = f.map y
    by_cases hy : y = pt 0 1
    · rw [hy, descendFun_pt, f.map_base]
    · obtain ⟨s, rfl⟩ := exists_repCube_eq 1 y hy
      exact descendFun_repCube x₀' loopEval loopEval_boundary s _
  right_inv ω := Subtype.ext <| ContinuousMap.ext fun s ↦
    descendFun_repCube x₀' loopEval loopEval_boundary s ω
  continuous_toFun := Continuous.subtype_mk
    ((continuous_precomp (repCube 1)).comp continuous_subtypeVal) _
  continuous_invFun := ContinuousMap.continuous _

/-- The loop of a based map on `S^σ` is the map after the cube map. -/
theorem signLoopHomeomorph_apply (f : ConjMaps (pt_mem_fixedPoints (m := 0) (n := 1)) hx₀')
    (s : Fin 1 → I) : signLoopHomeomorph hx₀' f s = f.map (repCube 1 s) := rfl

end SignLoop

/-! ## Evaluating a generalized loop on the sphere `S^{bσ}` -/

section SphereEval

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {b : ℕ}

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

/-! ## Based maps out of `S^{cσ}` are `c`-fold loops -/

section ConjSphere

variable {X : Type u} [TopologicalSpace X] [MulAction C₂ X] {x₀ : X}
  (hx₀ : x₀ ∈ fixedPoints C₂ X) (c : ℕ)

local notation "hS" => pt_mem_fixedPoints (m := 0) (n := c)

/-- **Based maps out of `S^{cσ}` are `c`-fold loops**, along the cube map `I^c → S^{cσ}`: a based
map `f` goes to `f ∘ repCube`, and a loop `γ` to the map `y ↦ sphereEval (y, γ)` that it induces on
the quotient of the cube by its boundary. -/
def conjSphereHomeomorph : ConjMaps hS hx₀ ≃ₜ Ω^ (Fin c) X x₀ where
  toFun f := ⟨f.map.comp (repCube c), fun s hs ↦ by
    change f.map (repCube c s) = x₀
    rw [repCube_boundary c s hs]; exact f.map_base⟩
  invFun := conjFamily _ hx₀ ⟨fun w : Ω^ (Fin c) X x₀ × RepSphere 0 c ↦ sphereEval c (w.2, w.1),
    (sphereEval c).continuous.comp continuous_swap⟩ fun γ ↦ sphereEval_pt γ
  left_inv f := ConjMaps.ext fun y ↦ by
    change sphereEval c (y, _) = f.map y
    by_cases hy : y = pt 0 c
    · rw [hy, sphereEval_pt, f.map_base]
    · obtain ⟨s, rfl⟩ := exists_repCube_eq c y hy
      exact sphereEval_repCube s _
  right_inv γ := Subtype.ext <| ContinuousMap.ext fun s ↦ sphereEval_repCube s γ
  continuous_toFun := Continuous.subtype_mk
    ((continuous_precomp (repCube c)).comp continuous_subtypeVal) _
  continuous_invFun := ContinuousMap.continuous _

/-- The loop of a based map on `S^{cσ}` is the map after the cube map. -/
lemma conjSphereHomeomorph_apply (f : ConjMaps hS hx₀) (s : Fin c → I) :
    conjSphereHomeomorph hx₀ c f s = f.map (repCube c s) := rfl

/-- The constant map on `S^{cσ}` is the constant loop. -/
lemma conjSphereHomeomorph_const :
    conjSphereHomeomorph hx₀ c (ConjMaps.const hS hx₀) = GenLoop.const := rfl

end ConjSphere

end AtlasOfSpheres
