module

public import AtlasOfSpheres.Theory.Equivariant.EquivariantCompression
public import AtlasOfSpheres.Theory.Equivariant.SphereLoopMap

/-!
# Loops of a `C₂`-space as a `C₂`-space

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The generalized loops `Ωᴷ X'` at a fixed point of a `C₂`-space, with the action on the values
(`FixedLoops`), and the exchange of the two mapping spaces: the based `C₂`-maps `S^{bσ} → Ωᴷ X'`
are the generalized loops of the based `C₂`-maps `S^{bσ} → X'` (`signLoopsHomeomorph`). With it a
map `X → Ωᴷ X'` of `C₂`-spaces induces a map `Map_*(S^{bσ}, X)^{C₂} → Ωᴷ Map_*(S^{bσ}, X')^{C₂}`,
to which `EquivariantCompression.lean` applies.
-/

@[expose] public section

open MulAction Topology ContinuousMap Set TauCeti
open scoped unitInterval Topology.Homotopy

namespace AtlasOfSpheres

open RepSphere

universe u

section Loops

variable {X' : Type u} [TopologicalSpace X'] [MulAction C₂ X'] {x₀' : X'}

/-- The generalized loops at a fixed point of a `C₂`-space; the group acts on the values. -/
def FixedLoops (_ : x₀' ∈ fixedPoints C₂ X') (K : Type) : Type u := Ω^ K X' x₀'

variable (hx₀' : x₀' ∈ fixedPoints C₂ X') {K : Type}

namespace FixedLoops

/-- The space of loops at a fixed point carries the subspace topology of the loops. -/
instance : TopologicalSpace (FixedLoops hx₀' K) :=
  inferInstanceAs (TopologicalSpace (Ω^ K X' x₀'))

variable {hx₀'} in
/-- A loop at the fixed point. -/
def loop (ω : FixedLoops hx₀' K) : Ω^ K X' x₀' := ω

/-- The constant loop. -/
def const (K : Type) : FixedLoops hx₀' K := (GenLoop.const : Ω^ K X' x₀')

variable [ContinuousConstSMul C₂ X']

/-- `C₂` acts on the loops at a fixed point by acting on the target pointwise. -/
instance : MulAction C₂ (FixedLoops hx₀' K) where
  smul u ω := (⟨(ContinuousMap.mk (fun x ↦ u • x) (continuous_const_smul u)).comp ω.loop.1,
    fun s hs ↦ by
      change u • ω.loop.1 s = x₀'
      rw [ω.loop.2 s hs]; exact hx₀' u⟩ : Ω^ K X' x₀')
  one_smul ω := Subtype.ext <| ContinuousMap.ext fun s ↦ one_smul C₂ (ω.loop.1 s)
  mul_smul u v ω := Subtype.ext <| ContinuousMap.ext fun s ↦ mul_smul u v (ω.loop.1 s)

variable {hx₀'} in
/-- The action of `u` on a loop acts by `u` on each of its values. -/
theorem smul_apply (u : C₂) (ω : FixedLoops hx₀' K) (s : I^K) :
    (u • ω).loop s = u • ω.loop s := rfl

/-- The action of `C₂` on the loops at a fixed point is continuous. -/
instance : ContinuousConstSMul C₂ (FixedLoops hx₀' K) where
  continuous_const_smul u := Continuous.subtype_mk
    ((continuous_postcomp (ContinuousMap.mk (fun x ↦ u • x) (continuous_const_smul u))).comp
      continuous_subtypeVal) _

/-- The constant loop is a fixed point of the action of `C₂`. -/
theorem const_mem_fixedPoints : const hx₀' K ∈ fixedPoints C₂ (FixedLoops hx₀' K) := fun u ↦
  Subtype.ext <| ContinuousMap.ext fun _ ↦ hx₀' u

omit [ContinuousConstSMul C₂ X'] in
variable {hx₀'} in
/-- Evaluating a continuous family of loops at a continuous family of parameters is continuous. -/
theorem continuous_loop_apply {T : Type*} [TopologicalSpace T] [Finite K]
    {ω : T → FixedLoops hx₀' K} (hω : Continuous ω) {s : T → I^K} (hs : Continuous s) :
    Continuous fun t ↦ (ω t).loop (s t) :=
  (continuous_subtypeVal.comp hω).eval hs

end FixedLoops

/-- A family of loops from one map on the product. -/
def loopFamily {T : Type*} [TopologicalSpace T] (F : C(T × (I^K), X'))
    (h : ∀ t, ∀ s ∈ Cube.boundary K, F (t, s) = x₀') : C(T, FixedLoops hx₀' K) :=
  ⟨fun t ↦ (⟨F.curry t, h t⟩ : Ω^ K X' x₀'), F.curry.continuous.subtype_mk _⟩

/-- The same into the generalized loops of any space. -/
def genLoopFamily {M : Type*} [TopologicalSpace M] {m₀ : M} {T : Type*} [TopologicalSpace T]
    (F : C(T × (I^K), M)) (h : ∀ t, ∀ s ∈ Cube.boundary K, F (t, s) = m₀) : C(T, Ω^ K M m₀) :=
  ⟨fun t ↦ ⟨F.curry t, h t⟩, F.curry.continuous.subtype_mk _⟩

variable [ContinuousConstSMul C₂ X'] [Finite K]

/-- `(g, s) ↦ (y ↦ g y s)`. -/
noncomputable def signLoopsEval (b : ℕ) :
    C(SignMaps (FixedLoops hx₀' K) (FixedLoops.const hx₀' K) b × (I^K), SignMaps X' x₀' b) :=
  signFamily (b := b)
    ⟨fun z : (SignMaps (FixedLoops hx₀' K) (FixedLoops.const hx₀' K) b × (I^K)) × RepSphere 0 b ↦
      (z.1.1.1 z.2).loop z.1.2, FixedLoops.continuous_loop_apply
        (continuous_signMaps_eval (f := fun z : (SignMaps (FixedLoops hx₀' K)
          (FixedLoops.const hx₀' K) b × (I^K)) × RepSphere 0 b ↦ z.1.1) (by fun_prop)
          (y := fun z ↦ z.2) (by fun_prop)) (by fun_prop)⟩
    (fun z ↦ congrArg (fun ω : FixedLoops hx₀' K ↦ ω.loop z.2) z.1.2.1)
    fun z u y ↦ congrArg (fun ω : FixedLoops hx₀' K ↦ ω.loop z.2) (z.1.2.2 u y)

/-- `(h, y) ↦ (s ↦ h s y)`. -/
noncomputable def signLoopsCoeval (b : ℕ) :
    C(Ω^ K (SignMaps X' x₀' b) (BasedEquivariantMaps.const hx₀') × RepSphere 0 b,
      FixedLoops hx₀' K) :=
  loopFamily hx₀' ⟨fun w : (Ω^ K (SignMaps X' x₀' b) (BasedEquivariantMaps.const hx₀') ×
      RepSphere 0 b) × (I^K) ↦ (w.1.1 w.2).1 w.1.2,
    continuous_signMaps_eval (f := fun w : (Ω^ K (SignMaps X' x₀' b)
        (BasedEquivariantMaps.const hx₀') × RepSphere 0 b) × (I^K) ↦ w.1.1 w.2)
      ((continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)).eval continuous_snd)
      (y := fun w ↦ w.1.2) (by fun_prop)⟩
    fun w s hs ↦ congrArg (fun f : SignMaps X' x₀' b ↦ f.1 w.2) (w.1.2 s hs)

/-- **Loops of maps are maps into loops**: the based `C₂`-maps `S^{bσ} → Ωᴷ X'` are the
generalized loops of the based `C₂`-maps `S^{bσ} → X'`. -/
noncomputable def signLoopsHomeomorph (b : ℕ) :
    SignMaps (FixedLoops hx₀' K) (FixedLoops.const hx₀' K) b ≃ₜ
      Ω^ K (SignMaps X' x₀' b) (BasedEquivariantMaps.const hx₀') where
  toFun g := ⟨(signLoopsEval hx₀' b).curry g, fun s hs ↦ Subtype.ext <| ContinuousMap.ext fun y ↦
    (g.1 y).loop.2 s hs⟩
  invFun h := ⟨(signLoopsCoeval hx₀' b).curry h,
    Subtype.ext <| ContinuousMap.ext fun s ↦ (h s).2.1,
    fun u y ↦ Subtype.ext <| ContinuousMap.ext fun s ↦ (h s).2.2 u y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (signLoopsEval hx₀' b).curry.continuous.subtype_mk _
  continuous_invFun := (signLoopsCoeval hx₀' b).curry.continuous.subtype_mk _

/-- Under `signLoopsHomeomorph`, a sign map `g` goes to the family of loops whose value at `s` and
`y` is `(g y).loop s`. -/
theorem signLoopsHomeomorph_apply (b : ℕ)
    (g : SignMaps (FixedLoops hx₀' K) (FixedLoops.const hx₀' K) b) (s : I^K) (y : RepSphere 0 b) :
    (signLoopsHomeomorph hx₀' b g s).1 y = (g.1 y).loop s := rfl

end Loops

end AtlasOfSpheres
