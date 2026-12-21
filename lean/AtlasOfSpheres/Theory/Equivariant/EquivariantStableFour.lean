module

public import AtlasOfSpheres.ForMathlib.Algebra.Exact.Coprod
public import AtlasOfSpheres.Theory.Equivariant.EquivariantHopfLift
public import AtlasOfSpheres.Theory.Equivariant.EquivariantStableThree

/-!
# The extension in the weights `4, 8, 12, …` splits

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `C₂` act trivially on `X` and write `M_b = Map_*(S^{bσ}, X)^{C₂}`. The fibre sequence
`Ω⁴X → M_4 → M_3` of `EquivariantFibration.lean` gives an exact sequence

$$\pi_N(\Omega^4 X) \xrightarrow{\ i_4\ } \pi_N(M_4) \xrightarrow{\ r\ } \pi_N(M_3),$$

and the question is whether it splits. The lift `Λ` of `EquivariantHopfLift.lean` answers it:
`r ∘ Λ` is the map `i₃ : π_N(Ω³X) → π_N(M_3)` induced by the inclusion of the fibre one step
lower, and the classes `Λ(a)` have order at most two. In Lean `i₃` and `i₄` are
`signFiberMapHom … 2` and `signFiberMapHom … 3`, and `r` is `signRestrictHom … 3`.

## Main results

* `exists_section_signRestrictHom_three`: **if `i₃` is surjective and every element of its kernel
  is a square, then `r` has a section** (a homomorphism `t` with `r ∘ t = id`).
* `injective_signFiberMapHom_three`: if `i₃` is surjective one degree higher, then `i₄` is
  injective.
* `nonempty_mulEquiv_signMaps_four`: under the three hypotheses, and for an index type `N` with
  at least two elements, **`π_N(M_4) ≅ π_N(M_3) × π_N(Ω⁴X)`**;
  `nonempty_mulEquiv_signMaps_four_ker` without the third hypothesis, with the kernel of `r` as
  the second factor.
* The same four statements for the weight `2k + 2` with odd `k`, that is for `4, 8, 12, …`, of
  which the four above are the case `k = 1`: `exists_section_signRestrictHom_of_odd`,
  `injective_signFiberMapHom_two_mul_add_one` (for every `k`), `nonempty_mulEquiv_signMaps_of_odd`
  and `nonempty_mulEquiv_signMaps_of_odd_ker`.

The sphere `X = Sᵖ` is drawn in `EquivariantStemOne.lean`: there the three hypotheses are checked,
and the stable stem `π^{C₂}_{1,4} ≅ ℤ/2 × ℤ/2` follows (`c2StablePi_one_four`).

## Generality

The statements are for every space `X` with the trivial action of `C₂`, every base point and
every finite index type `N` (nonempty; with two elements where the group has to be commutative),
and for `M_{2k+2}` and `M_{2k+1}` with odd `k`; the lift `Λ` has order two only for odd `k`
(`hopfLiftHom_mul_self`), so the proof says nothing in the weights `6, 10, …`.

## References

No source was read for the proof, which is ours.
-/

@[expose] public section

open MulAction Topology ContinuousMap Set TauCeti
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

open RepSphere

universe u

/-! ## The splitting, for a space with trivial action -/

section Splitting

variable {X : Type u} [TopologicalSpace X] [MulAction C₂ X] [ContinuousConstSMul C₂ X] {x₀ : X}
  (hx₀ : x₀ ∈ fixedPoints C₂ X) (htriv : ∀ (g : C₂) (z : X), g • z = z)
  {N : Type*} [Finite N] [DecidableEq N] [Nonempty N]

/-- The restriction to the equator on homotopy groups, `π_N(M_{b+1}) → π_N(M_b)`, as a
homomorphism. -/
def signRestrictHom (b : ℕ) :
    EquivariantHomotopyGroup C₂ (RepSphere 0 (b + 1)) (pt 0 (b + 1)) X x₀ N hx₀ →*
      EquivariantHomotopyGroup C₂ (RepSphere 0 b) (pt 0 b) X x₀ N hx₀ :=
  HomotopyGroup.mapHom (restrictEquator b) rfl

omit [Finite N] [ContinuousConstSMul C₂ X] in
/-- The value of `signRestrictHom`. -/
lemma signRestrictHom_apply (b : ℕ)
    (a : EquivariantHomotopyGroup C₂ (RepSphere 0 (b + 1)) (pt 0 (b + 1)) X x₀ N hx₀) :
    signRestrictHom (N := N) hx₀ b a = HomotopyGroup.map (restrictEquator b) rfl a := rfl

/-- **Exactness of groups at `π_N(M_{b+1})`**: the sequence
`π_N(Ω^{b+1}X) → π_N(M_{b+1}) → π_N(M_b)` is exact. -/
theorem mulExact_signFiberMapHom_signRestrictHom (b : ℕ) :
    Function.MulExact (signFiberMapHom (N := N) hx₀ b) (signRestrictHom (N := N) hx₀ b) :=
  (isFiberSequence_restrictEquator hx₀ b).mulExact_incl_proj (signFiberIncl_const hx₀ b)

omit [Finite N] in
/-- The restriction of a lifted class is its image under the inclusion of the fibre. -/
theorem signRestrictHom_hopfLiftHom (k : ℕ)
    (a : HomotopyGroup N (Ω^ (Fin (2 * k + 1)) X x₀) GenLoop.const) :
    signRestrictHom (N := N) (fun g ↦ htriv g x₀) (2 * k + 1) (hopfLiftHom htriv k a) =
      signFiberMapHom (N := N) (fun g ↦ htriv g x₀) (2 * k) a :=
  DFunLike.congr_fun (mapHom_restrictEquator_comp_hopfLiftHom htriv k) a

omit [Finite N] in
/-- **For odd `k`, the restriction `π_N(M_{2k+2}) → π_N(M_{2k+1})` has a section, if the inclusion
`i : π_N(Ω^{2k+1}X) → π_N(M_{2k+1})` of the fibre is surjective and every element of its kernel
is a square.** Proof: the lift `Λ` satisfies `r ∘ Λ = i` (`signRestrictHom_hopfLiftHom`) and
`Λ(c · c) = Λ(c)² = 1` (`hopfLiftHom_mul_self`), so `Λ` vanishes on the kernel of `i` and
descends along the surjection `i` to a homomorphism `t` with `t ∘ i = Λ`; then `r ∘ t ∘ i = i`,
and `i` is surjective. -/
theorem exists_section_signRestrictHom_of_odd {k : ℕ} (hk : Odd k)
    (hsurj : Function.Surjective (signFiberMapHom (N := N) (fun g ↦ htriv g x₀) (2 * k)))
    (hker : ∀ a, signFiberMapHom (N := N) (fun g ↦ htriv g x₀) (2 * k) a = 1 → ∃ c, a = c * c) :
    ∃ t : EquivariantHomotopyGroup C₂ (RepSphere 0 (2 * k + 1)) (pt 0 (2 * k + 1)) X x₀ N
          (fun g ↦ htriv g x₀) →*
        EquivariantHomotopyGroup C₂ (RepSphere 0 (2 * k + 1 + 1)) (pt 0 (2 * k + 1 + 1)) X x₀ N
          (fun g ↦ htriv g x₀),
      ∀ c, signRestrictHom (N := N) (fun g ↦ htriv g x₀) (2 * k + 1) (t c) = c := by
  refine ⟨(signFiberMapHom (N := N) (fun g ↦ htriv g x₀) (2 * k)).liftOfRightInverse
    (Function.surjInv hsurj) (Function.rightInverse_surjInv hsurj)
    ⟨hopfLiftHom htriv k, fun a ha ↦ ?_⟩, fun c ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := hker a (MonoidHom.mem_ker.1 ha)
    rw [MonoidHom.mem_ker, map_mul, hopfLiftHom_mul_self htriv k hk]
  · obtain ⟨a, rfl⟩ := hsurj c
    rw [MonoidHom.liftOfRightInverse_comp_apply]
    exact signRestrictHom_hopfLiftHom htriv k a

/-- **The inclusion of the fibre `π_N(Ω^{2k+2}X) → π_N(M_{2k+2})` is injective, if
`i : π_{N+1}(Ω^{2k+1}X) → π_{N+1}(M_{2k+1})` is surjective**, for every `k`. Proof: then the
restriction `π_{N+1}(M_{2k+2}) → π_{N+1}(M_{2k+1})` is surjective, since `i = r ∘ Λ`
(`signRestrictHom_hopfLiftHom`), and a surjective projection makes the inclusion of the fibre
injective one degree down (`TauCeti.IsFiberSequence.injective_map_incl_of_surjective_map_proj`). -/
theorem injective_signFiberMapHom_two_mul_add_one (k : ℕ)
    (hsurj' : Function.Surjective
      (signFiberMapHom (N := Option N) (fun g ↦ htriv g x₀) (2 * k))) :
    Function.Injective (signFiberMapHom (N := N) (fun g ↦ htriv g x₀) (2 * k + 1)) := by
  have S := isFiberSequence_restrictEquator (fun g ↦ htriv g x₀) (2 * k + 1)
  refine S.injective_map_incl_of_surjective_map_proj_of_equiv (Equiv.refl _)
    (signFiberIncl_const _ (2 * k + 1)) fun c ↦ ?_
  obtain ⟨a, rfl⟩ := hsurj' c
  exact ⟨hopfLiftHom htriv k a, signRestrictHom_hopfLiftHom htriv k a⟩

omit [Finite N] in
/-- **`r : π_N(M_4) → π_N(M_3)` has a section, if `i₃ = signFiberMapHom … 2` is surjective and
every element of its kernel is a square**: the case `k = 1` of
`exists_section_signRestrictHom_of_odd`. -/
theorem exists_section_signRestrictHom_three
    (hsurj : Function.Surjective (signFiberMapHom (N := N) (fun g ↦ htriv g x₀) 2))
    (hker : ∀ a, signFiberMapHom (N := N) (fun g ↦ htriv g x₀) 2 a = 1 → ∃ c, a = c * c) :
    ∃ t : EquivariantHomotopyGroup C₂ (RepSphere 0 3) (pt 0 3) X x₀ N (fun g ↦ htriv g x₀) →*
        EquivariantHomotopyGroup C₂ (RepSphere 0 4) (pt 0 4) X x₀ N (fun g ↦ htriv g x₀),
      ∀ c, signRestrictHom (N := N) (fun g ↦ htriv g x₀) 3 (t c) = c :=
  exists_section_signRestrictHom_of_odd htriv odd_one hsurj hker

/-- **`i₄ = signFiberMapHom … 3 : π_N(Ω⁴X) → π_N(M_4)` is injective, if
`i₃ : π_{N+1}(Ω³X) → π_{N+1}(M_3)` is surjective**: the case `k = 1` of
`injective_signFiberMapHom_two_mul_add_one`. -/
theorem injective_signFiberMapHom_three
    (hsurj' : Function.Surjective (signFiberMapHom (N := Option N) (fun g ↦ htriv g x₀) 2)) :
    Function.Injective (signFiberMapHom (N := N) (fun g ↦ htriv g x₀) 3) :=
  injective_signFiberMapHom_two_mul_add_one htriv 1 hsurj'

variable [Nontrivial N]

omit [Finite N] in
/-- **For odd `k`, `π_N(M_{2k+2}) ≅ π_N(M_{2k+1}) × \ker(r)`, if `i` is surjective with only
squares in its kernel**, for an index type `N` with at least two elements. Proof: `r` has a
section (`exists_section_signRestrictHom_of_odd`), and `π_N(M_{2k+2})` is commutative. -/
theorem nonempty_mulEquiv_signMaps_of_odd_ker {k : ℕ} (hk : Odd k)
    (hsurj : Function.Surjective (signFiberMapHom (N := N) (fun g ↦ htriv g x₀) (2 * k)))
    (hker : ∀ a, signFiberMapHom (N := N) (fun g ↦ htriv g x₀) (2 * k) a = 1 → ∃ c, a = c * c) :
    Nonempty (EquivariantHomotopyGroup C₂ (RepSphere 0 (2 * k + 1)) (pt 0 (2 * k + 1)) X x₀ N
          (fun g ↦ htriv g x₀) ×
        (signRestrictHom (N := N) (fun g ↦ htriv g x₀) (2 * k + 1)).ker ≃*
      EquivariantHomotopyGroup C₂ (RepSphere 0 (2 * k + 1 + 1)) (pt 0 (2 * k + 1 + 1)) X x₀ N
        (fun g ↦ htriv g x₀)) := by
  obtain ⟨t, ht⟩ := exists_section_signRestrictHom_of_odd htriv hk hsurj hker
  exact ⟨MulEquiv.ofBijective _ (MonoidHom.bijective_coprod_of_mulExact t
    (signRestrictHom (N := N) (fun g ↦ htriv g x₀) (2 * k + 1)).ker.subtype
    (signRestrictHom (N := N) (fun g ↦ htriv g x₀) (2 * k + 1)) Subtype.val_injective
    (fun y ↦ ⟨fun h ↦ ⟨⟨y, h⟩, rfl⟩, by rintro ⟨k, rfl⟩; exact k.2⟩)
    ⟨fun a b h ↦ by simpa only [Function.comp_apply, ht] using h, fun c ↦ ⟨c, ht c⟩⟩)⟩

/-- **For odd `k` the extension splits: `π_N(M_{2k+2}) ≅ π_N(M_{2k+1}) × π_N(Ω^{2k+2}X)`**, if
`i : π_N(Ω^{2k+1}X) → π_N(M_{2k+1})` is surjective with only squares in its kernel, and
surjective also one degree higher; `N` has at least two elements. Proof: `r` has a section
(`exists_section_signRestrictHom_of_odd`), the next inclusion of the fibre is injective
(`injective_signFiberMapHom_two_mul_add_one`), the sequence
`π_N(Ω^{2k+2}X) → π_N(M_{2k+2}) → π_N(M_{2k+1})` is exact, and `π_N(M_{2k+2})` is commutative. -/
theorem nonempty_mulEquiv_signMaps_of_odd {k : ℕ} (hk : Odd k)
    (hsurj : Function.Surjective (signFiberMapHom (N := N) (fun g ↦ htriv g x₀) (2 * k)))
    (hker : ∀ a, signFiberMapHom (N := N) (fun g ↦ htriv g x₀) (2 * k) a = 1 → ∃ c, a = c * c)
    (hsurj' : Function.Surjective
      (signFiberMapHom (N := Option N) (fun g ↦ htriv g x₀) (2 * k))) :
    Nonempty (EquivariantHomotopyGroup C₂ (RepSphere 0 (2 * k + 1)) (pt 0 (2 * k + 1)) X x₀ N
          (fun g ↦ htriv g x₀) ×
        HomotopyGroup N (Ω^ (Fin (2 * k + 1 + 1)) X x₀) GenLoop.const ≃*
      EquivariantHomotopyGroup C₂ (RepSphere 0 (2 * k + 1 + 1)) (pt 0 (2 * k + 1 + 1)) X x₀ N
        (fun g ↦ htriv g x₀)) := by
  obtain ⟨t, ht⟩ := exists_section_signRestrictHom_of_odd htriv hk hsurj hker
  exact ⟨MulEquiv.ofBijective _ (MonoidHom.bijective_coprod_of_mulExact t
    (signFiberMapHom (N := N) (fun g ↦ htriv g x₀) (2 * k + 1))
    (signRestrictHom (N := N) (fun g ↦ htriv g x₀) (2 * k + 1))
    (injective_signFiberMapHom_two_mul_add_one htriv k hsurj')
    (mulExact_signFiberMapHom_signRestrictHom _ (2 * k + 1))
    ⟨fun a b h ↦ by simpa only [Function.comp_apply, ht] using h, fun c ↦ ⟨c, ht c⟩⟩)⟩

omit [Finite N] in
/-- **`π_N(M_4) ≅ π_N(M_3) × \ker(r)`, if `i₃` is surjective with only squares in its kernel**:
the case `k = 1` of `nonempty_mulEquiv_signMaps_of_odd_ker`. -/
theorem nonempty_mulEquiv_signMaps_four_ker
    (hsurj : Function.Surjective (signFiberMapHom (N := N) (fun g ↦ htriv g x₀) 2))
    (hker : ∀ a, signFiberMapHom (N := N) (fun g ↦ htriv g x₀) 2 a = 1 → ∃ c, a = c * c) :
    Nonempty (EquivariantHomotopyGroup C₂ (RepSphere 0 3) (pt 0 3) X x₀ N (fun g ↦ htriv g x₀) ×
        (signRestrictHom (N := N) (fun g ↦ htriv g x₀) 3).ker ≃*
      EquivariantHomotopyGroup C₂ (RepSphere 0 4) (pt 0 4) X x₀ N (fun g ↦ htriv g x₀)) :=
  nonempty_mulEquiv_signMaps_of_odd_ker htriv odd_one hsurj hker

/-- **The extension splits: `π_N(M_4) ≅ π_N(M_3) × π_N(Ω⁴X)`**, if `i₃ : π_N(Ω³X) → π_N(M_3)` is
surjective with only squares in its kernel, and surjective also one degree higher: the case
`k = 1` of `nonempty_mulEquiv_signMaps_of_odd`. -/
theorem nonempty_mulEquiv_signMaps_four
    (hsurj : Function.Surjective (signFiberMapHom (N := N) (fun g ↦ htriv g x₀) 2))
    (hker : ∀ a, signFiberMapHom (N := N) (fun g ↦ htriv g x₀) 2 a = 1 → ∃ c, a = c * c)
    (hsurj' : Function.Surjective (signFiberMapHom (N := Option N) (fun g ↦ htriv g x₀) 2)) :
    Nonempty (EquivariantHomotopyGroup C₂ (RepSphere 0 3) (pt 0 3) X x₀ N (fun g ↦ htriv g x₀) ×
        HomotopyGroup N (Ω^ (Fin 4) X x₀) GenLoop.const ≃*
      EquivariantHomotopyGroup C₂ (RepSphere 0 4) (pt 0 4) X x₀ N (fun g ↦ htriv g x₀)) :=
  nonempty_mulEquiv_signMaps_of_odd htriv odd_one hsurj hker hsurj'

end Splitting

end AtlasOfSpheres
