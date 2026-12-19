import AtlasOfSpheres.ForMathlib.Algebra.Exact.Coprod
import AtlasOfSpheres.Theory.Equivariant.EquivariantHopfLift
import AtlasOfSpheres.Theory.Equivariant.EquivariantStableThree

/-!
# The extension in the weights `4, 8, 12, …` splits: the `C₂`-equivariant stable stem `π_{1,4}`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `C₂` act trivially on `X` and write `M_b = Map_*(S^{bσ}, X)^{C₂}`. The fibre sequence
`Ω⁴X → M_4 → M_3` of `EquivariantFibration.lean` gives an exact sequence

$$\pi_N(\Omega^4 X) \xrightarrow{\ i_4\ } \pi_N(M_4) \xrightarrow{\ r\ } \pi_N(M_3),$$

and the question is whether it splits. The lift `Λ` of `EquivariantHopfLift.lean` answers it:
`r ∘ Λ` is the map `i₃ : π_N(Ω³X) → π_N(M_3)` induced by the inclusion of the fibre one step
lower, and the classes `Λ(a)` have order at most two.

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
* `c2Pi_zero_four_succ`: **`π^{C₂}_{p+1,4}(S^{p,0}) ≅ ℤ/2 × ℤ/2` for `p ≥ 5`**, and
  `c2StablePi_one_four`: **the stable stem `π^{C₂}_{1,4} ≅ ℤ/2 × ℤ/2`** (Araki–Iriye write
  `π^S_{4,-3}`): the cohomotopy group `[Σ^{p-2} RP³, Sᵖ]`, an extension of
  `π^{C₂}_{0,3} = ℤ/2` by `π_{p+1}(Sᵖ) = ℤ/2`, which splits.
* `c2Pi_zero_four_add_two` and `c2StablePi_two_four`: one degree higher the extension splits as
  well: `π^{C₂}_{2,4} ≅ ℤ/2 × K`, where `K` is the image of `π_{p+2}(Sᵖ)`.

## Generality

The first four statements are for every space `X` with the trivial action of `C₂`, every base
point and every finite index type `N` (nonempty; with two elements where the group has to be
commutative), and for `M_{2k+2}` and `M_{2k+1}` with odd `k`; the lift `Λ` has order two only
for odd `k` (`hopfLiftHom_mul_self`), so the proof says nothing in the weights `6, 10, …`. For the
sphere the statements are drawn in weight `4` only. The sphere `Sᵖ` enters through three values:
`π_{p-1}(Sᵖ) = 0`, `π_p(Sᵖ) = ℤ` and `π_{p+1}(Sᵖ) = ℤ/2`.

## What is missing in the weights `4j`, `j ≥ 2`

For `X = Sᵖ` and the weight `4j`, the hypotheses `hsurj` and `hker` of
`nonempty_mulEquiv_signMaps_of_odd` (`k = 2j - 1`) at the index type with `p - 4j + 1` elements
follow from what is in Lean (`EquivariantSignDegree.lean`: `π^{C₂}_{p-1,4j-2}(S^{p,0}) = 0`, and
`π_p(Sᵖ) ≅ ℤ → π^{C₂}_{p,4j-1}(S^{p,0}) ≅ ℤ/2` is onto), but they are not drawn here. The third,
`hsurj'`, says that `π_{p+1}(Sᵖ) → π^{C₂}_{p+1,4j-1}(S^{p,0})` is onto; by exactness that holds if
the restriction `π^{C₂}_{p+1,4j-1}(S^{p,0}) → π^{C₂}_{p,4j-2}(S^{p,0}) ≅ ℤ` is trivial, for instance
if `π^{C₂}_{p+1,4j-1}(S^{p,0})` is a torsion group. That is not in Lean for `j ≥ 2`.

## What is missing for `π^{C₂}_{2,4}`

Two statements, neither in Lean: the second stable stem `π_{p+2}(Sᵖ) ≅ ℤ/2`, and that
`π_{p+2}(Sᵖ) → π^{C₂}_{p+2,4}(S^{p,0})` is injective, for which it is enough that
`π_{p+2}(Sᵖ) → π^{C₂}_{p+2,3}(S^{p,0})` is surjective (`injective_signFiberMapHom_three`).

## References

No source was read for the proof, which is ours. The value `(ℤ/2)²` is the atlas entry
`araki_iriye_low_stems.s1_w4`, from the table of the low `C₂`-equivariant stable stems after
Araki and Iriye; the source and its locator are recorded with that entry.
-/

open MulAction Topology ContinuousMap Set TauCeti
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

open RepSphere

universe u

/-! ## Algebra -/

/-- In a group isomorphic to `ℤ/2` every element has order at most two. -/
lemma mul_self_eq_one_of_addEquiv_zmod_two {G : Type*} [Group G] (e : Additive G ≃+ ZMod 2)
    (g : G) : g * g = 1 := by
  have h : e (Additive.ofMul (g * g)) = 0 := by
    rw [ofMul_mul, map_add]
    exact CharTwo.add_self_eq_zero _
  exact congrArg Additive.toMul (e.injective (h.trans (map_zero e).symm))

/-- In a group isomorphic to `ℤ` only the neutral element has order at most two. -/
lemma eq_one_of_mul_self_eq_one_of_addEquiv_int {G : Type*} [Group G] (e : Additive G ≃+ ℤ)
    {g : G} (hg : g * g = 1) : g = 1 := by
  have h : e (Additive.ofMul g) + e (Additive.ofMul g) = 0 := by
    rw [← map_add, ← ofMul_mul, hg]
    exact map_zero e
  have h0 : e (Additive.ofMul g) = 0 := by omega
  exact congrArg Additive.toMul (e.injective (h0.trans (map_zero e).symm))

/-- A homomorphism from a group isomorphic to `ℤ` onto a group isomorphic to `ℤ/2` has only
squares in its kernel. Proof: read in `ℤ` and `ℤ/2` it is $n \mapsto n \cdot F(1)$ with
$F(1) = 1$, as it is surjective; so the kernel is the even numbers. -/
lemma exists_mul_self_of_map_eq_one {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) (e : Additive G ≃+ ℤ) (e' : Additive H ≃+ ZMod 2) (g : G)
    (hg : f g = 1) : ∃ c, g = c * c := by
  let F : ℤ →+ ZMod 2 := e'.toAddMonoidHom.comp (f.toAdditive.comp e.symm.toAddMonoidHom)
  have hFe (x : G) : F (e (Additive.ofMul x)) = e' (Additive.ofMul (f x)) := by
    change e' (Additive.ofMul (f (e.symm (e (Additive.ofMul x))).toMul)) = _
    rw [AddEquiv.symm_apply_apply]
    rfl
  have hF (n : ℤ) : F n = n * F 1 := by
    have h := map_zsmul F n 1
    rwa [smul_eq_mul, mul_one, zsmul_eq_mul] at h
  have h1 : F 1 = 1 := by
    obtain ⟨h, hh⟩ := hf (e'.symm 1).toMul
    have h2 : F (e (Additive.ofMul h)) = 1 := by
      rw [hFe, hh]
      exact e'.apply_symm_apply 1
    rw [hF] at h2
    generalize F 1 = y at h2
    generalize ((e (Additive.ofMul h) : ℤ) : ZMod 2) = z at h2
    revert y z
    decide
  have h0 : F (e (Additive.ofMul g)) = 0 := by
    rw [hFe, hg]
    exact map_zero e'
  rw [hF, h1, mul_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  obtain ⟨k, hk⟩ := h0
  refine ⟨(e.symm k).toMul, ?_⟩
  have h : Additive.ofMul g = e.symm k + e.symm k := e.injective (by
    rw [map_add, e.apply_symm_apply]
    push_cast at hk
    omega)
  exact congrArg Additive.toMul h

/-- A surjective homomorphism between two groups isomorphic to `ℤ/2` is injective. -/
lemma injective_of_surjective_of_addEquiv_zmod_two {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (e : Additive G ≃+ ZMod 2)
    (e' : Additive H ≃+ ZMod 2) : Function.Injective f := by
  have : Finite G := Finite.of_equiv (ZMod 2) (e.symm.toEquiv.trans Additive.toMul)
  exact (Finite.injective_iff_surjective_of_equiv
    ((Additive.ofMul.trans e.toEquiv).trans (e'.symm.toEquiv.trans Additive.toMul))).2 hf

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
lemma signRestrictHom_hopfLiftHom (k : ℕ)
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

/-! ## The spheres with trivial action -/

section Sphere

variable (p : ℕ) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]

local notation "hX" =>
  (pt_mem_fixedPoints : pt (p - 0) 0 ∈ fixedPoints C₂ (RepSphere (p - 0) 0))

variable (M) in
/-- `π_M(Ω^b Sᵖ) ≅ π_k(Sᵖ)` for an index type `M` with `k - b` elements: the exponential law. -/
def trivLoopMulEquiv (b k : ℕ) [NeZero k] (hk : Fintype.card M + b = k) :
    HomotopyGroup M (Ω^ (Fin b) (RepSphere (p - 0) 0) (pt (p - 0) 0)) GenLoop.const ≃*
      SpherePi p k :=
  HomotopyGroup.loopSpaceMulEquiv.trans
    (trivSphereMulEquiv p (M ⊕ Fin b) k (by simpa using hk))

variable (M) in
/-- `π_M(Map_*(S^{2σ}, Sᵖ)^{C₂}) ≅ π_k(Sᵖ)` for an index type `M` with `k - 2` elements: the
form of `c2PiTwoEquiv` for any index type. -/
def trivSignMapsTwoMulEquiv (k : ℕ) [NeZero k] (hk : Fintype.card M + 2 = k) :
    EquivariantHomotopyGroup C₂ (RepSphere 0 2) (pt 0 2) (RepSphere (p - 0) 0) (pt (p - 0) 0) M
      hX ≃* SpherePi p k := by
  have := contractibleSpace_signMaps_one (X := RepSphere (p - 0) 0) (x₀ := pt (p - 0) 0)
    repSphere_zero_smul
  have hb := bijective_signFiberMap_of_subsingleton (X := RepSphere (p - 0) 0)
    (x₀ := pt (p - 0) 0) (N := M) pt_mem_fixedPoints 1
  exact (MulEquiv.ofBijective _ hb).symm.trans (trivLoopMulEquiv p M (1 + 1) k hk)

/-- `π_M(Map_*(S^{3σ}, Sᵖ)^{C₂}) ≅ ℤ/2` for `p ≥ 4` and an index type `M` with `p - 3`
elements: `c2Pi_zero_three_self` for any index type. -/
lemma nonempty_addEquiv_signMaps_three_self (hp : 4 ≤ p) (hM : Fintype.card M = p - 3) :
    Nonempty (Additive (EquivariantHomotopyGroup C₂ (RepSphere 0 3) (pt 0 3)
      (RepSphere (p - 0) 0) (pt (p - 0) 0) M hX) ≃+ ZMod 2) := by
  have : NeZero (p - 3) := ⟨by omega⟩
  obtain ⟨e⟩ := c2Pi_zero_three_self p hp
  exact ⟨(HomotopyGroup.congrMulEquiv (Fintype.equivFinOfCardEq hM)).toAdditive.trans e⟩

/-- `π_M(Map_*(S^{3σ}, Sᵖ)^{C₂}) ≅ ℤ/2` for `p ≥ 4` and an index type `M` with `p - 2`
elements: `c2Pi_zero_three_succ` for any index type. -/
lemma nonempty_addEquiv_signMaps_three_succ (hp : 4 ≤ p) (hM : Fintype.card M = p + 1 - 3) :
    Nonempty (Additive (EquivariantHomotopyGroup C₂ (RepSphere 0 3) (pt 0 3)
      (RepSphere (p - 0) 0) (pt (p - 0) 0) M hX) ≃+ ZMod 2) := by
  have : NeZero (p + 1 - 3) := ⟨by omega⟩
  obtain ⟨e⟩ := c2Pi_zero_three_succ p hp
  exact ⟨(HomotopyGroup.congrMulEquiv (Fintype.equivFinOfCardEq hM)).toAdditive.trans e⟩

/-- **`π_p(Sᵖ) → π^{C₂}_{p,3}(S^{p,0})` is surjective**, for an index type `M` with `p - 3`
elements: the next group of the exact sequence is `π_{p-1}(Sᵖ) = 0`. -/
lemma surjective_signFiberMapHom_two_self (hp : 4 ≤ p) (hM : Fintype.card M = p - 3) :
    Function.Surjective (signFiberMapHom (X := RepSphere (p - 0) 0) (N := M) hX 2) := by
  have : NeZero (p - 1) := ⟨by omega⟩
  have := subsingleton_spherePi_of_lt (n := p) (i := p - 1) (by omega)
  exact (isFiberSequence_restrictEquator hX 2).surjective_map_incl (signFiberIncl_const hX 2)
    (trivSignMapsTwoMulEquiv p M (p - 1) (by omega)).subsingleton

/-- **`π_{p+1}(Sᵖ) → π^{C₂}_{p+1,3}(S^{p,0})` is surjective**, for an index type `M` with
`p - 2` elements. Proof: the next map of the exact sequence goes from a group isomorphic to
`ℤ/2` to `π^{C₂}_{p,2}(S^{p,0}) ≅ π_p(Sᵖ) ≅ ℤ`, so it is trivial. -/
lemma surjective_signFiberMapHom_two_succ (hp : 4 ≤ p) (hM : Fintype.card M = p + 1 - 3) :
    Function.Surjective (signFiberMapHom (X := RepSphere (p - 0) 0) (N := M) hX 2) := fun c ↦ by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨e3⟩ := nonempty_addEquiv_signMaps_three_succ p hp hM
  obtain ⟨e0⟩ := spherePi_self' p (by omega)
  have e2 := (trivSignMapsTwoMulEquiv p M p (by omega)).toAdditive.trans e0
  have h : signRestrictHom (N := M) hX 2 c = 1 := eq_one_of_mul_self_eq_one_of_addEquiv_int e2 (by
    rw [← map_mul, mul_self_eq_one_of_addEquiv_zmod_two e3, map_one])
  exact (mulExact_signFiberMapHom_signRestrictHom hX 2 c).1 h

/-- **`π^{C₂}_{p+1,4}(S^{p,0}) ≅ ℤ/2 × ℤ/2`**, for `p ≥ 4` and an index type `M` with `p - 3 ≥ 2`
elements. Proof: the general splitting `nonempty_mulEquiv_signMaps_four` gives
`π^{C₂}_{p,3}(S^{p,0}) × π_{p+1}(Sᵖ)`, and both factors are `ℤ/2`. Its three hypotheses:
`i₃ : π_p(Sᵖ) → π^{C₂}_{p,3}(S^{p,0})` is a surjection from `ℤ` onto `ℤ/2`, so its kernel is the
squares; one degree higher `i₃` is surjective by `surjective_signFiberMapHom_two_succ`. -/
theorem nonempty_addEquiv_signMaps_four_succ [Nontrivial M] (hp : 4 ≤ p)
    (hM : Fintype.card M = p - 3) :
    Nonempty (Additive (EquivariantHomotopyGroup C₂ (RepSphere 0 4) (pt 0 4)
      (RepSphere (p - 0) 0) (pt (p - 0) 0) M hX) ≃+ ZMod 2 × ZMod 2) := by
  have htriv : ∀ (g : C₂) (z : RepSphere (p - 0) 0), g • z = z := repSphere_zero_smul
  have : NeZero p := ⟨by omega⟩
  obtain ⟨e3⟩ := nonempty_addEquiv_signMaps_three_self p hp hM
  obtain ⟨e0⟩ := spherePi_self' p (by omega)
  obtain ⟨e1⟩ := FirstStem.spherePi_succ' (n := p) (i := p + 1) (by omega) rfl
  have eL3 := (trivLoopMulEquiv p M 3 p (by omega)).toAdditive.trans e0
  have eL4 := (trivLoopMulEquiv p M 4 (p + 1) (by omega)).toAdditive.trans e1
  have hsurj := surjective_signFiberMapHom_two_self p hp hM
  obtain ⟨E⟩ := nonempty_mulEquiv_signMaps_four htriv hsurj
    (exists_mul_self_of_map_eq_one _ hsurj eL3 e3)
    (surjective_signFiberMapHom_two_succ p hp (by simp; omega))
  exact ⟨(E.symm.toAdditive.trans (AddEquiv.prodAdditive _ _)).trans (e3.prodCongr eL4)⟩

/-- **`π^{C₂}_{p+2,4}(S^{p,0}) ≅ ℤ/2 × K`**, for `p ≥ 4` and an index type `M` with `p - 2 ≥ 2`
elements, where `K` is the kernel of the restriction to `π^{C₂}_{p+1,3}(S^{p,0})`, the image of
`π_{p+2}(Sᵖ)`. Proof: the general splitting `nonempty_mulEquiv_signMaps_four_ker`; here
`i₃ : π_{p+1}(Sᵖ) → π^{C₂}_{p+1,3}(S^{p,0})` is a surjection between two groups isomorphic to
`ℤ/2`, so its kernel is trivial. -/
theorem nonempty_addEquiv_signMaps_four_add_two [Nontrivial M] (hp : 4 ≤ p)
    (hM : Fintype.card M = p + 1 - 3) :
    Nonempty (Additive (EquivariantHomotopyGroup C₂ (RepSphere 0 4) (pt 0 4)
        (RepSphere (p - 0) 0) (pt (p - 0) 0) M hX) ≃+
      ZMod 2 × Additive (signRestrictHom (X := RepSphere (p - 0) 0) (N := M) hX 3).ker) := by
  have htriv : ∀ (g : C₂) (z : RepSphere (p - 0) 0), g • z = z := repSphere_zero_smul
  obtain ⟨e3⟩ := nonempty_addEquiv_signMaps_three_succ p hp hM
  obtain ⟨e1⟩ := FirstStem.spherePi_succ' (n := p) (i := p + 1) (by omega) rfl
  have eL3 := (trivLoopMulEquiv p M 3 (p + 1) (by omega)).toAdditive.trans e1
  have hsurj := surjective_signFiberMapHom_two_succ p hp hM
  obtain ⟨E⟩ := nonempty_mulEquiv_signMaps_four_ker htriv hsurj fun a ha ↦
    ⟨1, by
      rw [mul_one]
      exact injective_of_surjective_of_addEquiv_zmod_two _ hsurj eL3 e3 (ha.trans (map_one _).symm)⟩
  exact ⟨(E.symm.toAdditive.trans (AddEquiv.prodAdditive _ _)).trans
    (e3.prodCongr (AddEquiv.refl _))⟩

omit [Fintype M] [DecidableEq M] [Nonempty M] in
/-- **`π^{C₂}_{p+1,4}(S^{p,0}) ≅ ℤ/2 × ℤ/2` for `p ≥ 5`.** -/
theorem c2Pi_zero_four_succ (hp : 5 ≤ p) [NeZero (p + 1 - 4)] :
    Nonempty (Additive (C2Pi p 0 (p + 1) 4) ≃+ ZMod 2 × ZMod 2) :=
  have : Nontrivial (Fin (p + 1 - 4)) := Fin.nontrivial_iff_two_le.2 (by omega)
  nonempty_addEquiv_signMaps_four_succ p (M := Fin (p + 1 - 4)) (by omega) (by simp)

omit [Fintype M] [DecidableEq M] [Nonempty M] in
/-- **`π^{C₂}_{p+2,4}(S^{p,0}) ≅ ℤ/2 × K` for `p ≥ 4`**, with `K` the kernel of the restriction
to `π^{C₂}_{p+1,3}(S^{p,0})`. -/
theorem c2Pi_zero_four_add_two (hp : 4 ≤ p) [NeZero (p + 2 - 4)] :
    Nonempty (Additive (C2Pi p 0 (p + 2) 4) ≃+
      ZMod 2 ×
        Additive (signRestrictHom (X := RepSphere (p - 0) 0) (N := Fin (p + 2 - 4)) hX 3).ker) :=
  have : Nontrivial (Fin (p + 2 - 4)) := Fin.nontrivial_iff_two_le.2 (by omega)
  nonempty_addEquiv_signMaps_four_add_two p (M := Fin (p + 2 - 4)) hp (by simp)

end Sphere

/-! ## The stable stems -/

/-- **`π^{C₂}_{1,4} ≅ ℤ/2 × ℤ/2`**: the group `π^{C₂}_{6,4}(S^{5,0})` lies in the stable range
of the equivariant suspension theorem. -/
theorem c2StablePi_one_four : Nonempty (C2StablePi 1 4 ≃+ ZMod 2 × ZMod 2) := by
  obtain ⟨e⟩ := c2Pi_zero_four_succ 5 (by norm_num)
  obtain ⟨e'⟩ := c2Pi_addEquiv_c2StablePi (p := 5) (q := 0) (a := 6) (b := 4) (s := 1) (w := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
  exact ⟨e'.symm.trans e⟩

/-- **`π^{C₂}_{2,4} ≅ ℤ/2 × K`**, where `K` is the kernel of the restriction
`π^{C₂}_{6,4}(S^{4,0}) → π^{C₂}_{5,3}(S^{4,0})`, the image of `π_6(S⁴)`. Not yet the value
`ℤ/2 × ℤ/2` of the atlas: that needs `π_{p+2}(Sᵖ) ≅ ℤ/2` and that `π_6(S⁴)` injects. -/
theorem c2StablePi_two_four :
    Nonempty (C2StablePi 2 4 ≃+ ZMod 2 × Additive (signRestrictHom
      (X := RepSphere (4 - 0) 0) (N := Fin (4 + 2 - 4)) pt_mem_fixedPoints 3).ker) := by
  obtain ⟨e⟩ := c2Pi_zero_four_add_two 4 (by norm_num)
  obtain ⟨e'⟩ := c2Pi_addEquiv_c2StablePi (p := 4) (q := 0) (a := 6) (b := 4) (s := 2) (w := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩
  exact ⟨e'.symm.trans e⟩

end AtlasOfSpheres
