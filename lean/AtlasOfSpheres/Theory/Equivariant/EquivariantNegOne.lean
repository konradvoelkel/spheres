import AtlasOfSpheres.Theory.Equivariant.EquivariantHopfShift
import AtlasOfSpheres.Theory.Equivariant.EquivariantSquare
import AtlasOfSpheres.Theory.Equivariant.EquivariantRational

/-!
# The stem 1 in weight -1

$`\pi^{C_2}_{1,-1} \cong \mathbb{Z}/2 \oplus \pi_2`. The point is that $`\eta` is not an underlying
class in weight $`-2`.

*Proof.*

1. Let $`x` be in $`\pi^{C_2}_{1,-2}`, a torsion group. Its product with the class $`\eta` of weight
   $`4` lies in $`\pi^{C_2}_{2,2} \cong \mathbb{Z}`, so it is trivial. The underlying class of the
   product is $`\eta` times that of $`x`, and $`\eta : \pi_1 \to \pi_2` is injective. So $`x` has
   trivial underlying class (`underlying_one_neg_two`).
2. Hence $`\pi_1 \to \pi^{C_2}_{1,-1}` is injective. The quotient is the kernel of
   $`\pi^{C_2}_{0,-2} \cong \mathbb{Z} \oplus \pi_2 \to \mathbb{Z}`. It is torsion, so it is
   $`\pi_2`, and $`\pi^{C_2}_{1,-1}` has four elements (`card_c2StablePi_one_neg_one`).
3. The geometric fixed points split off $`\pi_2` (`exists_section_c2StableFixedPoints`).

## Main results

* `AtlasOfSpheres.underlying_one_neg_two`: the underlying map in weight $`-2`.
* `AtlasOfSpheres.c2StablePi_one_neg_one`:
  $`\pi^{C_2}_{1,-1} \cong \mathbb{Z}/2 \oplus \pi_2`.

*Generality.* The statements are for these groups only; `nonempty_addEquiv_ker_prod` is general.

No source was read for this file. The value is the atlas entry `araki_iriye_low_stems.s1_wm1`.
-/

open MulAction Topology ContinuousMap Set TauCeti
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

open RepSphere Freudenthal

section MinusOne

local notation "hX" =>
  (pt_mem_fixedPoints : pt (11 - 6) 6 ∈ fixedPoints C₂ (RepSphere (11 - 6) 6))
local notation "hS" => pt_mem_fixedPoints (m := 0) (n := 4)
local notation "hW" => ConjMaps.const_mem_fixedPoints hS hX

/-- The group $`\pi_{p+2}(S^p)` in the coordinates of the fibre has two elements. -/
lemma card_repSphere_stem_two {p q k : ℕ} [NeZero k] (hq : q ≤ p) (hp : 3 ≤ p) (hk : k = p + 2)
    (K : Type) [Fintype K] [DecidableEq K] [Nonempty K] (hK : Fintype.card K = k) :
    Nat.card (HomotopyGroup K (RepSphere (p - q) q) (pt (p - q) q)) = 2 := by
  obtain ⟨e⟩ := SecondStem.nonempty_spherePi_add_two_addEquiv' hp hk
  obtain ⟨e'⟩ := SecondStem.spherePi_three_five
  exact (Nat.card_congr (repSpherePi p q hq K k hK).toEquiv).trans
    (card_eq_two (G := Additive (SpherePi p k)) ⟨e.trans e'⟩)

/-- *The underlying map* $`\pi^{C_2}_{1,-2} \to \pi_1` *is trivial.* Composition with the Hopf map
of weight $`4` goes to $`\pi^{C_2}_{2,2} \cong \mathbb{Z}`; the source is torsion, so the composite
is trivial, and composition with $`\eta` is injective on $`\pi_1`. -/
lemma underlying_one_neg_two (M : Type) [Fintype M] [DecidableEq M] [Nonempty M]
    (o : M ≃ Fin (12 - 4)) (x : RepPi 11 6 4 M) :
    underlying (repCube 4) (repCube_boundary 4) x = 1 := by
  have i1 : NeZero (12 - 4) := ⟨by norm_num⟩
  obtain ⟨f, hf, hs⟩ := exists_hopfShift 5 2
  let F : C(RepSphere (11 - 6) 6, RepSphere (10 - 2) 2) := f
  have hF : IsBasedEquivariant F (pt _ _) (pt _ _) := hf
  have cM : Fintype.card M = 8 := by simpa using Fintype.card_congr o
  obtain ⟨A⟩ := nonempty_repPi_addEquiv (p := 11) (q := 6) 12 4 1 (-2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩ M o
  obtain ⟨B⟩ := nonempty_repPi_addEquiv (p := 10) (q := 2) 12 4 2 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩ M o
  obtain ⟨Z⟩ := c2StablePi_two_two
  let φ := HomotopyGroup.mapHom (N := M) (signMapsMap hF 4) (signMapsMap_const hF 4)
  let ψ : Additive (RepPi 11 6 4 M) →+ Additive (RepPi 10 2 4 M) := MonoidHom.toAdditive φ
  have h1 : ψ (.ofMul x) = 0 := by
    have ht : IsOfFinAddOrder (A (.ofMul x)) :=
      isAddTorsion_c2StablePi (by norm_num) (.inl (by norm_num)) _
    obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 ht
    have h2 : n • (.ofMul x : Additive (RepPi 11 6 4 M)) = 0 :=
      A.injective ((map_nsmul A n _).trans (h.trans (map_zero A).symm))
    refine (B.trans Z).injective (Eq.trans ?_ (map_zero _).symm)
    have h3 := congrArg (fun v ↦ (B.trans Z) (ψ v)) h2
    simp only [map_nsmul, map_zero, smul_eq_zero] at h3
    exact h3.resolve_left hn.ne'
  let ω := HomotopyGroup.mapHom (N := M ⊕ Fin 4) F hF.base
  have hω : Function.Injective ω := by
    have h2 : Function.Surjective ω := surjective_map_of_equiv F hF.base
      (Fintype.equivFinOfCardEq (by simp [cM])).symm hs
    have c1 := card_repSphere_stem_one (p := 11) (q := 6) (k := 12) (by norm_num) (by norm_num) rfl
      (M ⊕ Fin 4) (by simp [cM])
    have c2 := card_repSphere_stem_two (p := 10) (q := 2) (k := 12) (by norm_num) (by norm_num) rfl
      (M ⊕ Fin 4) (by simp [cM])
    have : Finite (HomotopyGroup (M ⊕ Fin 4) (RepSphere (11 - 6) 6) (pt (11 - 6) 6)) :=
      Nat.finite_of_card_ne_zero (by rw [c1]; norm_num)
    exact (h2.bijective_of_nat_card_le (c1.trans c2.symm).le).1
  refine hω (Eq.trans ?_ (map_one ω).symm)
  have h4 : ω (underlying (repCube 4) (repCube_boundary 4) x) =
      underlying (repCube 4) (repCube_boundary 4) (φ x) := by
    induction x using Quotient.inductionOn with | h γ => ?_
    rfl
  rw [h4, show φ x = 1 from h1]
  exact map_one (underlyingHom (repCube 4) (repCube_boundary 4))

local notation "F" => HomotopyGroup (Option (Fin 6)) (Ω^ (Fin (0 + 1)) (ConjMaps hS hX)
  (ConjMaps.const hS hX)) GenLoop.const

/-- The group of the fibre is $`\pi_{12}(S^{11})`. -/
lemma card_fibre_neg_one : Nat.card F = 2 := by
  let E := HomotopyGroup.loopSpaceMulEquiv (M := Option (Fin 6)) (N := Fin (0 + 1))
    (X := ConjMaps hS hX) (x := ConjMaps.const hS hX)
  exact (Nat.card_congr (E.trans (conjSpherePi hX 4 (Option (Fin 6) ⊕ Fin (0 + 1)))).toEquiv).trans
    (card_repSphere_stem_one (p := 11) (q := 6) (k := 12) (by norm_num) (by norm_num) rfl _
      (by simp))

/-- The transfer $`\pi_1 \to \pi^{C_2}_{1,-1}` is injective. -/
lemma injective_transfer_neg_one :
    Function.Injective (signFiberMapHom (N := Option (Fin 6)) hW 0) :=
  (injective_iff_map_eq_one _).2 fun z hz ↦ by
    let o : Option (Fin 6) ≃ Fin 7 := finSuccEquivLast.symm
    obtain ⟨a, rfl⟩ := (mem_range_signBoundary_iff hW 0).2 hz
    rw [← coe_signBoundaryHom]
    refine (signBoundaryHom_zero_eq_one_iff hW a).2 ((conjSpherePi hX 4 _).injective ?_)
    rw [conjSpherePi_fixedInclHom, map_one]
    exact underlying_one_neg_two _ (o.optionCongr.trans finSuccEquivLast.symm) _

/-- The coordinates for $`\pi^{C_2}_{1,-1}`. -/
lemma nonempty_signPi_neg_one :
    Nonempty (Additive (SignPi hW (0 + 1) (Option (Fin 6))) ≃+ C2StablePi 1 (-1)) := by
  have : NeZero (12 - 5) := ⟨by norm_num⟩
  obtain ⟨G⟩ := nonempty_repPi_addEquiv (p := 11) (q := 6) 12 (1 + 4) 1 (-1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩ _
    (finSuccEquivLast (n := 6)).symm
  exact ⟨(repPiSucc (p := 11) (q := 6) 4 _).toAdditive.trans G⟩

/-- The image of the restriction to $`\pi^{C_2}_{0,-2} \cong \mathbb{Z} \oplus \pi_2` is the
torsion subgroup. -/
lemma card_range_restrict_neg_one :
    Nat.card (signRestrictHom (N := Option (Fin 6)) hW 0).range = 2 := by
  have : NeZero (11 - 4) := ⟨by norm_num⟩
  obtain ⟨G'⟩ := nonempty_signPi_neg_one
  obtain ⟨Q⟩ := nonempty_repPi_addEquiv (p := 11) (q := 6) 11 4 0 (-2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num, by norm_num⟩ _
    (finSuccEquivLast (n := 6)).symm
  obtain ⟨eQ⟩ := c2StablePi_zero_neg_of_even (k := 2) (by norm_num) (by decide)
  obtain ⟨e2⟩ := SecondStem.stableStem_two
  obtain ⟨Q'⟩ : Nonempty (Additive (SignPi hW 0 (Option (Fin 6))) ≃+ ℤ × ZMod 2) :=
    ⟨((repPiZero (p := 11) (q := 6) 4 _).toAdditive.trans (Q.trans eQ)).trans
      ((AddEquiv.refl _).prodCongr e2)⟩
  let r := signRestrictHom (N := Option (Fin 6)) hW 0
  let j := fixedInclHom hW (Option (Fin 6))
  have he : Function.MulExact r j := mulExact_signRestrictHom_fixedInclHom hW
  obtain ⟨Z⟩ := spherePi_self' 11 (by norm_num)
  obtain ⟨J⟩ : Nonempty
      (Additive (HomotopyGroup (Option (Fin 6)) _ (ConjMaps.const hS hX)) ≃+ ℤ) :=
    ⟨((conjSpherePi hX 4 (Option (Fin 6))).trans
      (repSpherePi 11 6 (by norm_num) _ 11 (by simp))).toAdditive.trans Z⟩
  have hr (x : Additive (SignPi hW 0 (Option (Fin 6)))) :
      x.toMul ∈ r.range ↔ (Q' x).1 = 0 := by
    constructor
    · rintro ⟨y, hy⟩
      have ht : IsOfFinAddOrder (G' (.ofMul y)) :=
        isAddTorsion_c2StablePi (by norm_num) (.inl (by norm_num)) _
      obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 ht
      have h2 : n • (.ofMul y : Additive (SignPi hW (0 + 1) (Option (Fin 6)))) = 0 :=
        G'.injective ((map_nsmul G' n _).trans (h.trans (map_zero G').symm))
      have h3 := congrArg (fun v ↦ (Q' (MonoidHom.toAdditive r v)).1) h2
      simp only [map_nsmul, map_zero, Prod.smul_fst, Prod.fst_zero, smul_eq_zero] at h3
      have h4 := h3.resolve_left hn.ne'
      rwa [show MonoidHom.toAdditive r (.ofMul y) = x from hy] at h4
    · intro h
      refine (he _).1 (Additive.ofMul.injective (J.injective ?_))
      have h2 : x + x = 0 := Q'.injective (by
        rw [map_add, map_zero]
        refine Prod.ext (by simp [h]) ?_
        exact (by decide : ∀ v : ZMod 2, v + v = 0) _)
      have h3 := congrArg (fun v ↦ J (MonoidHom.toAdditive j v)) h2
      simp only [map_add, map_zero] at h3
      refine Eq.trans ?_ (map_zero J).symm
      change J (MonoidHom.toAdditive j x) = 0
      omega
  refine Eq.trans (Nat.card_congr (Equiv.ofBijective (fun v : ZMod 2 ↦
    (⟨(Q'.symm (0, v)).toMul, (hr _).2 (by simp)⟩ : r.range)) ⟨fun v v' h ↦ ?_, ?_⟩)).symm
    (Nat.card_zmod 2)
  · exact (Prod.ext_iff.1 (Q'.symm.injective (congrArg Subtype.val h))).2
  · rintro ⟨x, hx⟩
    refine ⟨(Q' (.ofMul x)).2, Subtype.ext ?_⟩
    have h := (hr (.ofMul x)).1 hx
    have h' : ((0 : ℤ), (Q' (.ofMul x)).2) = Q' (.ofMul x) := Prod.ext h.symm rfl
    exact (congrArg Q'.symm h').trans (Q'.symm_apply_apply _)

/-- $`\pi^{C_2}_{1,-1}` has four elements. -/
theorem card_c2StablePi_one_neg_one : Nat.card (C2StablePi 1 (-1)) = 4 := by
  obtain ⟨G'⟩ := nonempty_signPi_neg_one
  have hc := card_eq_of_mulExact _ _
    (mulExact_signFiberMapHom_signRestrictHom (N := Option (Fin 6)) hW 0)
  rw [card_range_restrict_neg_one,
    ← Nat.card_congr (MonoidHom.ofInjective injective_transfer_neg_one).toEquiv,
    card_fibre_neg_one] at hc
  exact (Nat.card_congr (Additive.ofMul.trans G'.toEquiv)).symm.trans hc

end MinusOne

/-- A retract splits off, with the kernel as the other factor. -/
lemma nonempty_addEquiv_ker_prod {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (g : B →+ A) (h : f.comp g = AddMonoidHom.id B) : Nonempty (A ≃+ f.ker × B) := by
  have h' (b : B) : f (g b) = b := DFunLike.congr_fun h b
  exact ⟨{
    toFun a := (⟨a - g (f a), by rw [AddMonoidHom.mem_ker, map_sub, h', sub_self]⟩, f a)
    invFun x := x.1 + g x.2
    left_inv a := by simp
    right_inv x := by
      have hx : f x.1 = 0 := x.1.2
      refine Prod.ext (Subtype.ext ?_) ?_ <;> simp [h', hx]
    map_add' a b := Prod.ext (Subtype.ext (by simp; abel)) (map_add f a b) }⟩

/-- $`\pi^{C_2}_{1,-1} \cong \mathbb{Z}/2 \oplus \pi_2`. -/
theorem c2StablePi_one_neg_one : Nonempty (C2StablePi 1 (-1) ≃+ ZMod 2 × StableStem 2) := by
  obtain ⟨g, hg⟩ := exists_section_c2StableFixedPoints (s := 1) (w := -1) (by norm_num)
  obtain ⟨e⟩ := nonempty_addEquiv_ker_prod _ g hg
  obtain ⟨e2⟩ := SecondStem.stableStem_two
  let e' : C2StablePi 1 (-1) ≃+ (c2StableFixedPoints 1 (-1)).ker × StableStem 2 := e
  have h := (Nat.card_congr e'.toEquiv).symm.trans card_c2StablePi_one_neg_one
  rw [Nat.card_prod, Nat.card_congr e2.toEquiv, Nat.card_zmod] at h
  have h2 : Nat.card (c2StableFixedPoints 1 (-1)).ker = 2 := by omega
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc := isAddCyclic_of_prime_card h2
  exact ⟨e'.trans (((zmodAddCyclicAddEquiv hc).symm.trans
    (ZMod.ringEquivCongr h2).toAddEquiv).prodCongr (AddEquiv.refl _))⟩

end AtlasOfSpheres
