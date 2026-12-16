import AtlasOfSpheres.MorelRestriction
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Smooth.Local

/-!
# Pullback of unramified classes along a local homomorphism

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The functoriality of Morel's Lemma 1.12 (*`𝔸¹`-algebraic topology over a field*, manuscript,
pp. 28–29) for local rings, over a perfect field `k`. Morel writes a morphism `f` as a closed
immersion (its graph) followed by a smooth projection, `s(f) = s(Γ_f) ∘ s(pr)`; we do the same for
a local homomorphism `φ : A → B` of regular local rings essentially of finite type over `k`, with
`C` the local ring of `A ⊗[k] B` at the graph.

* `flag_map`: the flag commutes with a homomorphism `A → C` of regular local rings that carries a
  regular system of parameters of `A` into one of `C`.
* `restrictAlong_flat`: restriction to the residue field commutes with a flat formally smooth
  local homomorphism ((A3), Morel's compatibility of `s(i)` with smooth base change).
* `UnramifiedDatum.pullback φ : M(A) → M(Frac B)`, which lies in `M(B)` (`pullback_mem`).
* `restrictAlong_pullback`: its restriction to the residue field of `B` is that of `α` to the
  residue field of `A`, mapped along the residue field map (functoriality).
* `pullback_eq_map_restrictAlong`: it is the value of `α` at the point `ker φ`, mapped into
  `Frac B`.

The two lemmas the last two are used for in `MorelSheafSm.lean` are ours; Morel states the
functoriality with a diagram of closed immersions and smooth projections (p. 29).
-/

universe u

open TauCeti IsLocalRing

open scoped WithZero TensorProduct


noncomputable section

namespace AtlasOfSpheres

/-! ### Homomorphisms that carry parameters to parameters -/

/-- A homomorphism of regular local rings that carries a regular system of parameters of the
source to the first members of one of the target is injective (Krull's intersection theorem). -/
theorem IsRegularParameters.injective_of_castLE {d : ℕ} : ∀ {A C : Type u} [CommRing A]
    [IsRegularLocalRing A] [IsDomain A] [CommRing C] [IsRegularLocalRing C] [IsDomain C]
    (φ : A →+* C) {n : ℕ} (h : d ≤ n) (x : Fin d → A) (_ : IsRegularParameters x)
    (z : Fin n → C) (_ : IsRegularParameters z) (_ : ∀ i, z (Fin.castLE h i) = φ (x i)),
    Function.Injective φ := by
  induction d with
  | zero =>
    intro A C _ _ _ _ _ _ φ n h x hx z hz hzx
    have h0 : maximalIdeal A = ⊥ := by
      rw [← hx.span_eq, Set.range_eq_empty, Ideal.span_empty]
    let := (IsLocalRing.isField_iff_maximalIdeal_eq.2 h0).toField
    exact φ.injective
  | succ d ih =>
    intro A C _ _ _ _ _ _ φ n h x hx z hz hzx
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h0 : z 0 = φ (x 0) := hzx 0
    obtain ⟨_, hx'⟩ := hx.quotient
    obtain ⟨_, hz'⟩ := hz.quotient
    have : IsRegularLocalRing (A ⧸ Ideal.span {x 0}) := hx'.isRegularLocalRing
    have : IsRegularLocalRing (C ⧸ Ideal.span {z 0}) := hz'.isRegularLocalRing
    have : IsDomain (A ⧸ Ideal.span {x 0}) := TauCeti.IsRegularLocalRing.isDomain
    have : IsDomain (C ⧸ Ideal.span {z 0}) := TauCeti.IsRegularLocalRing.isDomain
    have hle : Ideal.span {x 0} ≤ (Ideal.span {z 0}).comap φ := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, ← h0]
      exact Ideal.mem_span_singleton_self _
    have hinj := ih (Ideal.quotientMap (Ideal.span {z 0}) φ hle) (Nat.le_of_succ_le_succ h) _ hx'
      _ hz' (fun i ↦ by
        change Ideal.Quotient.mk _ (z (Fin.castLE (Nat.le_of_succ_le_succ h) i).succ) =
          Ideal.Quotient.mk _ (φ (x i.succ))
        rw [← hzx i.succ]
        rfl)
    have hmem : ∀ a, φ a = 0 → a ∈ Ideal.span {x 0} := fun a ha ↦ by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply hinj
      rw [map_zero, Ideal.quotientMap_mk, ha, map_zero]
    have hz0 : z 0 ≠ 0 := hz.apply_ne_zero 0
    have hpow : ∀ (N : ℕ) a, φ a = 0 → a ∈ Ideal.span {x 0} ^ N := by
      intro N
      induction N with
      | zero =>
        intro a _
        simp
      | succ N ihN =>
        intro a ha
        obtain ⟨a', rfl⟩ := Ideal.mem_span_singleton.1 (hmem a ha)
        rw [map_mul, ← h0] at ha
        rw [pow_succ']
        exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
          (ihN a' ((mul_eq_zero.1 ha).resolve_left hz0))
    refine (injective_iff_map_eq_zero φ).2 fun a ha ↦ ?_
    have htop : Ideal.span {x 0} ≠ ⊤ := fun h1 ↦ (maximalIdeal.isMaximal A).ne_top <|
      top_le_iff.1 (h1 ▸ (Ideal.span_singleton_le_iff_mem _).2 (hx.mem_maximalIdeal 0))
    have : a ∈ ⨅ N, Ideal.span {x 0} ^ N := (Ideal.mem_iInf).2 fun N ↦ hpow N a ha
    rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ htop] at this

namespace UnramifiedDatum

variable {k : Type u} [Field k] [PerfectField k] (S : UnramifiedDatum k)

/-- **The restriction to a smooth divisor commutes with a homomorphism that carries the parameter
of the divisor to that of the divisor** ((A3) (i) for the two valuations). -/
theorem map_restrict_of_parameter {A₁ A₂ A₁' A₂' F₁ F₂ K₁ K₂ : Type u} [CommRing A₁]
    [IsDomain A₁] [CommRing A₂] [IsDomain A₂] [CommRing A₁'] [IsDomain A₁'] [CommRing A₂']
    [IsDomain A₂'] [Field F₁] [Algebra A₁ F₁] [IsFractionRing A₁ F₁] [Field F₂] [Algebra A₂ F₂]
    [IsFractionRing A₂ F₂] [Field K₁] [Algebra A₁' K₁] [IsFractionRing A₁' K₁] [Field K₂]
    [Algebra A₂' K₂] [IsFractionRing A₂' K₂] (y₁ : HeightOnePoint A₁) (y₂ : HeightOnePoint A₂)
    (f₁ : A₁ →+* A₁') (hf₁ : Function.Surjective f₁) (hker₁ : RingHom.ker f₁ = y₁.asIdeal)
    (f₂ : A₂ →+* A₂') (hf₂ : Function.Surjective f₂) (hker₂ : RingHom.ker f₂ = y₂.asIdeal)
    (e : A₁ →+* A₂) (e' : A₁' →+* A₂') (he : ∀ a, f₂ (e a) = e' (f₁ a))
    (he' : Function.Injective e') {π : A₁} (h₁ : y₁.asIdeal = Ideal.span {π})
    (h₂ : y₂.asIdeal = Ideal.span {e π}) (ε : F₁ →+* F₂)
    (hε : ∀ a, ε (algebraMap A₁ F₁ a) = algebraMap A₂ F₂ (e a)) (ε' : K₁ →+* K₂)
    (hε' : ∀ a, ε' (algebraMap A₁' K₁ a) = algebraMap A₂' K₂ (e' a))
    (α₁ : S.unramifiedOn A₁ F₁) (α₂ : S.unramifiedOn A₂ F₂) (hα : α₂.1 = S.map ε α₁.1) :
    S.restrict y₂ F₂ f₂ hf₂ hker₂ K₂ α₂ = S.map ε' (S.restrict y₁ F₁ f₁ hf₁ hker₁ K₁ α₁) := by
  let := ε.toAlgebra
  have hmem : ∀ a : A₁, e a ∈ y₂.asIdeal ↔ a ∈ y₁.asIdeal := fun a ↦ by
    rw [← hker₁, ← hker₂, RingHom.mem_ker, RingHom.mem_ker, he, map_eq_zero_iff e' he']
  have hv : (y₂.valuation F₂).comap ε = y₁.valuation F₁ := by
    have hπ0 : π ≠ 0 := fun h ↦ y₁.asIdeal_ne_bot (by rw [h₁, h, Ideal.span_singleton_eq_bot])
    have h0 : algebraMap A₁ F₁ π ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A₁ F₁)).2 hπ0
    refine y₁.eq_valuation F₁ _ (fun a ↦ ?_) (fun a ↦ ?_) (Units.mk0 _ h0) ?_
    · change y₂.valuation F₂ (ε (algebraMap A₁ F₁ a)) ≤ 1
      rw [hε]
      exact y₂.valuation_algebraMap_le_one F₂ _
    · change y₂.valuation F₂ (ε (algebraMap A₁ F₁ a)) < 1 ↔ _
      rw [hε, y₂.valuation_algebraMap_lt_one_iff, hmem]
    · change (y₂.valuation F₂).ord (ε (algebraMap A₁ F₁ π)) = 1
      rw [hε]
      exact y₂.ord_algebraMap_generator F₂ h₂
  have : (y₁.valuation F₁).HasExtension (y₂.valuation F₂) := by
    refine ⟨?_⟩
    rw [show (y₂.valuation F₂).comap (algebraMap F₁ F₂) = y₁.valuation F₁ from hv]
    exact Valuation.IsEquiv.refl
  obtain ⟨ρ₁, _, hρ₁⟩ := exists_isReduction y₁ F₁ f₁ K₁ hf₁ hker₁
  obtain ⟨ρ₂, _, hρ₂⟩ := exists_isReduction y₂ F₂ f₂ K₂ hf₂ hker₂
  rw [S.restrict_eq_specializeTo y₁ F₁ f₁ hf₁ hker₁ K₁ ρ₁ hρ₁,
    S.restrict_eq_specializeTo y₂ F₂ f₂ hf₂ hker₂ K₂ ρ₂ hρ₂]
  have hα₂ : S.map (algebraMap F₁ F₂) α₁.1 ∈ S.unramified (y₂.valuation F₂) := by
    rw [show S.map (algebraMap F₁ F₂) α₁.1 = α₂.1 from hα.symm]
    exact (S.mem_unramifiedOn_iff _).1 α₂.2 y₂
  refine (congrArg _ (Subtype.ext hα)).trans
    (S.specializeTo_map_algebraMap (y₁.valuation F₁) (y₁.exists_ord_eq_one F₁) ρ₁
    (y₂.valuation F₂) (y₂.exists_ord_eq_one F₂) ρ₂ ε' (fun x z hxz ↦ ?_)
    ⟨α₁.1, (S.mem_unramifiedOn_iff _).1 α₁.2 y₁⟩ hα₂)
  obtain ⟨a, s, a', s', hs, ha, hs', h⟩ := exists_fraction x
  have h0 : algebraMap A₂' K₂ (f₂ (e s)) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective A₂' K₂), ← RingHom.mem_ker, hker₂,
      hmem]
    exact hs
  have key : ∀ (b : A₁) (b' : (y₁.valuation F₁).valuationSubring),
      (b' : F₁) = algebraMap A₁ F₁ b → ε' (ρ₁ b') = algebraMap A₂' K₂ (f₂ (e b)) :=
    fun b b' hb ↦ by rw [hρ₁ b b' hb, hε', he]
  have hz : ∀ (b : A₁) (b' : (y₁.valuation F₁).valuationSubring),
      (b' : F₁) = algebraMap A₁ F₁ b →
        ∃ w : (y₂.valuation F₂).valuationSubring, (w : F₂) = ε b' ∧
          ρ₂ w = algebraMap A₂' K₂ (f₂ (e b)) := fun b b' hb ↦ by
    refine ⟨⟨_, y₂.valuation_algebraMap_le_one F₂ (e b)⟩, ?_, hρ₂ _ _ rfl⟩
    rw [hb, hε]
  obtain ⟨wa, hwa, ra⟩ := hz a a' ha
  obtain ⟨ws, hws, rs⟩ := hz s s' hs'
  have hmul : z * ws = wa := Subtype.ext <| by
    change (z : F₂) * ws = wa
    rw [hxz, hws, hwa]
    change ε (x : F₁) * ε s' = ε a'
    rw [← map_mul]
    exact congrArg (fun w : (y₁.valuation F₁).valuationSubring ↦ ε (w : F₁)) h
  have e1 := congrArg ρ₂ hmul
  have e2 := congrArg (fun w ↦ ε' (ρ₁ w)) h
  simp only [map_mul] at e1 e2
  rw [rs, ra] at e1
  rw [key s s' hs', key a a' ha] at e2
  exact mul_right_cancel₀ h0 (e1.trans e2.symm)

set_option backward.isDefEq.respectTransparency.types false in
/-- The flag of a class that comes from a field inside `C` is that class. -/
theorem flag_constant {F₀ L : Type u} [Field F₀] [Field L] (α₀ : S.obj F₀) {n : ℕ} :
    ∀ {C : Type u} [CommRing C] [IsDomain C] [IsRegularLocalRing C] [Algebra k C]
    [Algebra.EssFiniteType k C] (z : Fin n → C) (hz : IsRegularParameters z) (F : Type u)
    [Field F] [Algebra C F] [IsFractionRing C F] (χ : C →+* L) (hχ : Function.Surjective χ)
    (ψ : F₀ →+* C) (β : S.unramifiedOn C F) (_ : β.1 = S.map ((algebraMap C F).comp ψ) α₀),
    S.flag z hz F χ hχ β = S.map (χ.comp ψ) α₀ := by
  induction n with
  | zero =>
    intro C _ _ _ _ _ z hz F _ _ _ χ hχ ψ β hβ
    simp only [flag, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype]
    rw [hβ, S.toUnramifiedTheory.map_map]
    refine congrArg (fun φ ↦ S.map φ α₀) (RingHom.ext fun a ↦ congrArg χ ?_)
    rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_eq]
    rfl
  | succ n ih =>
    intro C _ _ _ _ _ z hz F _ _ _ χ hχ ψ β hβ
    obtain ⟨_, hz'⟩ := hz.quotient
    have : IsRegularLocalRing (C ⧸ Ideal.span {z 0}) := hz'.isRegularLocalRing
    have : IsDomain (C ⧸ Ideal.span {z 0}) := TauCeti.IsRegularLocalRing.isDomain
    have hχker : Ideal.span {z 0} ≤ RingHom.ker χ := by
      rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective χ hχ)]
      exact (Ideal.span_singleton_le_iff_mem _).2 (hz.mem_maximalIdeal 0)
    let χ' : C ⧸ Ideal.span {z 0} →+* L := Ideal.Quotient.lift _ χ fun a ha ↦ hχker ha
    have hχ' : Function.Surjective χ' := Ideal.Quotient.lift_surjective_of_surjective _ _ hχ
    let F' := FractionRing (C ⧸ Ideal.span {z 0})
    rw [S.flag_succ z hz F χ hχ (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective Ideal.mk_ker
      F' χ' hχ' (fun _ ↦ rfl)]
    refine ih _ hz' F' χ' hχ' ((Ideal.Quotient.mk (Ideal.span {z 0})).comp ψ) _ ?_
    -- the step of a constant class
    set y := divisorPoint (Ideal.Quotient.mk (Ideal.span {z 0})) Ideal.mk_ker (hz.apply_ne_zero 0)
    obtain ⟨ρ, _, hρ⟩ := exists_isReduction y F (Ideal.Quotient.mk (Ideal.span {z 0})) F'
      Ideal.Quotient.mk_surjective rfl
    change S.restrict y F _ Ideal.Quotient.mk_surjective rfl F' β = _
    rw [S.restrict_eq_specializeTo y F _ _ _ F' ρ hρ]
    let ψ' : F₀ →+* (y.valuation F).valuationSubring :=
      ((algebraMap C F).comp ψ).codRestrict _ fun a ↦ y.valuation_algebraMap_le_one F (ψ a)
    have hmem : S.map ((y.valuation F).valuationSubring.subtype.comp ψ') α₀ ∈
        S.unramified (y.valuation F) := by
      rw [show (y.valuation F).valuationSubring.subtype.comp ψ' = (algebraMap C F).comp ψ from rfl,
        ← hβ]
      exact (S.mem_unramifiedOn_iff _).1 β.2 y
    refine (congrArg _ (Subtype.ext hβ)).trans
      ((S.specializeTo_map_of_trivial (y.valuation F) (y.exists_ord_eq_one F) ρ ψ' α₀ hmem).trans
        (congrArg (fun φ ↦ S.map φ α₀) (RingHom.ext fun a ↦ ?_)))
    exact hρ (ψ a) _ rfl

/-- **The flag commutes with a homomorphism that carries parameters to parameters**: if `φ x` are
the first members of a regular system `z` of `C`, the flag of `z` of a class pulled back from `A`
is the flag of `x`, mapped along the map of the residue fields. -/
theorem flag_map {d : ℕ} : ∀ {A C : Type u} [CommRing A] [IsDomain A] [IsRegularLocalRing A]
    [Algebra k A] [Algebra.EssFiniteType k A] [CommRing C] [IsDomain C] [IsRegularLocalRing C]
    [Algebra k C] [Algebra.EssFiniteType k C] (φ : A →+* C) {n : ℕ} (h : d ≤ n) (x : Fin d → A)
    (hx : IsRegularParameters x) (z : Fin n → C) (hz : IsRegularParameters z)
    (_ : ∀ i, z (Fin.castLE h i) = φ (x i)) (F E : Type u) [Field F] [Algebra A F]
    [IsFractionRing A F] [Field E] [Algebra C E] [IsFractionRing C E] (φF : F →+* E)
    (_ : ∀ a, φF (algebraMap A F a) = algebraMap C E (φ a)) {K L : Type u} [Field K] [Field L]
    (χ : A →+* K) (hχ : Function.Surjective χ) (χC : C →+* L) (hχC : Function.Surjective χC)
    (j : K →+* L) (_ : ∀ a, χC (φ a) = j (χ a)) (α : S.unramifiedOn A F)
    (β : S.unramifiedOn C E) (_ : β.1 = S.map φF α.1),
    S.flag z hz E χC hχC β = S.map j (S.flag x hx F χ hχ α) := by
  induction d with
  | zero =>
    intro A C _ _ _ _ _ _ _ _ _ _ φ n h x hx z hz hzx F E _ _ _ _ _ _ φF hφF K L _ _ χ hχ χC hχC
      j hj α β hβ
    have h0 : maximalIdeal A = ⊥ := by
      rw [← hx.span_eq, Set.range_eq_empty, Ideal.span_empty]
    have hF : Function.Surjective (algebraMap A F) := by
      let := (IsLocalRing.isField_iff_maximalIdeal_eq.2 h0).toField
      intro w
      obtain ⟨a, b, -, e⟩ := IsFractionRing.div_surjective A w
      exact ⟨a / b, by rw [map_div₀, e]⟩
    let e : A ≃+* F := RingEquiv.ofBijective (algebraMap A F) ⟨IsFractionRing.injective A F, hF⟩
    have hR : S.flag x hx F χ hχ α = S.map (χ.comp e.symm.toRingHom) α.1 := by
      simp only [flag, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype]
      rfl
    rw [hR, S.toUnramifiedTheory.map_map,
      S.flag_constant α.1 z hz E χC hχC (φ.comp e.symm.toRingHom) β ?_]
    · refine congrArg (fun f ↦ S.map f α.1) (RingHom.ext fun w ↦ ?_)
      exact hj (e.symm w)
    · rw [hβ]
      refine congrArg (fun f ↦ S.map f α.1) (RingHom.ext fun w ↦ ?_)
      obtain ⟨a, rfl⟩ := hF w
      rw [hφF]
      exact congrArg (fun c ↦ algebraMap C E (φ c)) (e.symm_apply_apply a).symm
  | succ d ih =>
    intro A C _ _ _ _ _ _ _ _ _ _ φ n h x hx z hz hzx F E _ _ _ _ _ _ φF hφF K L _ _ χ hχ χC hχC
      j hj α β hβ
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h0 : z 0 = φ (x 0) := hzx 0
    obtain ⟨_, hx'⟩ := hx.quotient
    obtain ⟨_, hz'⟩ := hz.quotient
    have : IsRegularLocalRing (A ⧸ Ideal.span {x 0}) := hx'.isRegularLocalRing
    have : IsRegularLocalRing (C ⧸ Ideal.span {z 0}) := hz'.isRegularLocalRing
    have : IsDomain (A ⧸ Ideal.span {x 0}) := TauCeti.IsRegularLocalRing.isDomain
    have : IsDomain (C ⧸ Ideal.span {z 0}) := TauCeti.IsRegularLocalRing.isDomain
    have hle : Ideal.span {x 0} ≤ (Ideal.span {z 0}).comap φ := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, ← h0]
      exact Ideal.mem_span_singleton_self _
    let φ' := Ideal.quotientMap (Ideal.span {z 0}) φ hle
    have hzx' : ∀ i : Fin d, Ideal.Quotient.mk (Ideal.span {z 0})
          (z (Fin.castLE (Nat.le_of_succ_le_succ h) i).succ) =
        φ' (Ideal.Quotient.mk (Ideal.span {x 0}) (x i.succ)) := fun i ↦ by
      change _ = Ideal.Quotient.mk _ (φ (x i.succ))
      rw [← hzx i.succ]
      rfl
    have hinj : Function.Injective φ' :=
      IsRegularParameters.injective_of_castLE φ' (Nat.le_of_succ_le_succ h) _ hx' _ hz' hzx'
    let F' := FractionRing (A ⧸ Ideal.span {x 0})
    let E' := FractionRing (C ⧸ Ideal.span {z 0})
    have hinj' : Function.Injective ((algebraMap (C ⧸ Ideal.span {z 0}) E').comp φ') :=
      (IsFractionRing.injective _ E').comp hinj
    let φF' : F' →+* E' := IsFractionRing.lift hinj'
    have hφF' : ∀ a, φF' (algebraMap (A ⧸ Ideal.span {x 0}) F' a) =
        algebraMap (C ⧸ Ideal.span {z 0}) E' (φ' a) := fun a ↦
      IsFractionRing.lift_algebraMap hinj' a
    have hχker : Ideal.span {x 0} ≤ RingHom.ker χ := by
      rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective χ hχ)]
      exact (Ideal.span_singleton_le_iff_mem _).2 (hx.mem_maximalIdeal 0)
    have hχCker : Ideal.span {z 0} ≤ RingHom.ker χC := by
      rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective χC hχC)]
      exact (Ideal.span_singleton_le_iff_mem _).2 (hz.mem_maximalIdeal 0)
    let χ' : A ⧸ Ideal.span {x 0} →+* K := Ideal.Quotient.lift _ χ fun a ha ↦ hχker ha
    let χC' : C ⧸ Ideal.span {z 0} →+* L := Ideal.Quotient.lift _ χC fun a ha ↦ hχCker ha
    have hχ' : Function.Surjective χ' := Ideal.Quotient.lift_surjective_of_surjective _ _ hχ
    have hχC' : Function.Surjective χC' := Ideal.Quotient.lift_surjective_of_surjective _ _ hχC
    rw [S.flag_succ x hx F χ hχ (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective Ideal.mk_ker
        F' χ' hχ' (fun _ ↦ rfl),
      S.flag_succ z hz E χC hχC (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective Ideal.mk_ker
        E' χC' hχC' (fun _ ↦ rfl)]
    refine ih φ' (Nat.le_of_succ_le_succ h) _ hx' _ hz' hzx' F' E' φF' hφF' χ' hχ' χC' hχC' j
      (fun a ↦ ?_) _ _ ?_
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact hj a
    · refine S.map_restrict_of_parameter _ _ (Ideal.Quotient.mk (Ideal.span {x 0}))
        Ideal.Quotient.mk_surjective rfl (Ideal.Quotient.mk (Ideal.span {z 0}))
        Ideal.Quotient.mk_surjective rfl φ φ' (fun _ ↦ rfl) hinj (π := x 0) ?_ ?_ φF hφF φF' hφF'
        α β hβ
      · exact Ideal.mk_ker
      · exact Ideal.mk_ker.trans (by rw [h0])

end UnramifiedDatum

/-! ### Flat local homomorphisms with regular closed fibre -/

/-- **The closed fibre of a formally smooth local homomorphism essentially of finite type is
regular.** -/
theorem isRegularLocalRing_closedFibre (A C : Type u) [CommRing A] [IsLocalRing A] [CommRing C]
    [IsLocalRing C] [Algebra A C] [IsLocalHom (algebraMap A C)] [Algebra.FormallySmooth A C]
    [Algebra.EssFiniteType A C] :
    IsRegularLocalRing (C ⧸ (maximalIdeal A).map (algebraMap A C)) := by
  set I := (maximalIdeal A).map (algebraMap A C) with hI
  have hle : I ≤ maximalIdeal C :=
    Ideal.map_le_iff_le_comap.2 fun a ha h ↦ ha (isUnit_of_map_unit (algebraMap A C) a h)
  have : Nontrivial (C ⧸ I) := Ideal.Quotient.nontrivial_iff.2 fun h ↦
    (maximalIdeal.isMaximal C).ne_top (top_le_iff.1 (h ▸ hle))
  have : IsLocalRing (C ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let K := ResidueField A
  let e : K ⊗[A] C ≃ₐ[A] C ⧸ I :=
    (Algebra.TensorProduct.comm A K C).trans
      ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot C (maximalIdeal A)).restrictScalars
        A).symm
  let : Algebra K (C ⧸ I) := Ideal.Quotient.algebraQuotientOfLEComap (Ideal.le_comap_map)
  have : IsScalarTower A K (C ⧸ I) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eK : K ⊗[A] C ≃ₐ[K] C ⧸ I :=
    AlgEquiv.ofCommutes e.toRingEquiv fun a ↦ by
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
      change e (algebraMap A (K ⊗[A] C) a) = algebraMap A (C ⧸ I) a
      exact e.commutes a
  have : Algebra.FormallySmooth K (C ⧸ I) := Algebra.FormallySmooth.of_equiv eK
  have : Algebra.EssFiniteType A (C ⧸ I) := Algebra.EssFiniteType.comp A C _
  have : Algebra.EssFiniteType K (C ⧸ I) := Algebra.EssFiniteType.of_comp A K _
  exact TauCeti.IsRegularLocalRing.of_formallySmooth (R := K)

/-- **Parameters of a flat local ring over a regular local ring with regular closed fibre**: a
regular system of `A` is part of one of `C`, the first members. -/
theorem exists_parameters_of_flat {A C : Type u} [CommRing A] [IsRegularLocalRing A] [CommRing C]
    [IsRegularLocalRing C] [Algebra A C] [Module.Flat A C] [IsLocalHom (algebraMap A C)]
    [IsRegularLocalRing (C ⧸ (maximalIdeal A).map (algebraMap A C))] {d : ℕ} {x : Fin d → A}
    (hx : IsRegularParameters x) :
    ∃ (n : ℕ) (h : d ≤ n) (z : Fin n → C), IsRegularParameters z ∧
      ∀ i, z (Fin.castLE h i) = algebraMap A C (x i) := by
  set I := (maximalIdeal A).map (algebraMap A C) with hI
  obtain ⟨e, y, hy⟩ := exists_isRegularParameters (C ⧸ I)
  choose y' hy' using fun i ↦ Ideal.Quotient.mk_surjective (y i)
  refine ⟨d + e, Nat.le_add_right d e, Fin.append (fun i ↦ algebraMap A C (x i)) y', ?_,
    fun i ↦ ?_⟩
  swap
  · exact Fin.append_left (fun i ↦ algebraMap A C (x i)) y' i
  have hle : I ≤ maximalIdeal C :=
    Ideal.map_le_iff_le_comap.2 fun a ha h ↦ ha (isUnit_of_map_unit (algebraMap A C) a h)
  have hmax : (maximalIdeal C).map (Ideal.Quotient.mk I) = maximalIdeal (C ⧸ I) := by
    have : IsLocalHom (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective.isLocalHom
    exact IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hyC : (Ideal.span (Set.range y')).map (Ideal.Quotient.mk I) = maximalIdeal (C ⧸ I) := by
    rw [Ideal.map_span, ← Set.range_comp, ← hy.span_eq]
    exact congrArg _ (congrArg _ (funext hy'))
  have hspan : Ideal.span (Set.range (Fin.append (fun i ↦ algebraMap A C (x i)) y')) =
      maximalIdeal C := by
    have h1 : Ideal.span (Set.range (Fin.append (fun i ↦ algebraMap A C (x i)) y')) =
        I ⊔ Ideal.span (Set.range y') := by
      have h2 : Set.range (Fin.append (fun i ↦ algebraMap A C (x i)) y') =
          Set.range (fun i ↦ algebraMap A C (x i)) ∪ Set.range y' := by
        ext c
        constructor
        · rintro ⟨i, rfl⟩
          induction i using Fin.addCases with
          | left i => exact Or.inl ⟨i, (Fin.append_left (fun i ↦ algebraMap A C (x i)) y' i).symm⟩
          | right i => exact Or.inr ⟨i, (Fin.append_right (fun i ↦ algebraMap A C (x i)) y' i).symm⟩
        · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
          exacts [⟨Fin.castAdd e i, Fin.append_left (fun i ↦ algebraMap A C (x i)) y' i⟩,
            ⟨Fin.natAdd d i, Fin.append_right (fun i ↦ algebraMap A C (x i)) y' i⟩]
      rw [h2, Ideal.span_union, hI, ← hx.span_eq, Ideal.map_span, ← Set.range_comp]
      rfl
    rw [h1]
    have hyle : Ideal.span (Set.range y') ≤ maximalIdeal C := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have h3 : Ideal.Quotient.mk I (y' i) ∈ maximalIdeal (C ⧸ I) := by
        rw [hy']
        exact hy.mem_maximalIdeal i
      rw [← hmax] at h3
      obtain ⟨c, hc, e'⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h3
      have h4 : y' i - c ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, e', sub_self]
      simpa using add_mem (hle h4) hc
    refine le_antisymm (sup_le hle hyle) fun c hc ↦ ?_
    have h3 : Ideal.Quotient.mk I c ∈ (Ideal.span (Set.range y')).map (Ideal.Quotient.mk I) := by
      rw [hyC, ← hmax]
      exact Ideal.mem_map_of_mem _ hc
    obtain ⟨b, hb, e'⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h3
    have h4 : c - b ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, e', sub_self]
    simpa using add_mem (Submodule.mem_sup_left (T := Ideal.span (Set.range y')) h4)
      (Submodule.mem_sup_right (S := I) hb)
  refine ⟨hspan, ?_⟩
  have : (maximalIdeal C).LiesOver (maximalIdeal A) :=
    ⟨(IsLocalRing.maximalIdeal_comap (algebraMap A C)).symm⟩
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A)
    (maximalIdeal C)
  rw [← hI, hmax] at h
  have h' := congrArg (fun a : ℕ∞ ↦ (a : WithBot ℕ∞)) h
  simp only [WithBot.coe_add, IsLocalRing.maximalIdeal_height_eq_ringKrullDim] at h'
  rw [h', hx.ringKrullDim_eq, hy.ringKrullDim_eq]
  push_cast
  rfl

namespace UnramifiedDatum

variable {k : Type u} [Field k] [PerfectField k] (S : UnramifiedDatum k)

/-- **Restriction to the residue field commutes with a flat local homomorphism with regular closed
fibre**, in particular with a formally smooth one. -/
theorem restrictAlong_flat {A C : Type u} [CommRing A] [IsRegularLocalRing A] [IsDomain A]
    [Algebra k A] [Algebra.EssFiniteType k A] [CommRing C] [IsRegularLocalRing C] [IsDomain C]
    [Algebra k C] [Algebra.EssFiniteType k C] [Algebra A C] [Module.Flat A C]
    [IsLocalHom (algebraMap A C)]
    [IsRegularLocalRing (C ⧸ (maximalIdeal A).map (algebraMap A C))] (F E : Type u) [Field F]
    [Algebra A F] [IsFractionRing A F] [Field E] [Algebra C E] [IsFractionRing C E]
    (φF : F →+* E) (hφF : ∀ a, φF (algebraMap A F a) = algebraMap C E (algebraMap A C a))
    {K L : Type u} [Field K] [Field L] (χ : A →+* K) (hχ : Function.Surjective χ)
    (χC : C →+* L) (hχC : Function.Surjective χC) (j : K →+* L)
    (hj : ∀ a, χC (algebraMap A C a) = j (χ a)) (α : S.unramifiedOn A F)
    (β : S.unramifiedOn C E) (hβ : β.1 = S.map φF α.1) :
    S.restrictAlong χC hχC E L β = S.map j (S.restrictAlong χ hχ F K α) := by
  obtain ⟨d, x, hx⟩ := exists_isRegularParameters A
  obtain ⟨n, h, z, hz, hzx⟩ := exists_parameters_of_flat (C := C) hx
  rw [S.restrictAlong_field F K χ hχ x hx, S.restrictAlong_field E L χC hχC z hz]
  exact S.flag_map (algebraMap A C) h x hx z hz hzx F E φF hφF χ hχ χC hχC j hj α β hβ

end UnramifiedDatum

/-- **Unramified classes stay unramified along a flat local homomorphism**: a point of codimension
one of `C` lies over a point of codimension at most one of `A` (going down). -/
theorem UnramifiedTheory.map_mem_unramifiedOn_of_flat (T : UnramifiedTheory.{u})
    {A C F E : Type u} [CommRing A] [IsRegularLocalRing A] [IsDomain A] [CommRing C]
    [IsRegularLocalRing C] [IsDomain C] [Algebra A C] [Module.Flat A C] [Field F] [Algebra A F]
    [IsFractionRing A F] [Field E] [Algebra C E] [IsFractionRing C E] (φ : F →+* E)
    (hφ : ∀ a, φ (algebraMap A F a) = algebraMap C E (algebraMap A C a)) {α : T.obj F}
    (hα : α ∈ T.unramifiedOn A F) : T.map φ α ∈ T.unramifiedOn C E := by
  refine (T.mem_unramifiedOn_iff _).2 fun z ↦ ?_
  set p : Ideal A := z.asIdeal.under A with hp
  have : p.IsPrime := z.isPrime.under A
  have : z.asIdeal.LiesOver p := ⟨rfl⟩
  have hle : p.height ≤ 1 := by
    have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p z.asIdeal
    rw [z.height_asIdeal] at h
    exact h ▸ self_le_add_right _ _
  have hmem : ∀ a, a ∈ p ↔ algebraMap A C a ∈ z.asIdeal := fun _ ↦ Iff.rfl
  rcases eq_or_lt_of_le hle with h1 | h0
  · let y : HeightOnePoint A := HeightOnePoint.ofHeight p h1
    have hy : ∀ a, a ∈ y.asIdeal ↔ algebraMap A C a ∈ z.asIdeal := hmem
    let := φ.toAlgebra
    have : (y.valuation F).HasExtension (z.valuation E) := by
      refine ⟨Valuation.isEquiv_iff_val_le_one.2 fun {x} ↦ ?_⟩
      change y.valuation F x ≤ 1 ↔ z.valuation E (φ x) ≤ 1
      constructor
      · intro hx
        obtain ⟨a, s, hs, e⟩ := (y.valuation_le_one_iff F x).1 hx
        refine (z.valuation_le_one_iff E _).2 ⟨algebraMap A C a, algebraMap A C s,
          fun h ↦ hs ((hy s).2 h), ?_⟩
        rw [← hφ, ← map_mul, e, hφ]
      · intro hx
        by_contra hlt
        rw [not_le] at hlt
        have hx0 : x ≠ 0 := by
          rintro rfl
          simp at hlt
        have h2 : y.valuation F x⁻¹ < 1 := by
          rw [map_inv₀]
          exact (inv_lt_one₀ (lt_trans zero_lt_one hlt)).2 hlt
        obtain ⟨a, s, hs, e⟩ := (y.valuation_le_one_iff F x⁻¹).1 h2.le
        have ha : a ∈ y.asIdeal := by
          rw [← y.valuation_algebraMap_lt_one_iff F, ← e, map_mul,
            y.valuation_algebraMap_eq_one F hs, mul_one]
          exact h2
        have h3 : z.valuation E (φ x⁻¹) < 1 := by
          have := congrArg (z.valuation E) (congrArg φ e)
          rw [map_mul, map_mul, hφ, hφ,
            z.valuation_algebraMap_eq_one E fun h ↦ hs ((hy s).2 h), mul_one] at this
          rw [this, z.valuation_algebraMap_lt_one_iff]
          exact (hy a).1 ha
        rw [map_inv₀, map_inv₀] at h3
        have h4 : 0 < z.valuation E (φ x) := (Valuation.pos_iff _).2 ((map_ne_zero _).2 hx0)
        exact absurd ((inv_lt_one₀ h4).1 h3) (not_lt.2 hx)
    obtain ⟨t, ht⟩ := y.exists_ord_eq_one F
    exact T.map_mem (y.valuation F) (z.valuation E) t ht ((T.mem_unramifiedOn_iff _).1 hα y)
  · have h0' : p = ⊥ := by
      have : p.height = 0 := Order.lt_one_iff.1 h0
      have h1 := Ideal.height_eq_zero_iff.1 this
      rw [IsDomain.minimalPrimes_eq_singleton_bot] at h1
      exact h1
    refine T.map_mem_of_ord_eq_zero φ _ (fun u ↦ ?_) α
    have hu : ∀ x : F, x ≠ 0 → z.valuation E (φ x) ≤ 1 := fun x _ ↦ by
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A x
      have hb' : algebraMap A C b ∉ z.asIdeal := fun h ↦ by
        have : b ∈ p := (hmem b).2 h
        rw [h0', Ideal.mem_bot] at this
        exact nonZeroDivisors.ne_zero hb this
      rw [map_div₀, hφ, hφ, map_div₀, z.valuation_algebraMap_eq_one E hb', div_one]
      exact z.valuation_algebraMap_le_one E _
    have h1 := hu _ u.ne_zero
    have h2 := hu _ (inv_ne_zero u.ne_zero)
    rw [map_inv₀, map_inv₀] at h2
    have h3 : z.valuation E (φ u) = 1 := by
      have h4 : 0 < z.valuation E (φ u) :=
        (Valuation.pos_iff _).2 ((map_ne_zero _).2 u.ne_zero)
      exact le_antisymm h1 ((inv_le_one₀ h4).1 h2)
    simp [Valuation.ord_def, h3]

namespace UnramifiedDatum

variable {k : Type u} [Field k] [PerfectField k] (S : UnramifiedDatum k)

/-! ### The graph of a local homomorphism -/

section Graph

open Algebra.TensorProduct

variable {A B : Type u} [CommRing A] [IsRegularLocalRing A] [IsDomain A] [Algebra k A]
  [Algebra.EssFiniteType k A] [CommRing B] [IsRegularLocalRing B] [IsDomain B] [Algebra k B]
  [Algebra.EssFiniteType k B] (φ : A →ₐ[k] B)

/-- The multiplication of the graph, `A ⊗[k] B → B`. -/
def graphMul : A ⊗[k] B →ₐ[k] B :=
  Algebra.TensorProduct.lift φ (AlgHom.id k B) fun _ _ ↦ Commute.all _ _

/-- The prime of `A ⊗[k] B` at the closed point of the graph. -/
def graphPrime : Ideal (A ⊗[k] B) :=
  (maximalIdeal B).comap (graphMul φ).toRingHom

instance : (graphPrime φ).IsPrime :=
  Ideal.IsPrime.comap _

/-- The local ring of `A ⊗[k] B` at the graph. -/
abbrev GraphRing : Type u := Localization.AtPrime (graphPrime φ)

/-- The map from the local ring of the graph onto `B`. -/
def graphMap : GraphRing φ →+* B :=
  IsLocalization.lift (M := (graphPrime φ).primeCompl) (g := (graphMul φ).toRingHom) fun s ↦
    notMem_maximalIdeal.1 s.2

theorem graphMap_algebraMap (t : A ⊗[k] B) :
    graphMap φ (algebraMap (A ⊗[k] B) (GraphRing φ) t) = graphMul φ t :=
  IsLocalization.lift_eq _ t

theorem graphMap_surjective : Function.Surjective (graphMap φ) := fun b ↦
  ⟨algebraMap (A ⊗[k] B) (GraphRing φ) (1 ⊗ₜ b), by
    rw [graphMap_algebraMap]
    simp [graphMul]⟩

theorem graphMap_algebraMap_left (a : A) : graphMap φ (algebraMap A (GraphRing φ) a) = φ a := by
  rw [IsScalarTower.algebraMap_apply A (A ⊗[k] B) (GraphRing φ), graphMap_algebraMap]
  change graphMul φ (a ⊗ₜ 1) = φ a
  simp [graphMul]

instance : Algebra.EssFiniteType k (A ⊗[k] B) := Algebra.EssFiniteType.comp k A _

instance : IsNoetherianRing (A ⊗[k] B) := Algebra.EssFiniteType.isNoetherianRing k _

instance : Algebra.EssFiniteType k (GraphRing φ) := Algebra.EssFiniteType.comp k (A ⊗[k] B) _

instance : Module.Flat A (GraphRing φ) := Module.Flat.trans A (A ⊗[k] B) _

instance : Algebra.FormallySmooth A (GraphRing φ) := by
  have := formallySmooth_of_perfectField k B
  have : Algebra.FormallySmooth (A ⊗[k] B) (GraphRing φ) :=
    Algebra.FormallySmooth.of_isLocalization (graphPrime φ).primeCompl
  exact Algebra.FormallySmooth.comp A (A ⊗[k] B) _

instance : Algebra.EssFiniteType A (GraphRing φ) := Algebra.EssFiniteType.comp A (A ⊗[k] B) _

instance : IsRegularLocalRing (GraphRing φ) := by
  have := formallySmooth_of_perfectField k A
  have : Algebra.FormallySmooth k (GraphRing φ) := Algebra.FormallySmooth.comp k A _
  exact TauCeti.IsRegularLocalRing.of_formallySmooth (R := k)

instance : IsDomain (GraphRing φ) := TauCeti.IsRegularLocalRing.isDomain

variable [IsLocalHom φ]

instance : IsLocalHom (algebraMap A (GraphRing φ)) :=
  ⟨fun a h ↦ by
    have h' := h.map (graphMap φ)
    rw [graphMap_algebraMap_left] at h'
    exact isUnit_of_map_unit φ a h'⟩

theorem algebraMap_graphRing_injective :
    Function.Injective (algebraMap A (GraphRing φ)) :=
  have : Module.FaithfullyFlat A (GraphRing φ) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  FaithfulSMul.algebraMap_injective A (GraphRing φ)

variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]

instance : IsRegularLocalRing
    (GraphRing φ ⧸ (maximalIdeal A).map (algebraMap A (GraphRing φ))) :=
  isRegularLocalRing_closedFibre A (GraphRing φ)

/-- The map of the fraction fields from `A` to the local ring of the graph. -/
def graphFieldMap : F →+* FractionRing (GraphRing φ) :=
  IsFractionRing.lift (A := A) (K := F)
    (g := (algebraMap (GraphRing φ) (FractionRing (GraphRing φ))).comp
      (algebraMap A (GraphRing φ)))
    ((IsFractionRing.injective (GraphRing φ) (FractionRing (GraphRing φ))).comp
      (algebraMap_graphRing_injective φ))

theorem graphFieldMap_algebraMap (a : A) :
    graphFieldMap φ F (algebraMap A F a) =
      algebraMap (GraphRing φ) (FractionRing (GraphRing φ)) (algebraMap A (GraphRing φ) a) :=
  IsFractionRing.lift_algebraMap _ a

/-- The class of `α` pulled back to the local ring of the graph. -/
def graphClass : S.unramifiedOn A F →+
    S.unramifiedOn (GraphRing φ) (FractionRing (GraphRing φ)) :=
  ((S.map (graphFieldMap φ F)).comp (S.unramifiedOn A F).subtype).codRestrict _ fun α ↦
    S.toUnramifiedTheory.map_mem_unramifiedOn_of_flat _ (graphFieldMap_algebraMap φ F) α.2

variable (K : Type u) [Field K] [Algebra B K] [IsFractionRing B K]

/-- **The pullback of unramified classes along a local homomorphism** `φ : A → B`, with values in
`M(Frac B)`: the pullback to the local ring of the graph, followed by the restriction to
`Spec B` (Morel's `s(φ) = s(Γ) ∘ s(pr)`). -/
def pullback : S.unramifiedOn A F →+ S.obj K :=
  (S.restrictAlong (graphMap φ) (graphMap_surjective φ) (FractionRing (GraphRing φ)) K).comp
    (S.graphClass φ F)

theorem pullback_mem (α : S.unramifiedOn A F) : S.pullback φ F K α ∈ S.unramifiedOn B K :=
  S.restrictAlong_mem (graphMap φ) (graphMap_surjective φ) (F := FractionRing (GraphRing φ))
    (K := K) (S.graphClass φ F α)

/-- **Functoriality at the closed points**: the restriction of the pullback to the residue field
of `B` is the restriction of `α` to the residue field of `A`, mapped along the map of the residue
fields. -/
theorem restrictAlong_pullback {K₀ L : Type u} [Field K₀] [Field L] (χ : A →+* K₀)
    (hχ : Function.Surjective χ) (χ' : B →+* L) (hχ' : Function.Surjective χ') (j : K₀ →+* L)
    (hj : ∀ a, χ' (φ a) = j (χ a)) (α : S.unramifiedOn A F) :
    S.restrictAlong χ' hχ' K L ⟨_, S.pullback_mem φ F K α⟩ =
      S.map j (S.restrictAlong χ hχ F K₀ α) := by
  have h := S.restrictAlong_comp (graphMap φ) (graphMap_surjective φ) χ' hχ'
    (F := FractionRing (GraphRing φ)) (F' := K) (K := L) (S.graphClass φ F α)
  change _ = S.restrictAlong χ' hχ' K L ⟨_, S.pullback_mem φ F K α⟩ at h
  rw [← h]
  refine S.restrictAlong_flat F (FractionRing (GraphRing φ)) (graphFieldMap φ F)
    (graphFieldMap_algebraMap φ F) χ hχ _ (hχ'.comp (graphMap_surjective φ)) j (fun a ↦ ?_) α _
    rfl
  rw [RingHom.comp_apply, graphMap_algebraMap_left, hj]

/-- **The pullback is the value of `α` at the point `ker φ`**, mapped into the fraction field of
`B`. Here `A'` is the local ring of `A` at `ker φ`, `χ` the map onto its residue field and `j` the
map from there to `Frac B`. -/
theorem pullback_eq_map_restrictAlong (p : Ideal A) [p.IsPrime]
    (hp : ∀ a, a ∈ p ↔ φ a = 0) {A' : Type u} [CommRing A']
    [IsRegularLocalRing A'] [IsDomain A'] [Algebra k A'] [Algebra.EssFiniteType k A']
    [Algebra A A'] [IsLocalization.AtPrime A' p] [Algebra A' F] [IsScalarTower A A' F]
    [IsFractionRing A' F] {K₀ : Type u} [Field K₀] (χ : A' →+* K₀) (hχ : Function.Surjective χ)
    (j : K₀ →+* K) (hj : ∀ a, j (χ (algebraMap A A' a)) = algebraMap B K (φ a))
    (α : S.unramifiedOn A F) (α' : S.unramifiedOn A' F) (hα : α'.1 = α.1) :
    S.pullback φ F K α = S.map j (S.restrictAlong χ hχ F K₀ α') := by
  set Q := RingHom.ker (graphMap φ) with hQ
  have : Q.IsPrime := RingHom.ker_isPrime _
  let C := GraphRing φ
  let C' := Localization.AtPrime Q
  let := localizationAlgebra (F := FractionRing C) Q
  have := localization_isScalarTower (F := FractionRing C) Q
  have := localization_isFractionRing (F := FractionRing C) Q
  have : IsRegularLocalRing C' := isRegularLocalRing_atPrime k C Q
  have : IsDomain C' :=
    IsLocalization.isDomain_localization Q.primeCompl_le_nonZeroDivisors
  have : Algebra.EssFiniteType k C' := Algebra.EssFiniteType.comp k C _
  obtain ⟨χ', hχ', hχ'f⟩ := exists_residueMap (graphMap φ) (graphMap_surjective φ) C' K Q hQ
  have hu : ∀ s : p.primeCompl, IsUnit (algebraMap A C' s) := fun s ↦ by
    have h : algebraMap A C (s : A) ∈ Q.primeCompl := fun h ↦ by
      have h' : graphMap φ (algebraMap A C (s : A)) = 0 := h
      rw [graphMap_algebraMap_left] at h'
      exact s.2 ((hp _).2 h')
    rw [IsScalarTower.algebraMap_apply A C C']
    exact IsLocalization.map_units C' (M := Q.primeCompl) ⟨_, h⟩
  let : Algebra A' C' :=
    (IsLocalization.lift (M := p.primeCompl) (g := algebraMap A C') hu).toAlgebra
  have : IsScalarTower A A' C' :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (IsLocalization.lift_eq hu a).symm
  have : Module.Flat A C' := Module.Flat.trans A C C'
  have : Module.Flat A' C' := (Module.flat_iff_of_isLocalization A' p.primeCompl C').2 this
  have : Algebra.FormallySmooth A C' :=
    have : Algebra.FormallySmooth C C' := Algebra.FormallySmooth.of_isLocalization Q.primeCompl
    Algebra.FormallySmooth.comp A C C'
  have : Algebra.FormallySmooth A' C' := Algebra.FormallySmooth.localization_base p.primeCompl
  have : Algebra.EssFiniteType A C' := Algebra.EssFiniteType.comp A C C'
  have : Algebra.EssFiniteType A' C' := Algebra.EssFiniteType.of_comp A A' C'
  have hcomp : ∀ a, χ' (algebraMap A' C' a) = j (χ a) := by
    have h : χ'.comp (algebraMap A' C') = j.comp χ := by
      refine IsLocalization.ringHom_ext p.primeCompl (RingHom.ext fun a ↦ ?_)
      change χ' (algebraMap A' C' (algebraMap A A' a)) = j (χ (algebraMap A A' a))
      rw [hj, ← IsScalarTower.algebraMap_apply A A' C', IsScalarTower.algebraMap_apply A C C',
        hχ'f, graphMap_algebraMap_left]
    exact DFunLike.congr_fun h
  have : IsLocalHom (algebraMap A' C') := by
    refine ⟨fun a h ↦ ?_⟩
    have h1 : j (χ a) ≠ 0 := hcomp a ▸ (h.map χ').ne_zero
    by_contra hn
    refine h1 ?_
    have : a ∈ RingHom.ker χ := by
      rw [IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective χ hχ)]
      exact hn
    rw [RingHom.mem_ker.1 this, map_zero]
  have := isRegularLocalRing_closedFibre A' C'
  have hφF : ∀ a, graphFieldMap φ F (algebraMap A' F a) =
      algebraMap C' (FractionRing C) (algebraMap A' C' a) := by
    have h : (graphFieldMap φ F).comp (algebraMap A' F) =
        (algebraMap C' (FractionRing C)).comp (algebraMap A' C') := by
      refine IsLocalization.ringHom_ext p.primeCompl (RingHom.ext fun a ↦ ?_)
      change graphFieldMap φ F (algebraMap A' F (algebraMap A A' a)) =
        algebraMap C' (FractionRing C) (algebraMap A' C' (algebraMap A A' a))
      rw [← IsScalarTower.algebraMap_apply A A' F, graphFieldMap_algebraMap,
        ← IsScalarTower.algebraMap_apply A A' C', IsScalarTower.algebraMap_apply A C C',
        ← IsScalarTower.algebraMap_apply C C' (FractionRing C)]
    exact DFunLike.congr_fun h
  have hβ : (S.graphClass φ F α).1 ∈ S.unramifiedOn C' (FractionRing C) :=
    mem_unramifiedOn_localization S.toUnramifiedTheory Q C' (S.graphClass φ F α).2
  have h1 : S.pullback φ F K α = S.restrictAlong χ' hχ' (FractionRing C) K ⟨_, hβ⟩ := by
    obtain ⟨n, x, hx⟩ := exists_isRegularParameters C'
    rw [S.restrictAlong_field (FractionRing C) K χ' hχ' x hx]
    exact S.restrictAlong_eq (graphMap φ) (graphMap_surjective φ) (FractionRing C) K Q hQ χ' hχ'
      hχ'f x hx (S.graphClass φ F α)
  rw [h1]
  exact S.restrictAlong_flat F (FractionRing C) (graphFieldMap φ F) hφF χ hχ χ' hχ' j hcomp α' _
    (congrArg (S.map (graphFieldMap φ F)) hα.symm)

end Graph

end UnramifiedDatum

end AtlasOfSpheres

end
