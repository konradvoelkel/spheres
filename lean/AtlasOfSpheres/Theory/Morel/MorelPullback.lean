import AtlasOfSpheres.Theory.Morel.MorelRestriction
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

## Generality

For a perfect field `k` and a local `k`-algebra homomorphism `φ : A → B` of regular local rings that
are essentially of finite type over `k`, with `A` and `B` domains. The graph ring `GraphRing φ` is
defined for any `k`-algebra `A` and any regular local `k`-algebra `B`.

## References

Morel, *`𝔸¹`-algebraic topology over a field*, manuscript: Lemma 1.12, pp. 28–29.
-/

universe u

open TauCeti IsLocalRing

open scoped WithZero TensorProduct


noncomputable section

namespace AtlasOfSpheres

/-! ### Homomorphisms that carry parameters to parameters -/

/-- A homomorphism from a noetherian local ring to a domain is injective if its kernel lies in an
ideal `(ϖ)` with `ϖ` in the maximal ideal but not in the kernel (Nakayama's lemma). -/
theorem injective_of_ker_le_span {A C : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing C] [IsDomain C] (φ : A →+* C) {ϖ : A} (hϖ : ϖ ∈ maximalIdeal A) (h0 : φ ϖ ≠ 0)
    (h : ∀ a, φ a = 0 → a ∈ Ideal.span {ϖ}) : Function.Injective φ := by
  refine (RingHom.injective_iff_ker_eq_bot φ).2 <| Submodule.eq_bot_of_le_smul_of_le_jacobson
    (maximalIdeal A) _ (RingHom.ker φ).fg_of_isNoetherianRing (fun a ha ↦ ?_)
    (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 (h a ha)
  rw [RingHom.mem_ker, map_mul] at ha
  exact Submodule.smul_mem_smul hϖ ((mul_eq_zero.1 ha).resolve_left h0)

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
    let := hx.isField.toField
    exact φ.injective
  | succ d ih =>
    intro A C _ _ _ _ _ _ φ n h x hx z hz hzx
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h0 : z 0 = φ (x 0) := hzx 0
    obtain ⟨_, hx'⟩ := hx.quotient
    obtain ⟨_, hz'⟩ := hz.quotient
    have : IsRegularLocalRing (A ⧸ Ideal.span {x 0}) := hx'.isRegularLocalRing
    have : IsRegularLocalRing (C ⧸ Ideal.span {z 0}) := hz'.isRegularLocalRing
    have hle : Ideal.span {x 0} ≤ (Ideal.span {z 0}).comap φ := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, ← h0]
      exact Ideal.mem_span_singleton_self _
    have hinj := ih (Ideal.quotientMap (Ideal.span {z 0}) φ hle) (Nat.le_of_succ_le_succ h) _ hx'
      _ hz' (fun i ↦ by
        change Ideal.Quotient.mk _ (z (Fin.castLE (Nat.le_of_succ_le_succ h) i).succ) =
          Ideal.Quotient.mk _ (φ (x i.succ))
        rw [← hzx i.succ]
        rfl)
    refine injective_of_ker_le_span φ (hx.mem_maximalIdeal 0) (h0 ▸ hz.apply_ne_zero 0)
      fun a ha ↦ ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply hinj
    rw [map_zero, Ideal.quotientMap_mk, ha, map_zero]

namespace UnramifiedDatum

variable {k : Type u} [Field k] [PerfectField k] (S : UnramifiedDatum k)

/-- The flag of a class that comes from a field inside `C` is that class. -/
theorem flag_constant {F₀ L : Type u} [Field F₀] [Field L] (α₀ : S.obj F₀) {n : ℕ} :
    ∀ {C : Type u} [CommRing C] [IsDomain C] [IsRegularLocalRing C] [Algebra k C]
    [Algebra.EssFiniteType k C] (z : Fin n → C) (hz : IsRegularParameters z) (F : Type u)
    [Field F] [Algebra C F] [IsFractionRing C F] (χ : C →+* L) (hχ : Function.Surjective χ)
    (ψ : F₀ →+* C) (β : S.unramifiedOn C F) (_ : β.val = S.map ((algebraMap C F).comp ψ) α₀),
    S.flag z hz F χ hχ β = S.map (χ.comp ψ) α₀ := by
  induction n with
  | zero =>
    intro C _ _ _ _ _ z hz F _ _ _ χ hχ ψ β hβ
    simp only [flag, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype]
    rw [hβ, S.toUnramifiedTheory.map_map]
    refine congrArg (fun φ ↦ S.map φ α₀) (RingHom.ext fun a ↦ congrArg χ ?_)
    exact (RingEquiv.symm_apply_eq _).2 rfl
  | succ n ih =>
    intro C _ _ _ _ _ z hz F _ _ _ χ hχ ψ β hβ
    obtain ⟨_, hz'⟩ := hz.quotient
    have : IsRegularLocalRing (C ⧸ Ideal.span {z 0}) := hz'.isRegularLocalRing
    let χ' : C ⧸ Ideal.span {z 0} →+* L :=
      Ideal.Quotient.lift _ χ fun a ha ↦ hz.span_singleton_le_ker hχ 0 ha
    have hχ' : Function.Surjective χ' := Ideal.Quotient.lift_surjective_of_surjective _ _ hχ
    let F' := FractionRing (C ⧸ Ideal.span {z 0})
    rw [S.flag_succ z hz F χ hχ (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective Ideal.mk_ker
      F' χ' hχ' (fun _ ↦ rfl)]
    refine ih _ hz' F' χ' hχ' ((Ideal.Quotient.mk (Ideal.span {z 0})).comp ψ) _ ?_
    -- the step of a constant class
    refine (S.evalAt_map_of_trivial _ F _ _ ψ α₀ β hβ).trans ?_
    rw [RingHom.comp_assoc]

/-- Without parameters `A` is its fraction field, and the flag is the map along `F ≅ A → K`. -/
theorem exists_flag_zero_eq {A : Type u} [CommRing A] [IsDomain A] [IsRegularLocalRing A]
    [Algebra k A] [Algebra.EssFiniteType k A] (x : Fin 0 → A) (hx : IsRegularParameters x)
    (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F] {K : Type u} [Field K]
    (χ : A →+* K) (hχ : Function.Surjective χ) :
    ∃ e : A ≃+* F, (∀ a, e a = algebraMap A F a) ∧ ∀ α : S.unramifiedOn A F,
      S.flag x hx F χ hχ α = S.map (χ.comp e.symm.toRingHom) α.val := by
  have hF : Function.Surjective (algebraMap A F) :=
    IsFractionRing.surjective_iff_isField.2 hx.isField
  refine ⟨RingEquiv.ofBijective (algebraMap A F) ⟨IsFractionRing.injective A F, hF⟩,
    fun _ ↦ rfl, fun α ↦ ?_⟩
  simp only [flag, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype]

/-- `flag_map` for the empty system of `A`: then `A` is a field, its flag is the map along
`A ≅ Frac A → K`, and the class pulled back to `C` is constant. -/
theorem flag_map_zero {A C : Type u} [CommRing A] [IsDomain A] [IsRegularLocalRing A]
    [Algebra k A] [Algebra.EssFiniteType k A] [CommRing C] [IsDomain C] [IsRegularLocalRing C]
    [Algebra k C] [Algebra.EssFiniteType k C] (φ : A →+* C) {n : ℕ} (x : Fin 0 → A)
    (hx : IsRegularParameters x) (z : Fin n → C) (hz : IsRegularParameters z) (F E : Type u)
    [Field F] [Algebra A F] [IsFractionRing A F] [Field E] [Algebra C E] [IsFractionRing C E]
    (φF : F →+* E) (hφF : ∀ a, φF (algebraMap A F a) = algebraMap C E (φ a)) {K L : Type u}
    [Field K] [Field L] (χ : A →+* K) (hχ : Function.Surjective χ) (χC : C →+* L)
    (hχC : Function.Surjective χC) (j : K →+* L) (hj : ∀ a, χC (φ a) = j (χ a))
    (α : S.unramifiedOn A F) (β : S.unramifiedOn C E) (hβ : β.val = S.map φF α.val) :
    S.flag z hz E χC hχC β = S.map j (S.flag x hx F χ hχ α) := by
  obtain ⟨e, he, hR⟩ := S.exists_flag_zero_eq x hx F χ hχ
  rw [hR, S.toUnramifiedTheory.map_map,
    S.flag_constant α.val z hz E χC hχC (φ.comp e.symm.toRingHom) β ?_]
  · refine congrArg (fun f ↦ S.map f α.val) (RingHom.ext fun w ↦ ?_)
    exact hj (e.symm w)
  · rw [hβ]
    refine congrArg (fun f ↦ S.map f α.val) (RingHom.ext fun w ↦ ?_)
    obtain ⟨a, rfl⟩ := e.surjective w
    rw [he, hφF, ← he]
    exact congrArg (fun c ↦ algebraMap C E (φ c)) (e.symm_apply_apply a).symm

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
    (β : S.unramifiedOn C E) (_ : β.val = S.map φF α.val),
    S.flag z hz E χC hχC β = S.map j (S.flag x hx F χ hχ α) := by
  induction d with
  | zero =>
    intro A C _ _ _ _ _ _ _ _ _ _ φ n _ x hx z hz _ F E _ _ _ _ _ _ φF hφF K L _ _ χ hχ χC hχC
      j hj α β hβ
    exact S.flag_map_zero φ x hx z hz F E φF hφF χ hχ χC hχC j hj α β hβ
  | succ d ih =>
    intro A C _ _ _ _ _ _ _ _ _ _ φ n h x hx z hz hzx F E _ _ _ _ _ _ φF hφF K L _ _ χ hχ χC hχC
      j hj α β hβ
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h0 : z 0 = φ (x 0) := hzx 0
    obtain ⟨_, hx'⟩ := hx.quotient
    obtain ⟨_, hz'⟩ := hz.quotient
    have : IsRegularLocalRing (A ⧸ Ideal.span {x 0}) := hx'.isRegularLocalRing
    have : IsRegularLocalRing (C ⧸ Ideal.span {z 0}) := hz'.isRegularLocalRing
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
    let φF' : F' →+* E' := IsFractionRing.map hinj
    have hφF' : ∀ a, φF' (algebraMap (A ⧸ Ideal.span {x 0}) F' a) =
        algebraMap (C ⧸ Ideal.span {z 0}) E' (φ' a) := fun a ↦ IsLocalization.map_eq _ a
    let χ' : A ⧸ Ideal.span {x 0} →+* K :=
      Ideal.Quotient.lift _ χ fun a ha ↦ hx.span_singleton_le_ker hχ 0 ha
    let χC' : C ⧸ Ideal.span {z 0} →+* L :=
      Ideal.Quotient.lift _ χC fun a ha ↦ hz.span_singleton_le_ker hχC 0 ha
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
    · exact S.restrict_map _ _ _ rfl _ rfl φ φF hφF φF'
        (fun a ↦ (hφF' (Ideal.Quotient.mk _ a)).symm) α β hβ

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

/-- The range of `Fin.append x y` is the union of the ranges of `x` and `y`. -/
private theorem range_append {α : Type*} {m n : ℕ} (x : Fin m → α) (y : Fin n → α) :
    Set.range (Fin.append x y) = Set.range x ∪ Set.range y := by
  rw [← Set.Sum.elim_range, ← Fin.append_comp_sumElim]
  exact (finSumFinEquiv.surjective.range_comp _).symm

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
  have hspan : Ideal.span (Set.range (Fin.append (fun i ↦ algebraMap A C (x i)) y')) =
      maximalIdeal C := by
    have hI' : Ideal.span (Set.range fun i ↦ algebraMap A C (x i)) = I := by
      rw [hI, ← hx.span_eq, Ideal.map_span, ← Set.range_comp]
      rfl
    rw [range_append, Ideal.span_union, hI']
    -- both ideals contain `I` and have the same image in `C ⧸ I`
    rw [← Ideal.comap_map_mk (le_sup_left : I ≤ I ⊔ Ideal.span (Set.range y')),
      ← Ideal.comap_map_mk hle, hmax, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq,
      Ideal.map_span, ← Set.range_comp, ← hy.span_eq]
    exact congrArg (fun z ↦ (Ideal.span (Set.range z)).comap _) (funext hy')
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
    (β : S.unramifiedOn C E) (hβ : β.val = S.map φF α.val) :
    S.restrictAlong χC hχC E L β = S.map j (S.restrictAlong χ hχ F K α) := by
  obtain ⟨d, x, hx⟩ := exists_isRegularParameters A
  obtain ⟨n, h, z, hz, hzx⟩ := exists_parameters_of_flat (C := C) hx
  rw [S.restrictAlong_field F K χ hχ x hx, S.restrictAlong_field E L χC hχC z hz]
  exact S.flag_map (algebraMap A C) h x hx z hz hzx F E φF hφF χ hχ χC hχC j hj α β hβ

end UnramifiedDatum

namespace UnramifiedDatum

variable {k : Type u} [Field k] (S : UnramifiedDatum k)

/-! ### The graph of a local homomorphism -/

section Graph

open Algebra.TensorProduct

variable {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [IsRegularLocalRing B] [Algebra k B]
  (φ : A →ₐ[k] B)

/-- The multiplication of the graph, `A ⊗[k] B → B`. -/
def graphMul : A ⊗[k] B →ₐ[k] B :=
  Algebra.TensorProduct.lift φ (AlgHom.id k B) fun _ _ ↦ Commute.all _ _

/-- The prime of `A ⊗[k] B` at the closed point of the graph. -/
def graphPrime : Ideal (A ⊗[k] B) :=
  (maximalIdeal B).comap (graphMul φ).toRingHom

/-- The prime of `A ⊗[k] B` at the graph is prime. -/
instance : (graphPrime φ).IsPrime :=
  Ideal.IsPrime.comap _

/-- The local ring of `A ⊗[k] B` at the graph. -/
abbrev GraphRing : Type u := Localization.AtPrime (graphPrime φ)

/-- The map from the local ring of the graph onto `B`. -/
def graphMap : GraphRing φ →+* B :=
  IsLocalization.lift (M := (graphPrime φ).primeCompl) (g := (graphMul φ).toRingHom) fun s ↦
    notMem_maximalIdeal.1 s.property

/-- `graphMap` sends the image of `t ∈ A ⊗[k] B` in the local ring of the graph to `graphMul t`. -/
theorem graphMap_algebraMap (t : A ⊗[k] B) :
    graphMap φ (algebraMap (A ⊗[k] B) (GraphRing φ) t) = graphMul φ t :=
  IsLocalization.lift_eq _ t

/-- The map from the local ring of the graph to `B` is surjective. -/
theorem graphMap_surjective : Function.Surjective (graphMap φ) := fun b ↦
  ⟨algebraMap (A ⊗[k] B) (GraphRing φ) (1 ⊗ₜ b), by
    rw [graphMap_algebraMap]
    simp [graphMul]⟩

/-- On `A`, the map from the local ring of the graph to `B` is `φ`. -/
theorem graphMap_algebraMap_left (a : A) : graphMap φ (algebraMap A (GraphRing φ) a) = φ a := by
  rw [IsScalarTower.algebraMap_apply A (A ⊗[k] B) (GraphRing φ), graphMap_algebraMap]
  change graphMul φ (a ⊗ₜ 1) = φ a
  simp [graphMul]

variable [PerfectField k] [IsRegularLocalRing A] [IsDomain A] [Algebra.EssFiniteType k A]
  [IsDomain B] [Algebra.EssFiniteType k B]

/-- `A ⊗[k] B` is essentially of finite type over `k`. -/
instance : Algebra.EssFiniteType k (A ⊗[k] B) := Algebra.EssFiniteType.comp k A _

/-- `A ⊗[k] B` is noetherian. -/
instance : IsNoetherianRing (A ⊗[k] B) := Algebra.EssFiniteType.isNoetherianRing k _

/-- The local ring of the graph is essentially of finite type over `k`. -/
instance : Algebra.EssFiniteType k (GraphRing φ) := Algebra.EssFiniteType.comp k (A ⊗[k] B) _

/-- The local ring of the graph is flat over `A`. -/
instance : Module.Flat A (GraphRing φ) := Module.Flat.trans A (A ⊗[k] B) _

/-- The local ring of the graph is formally smooth over `A`. -/
instance : Algebra.FormallySmooth A (GraphRing φ) := by
  have := formallySmooth_of_perfectField k B
  have : Algebra.FormallySmooth (A ⊗[k] B) (GraphRing φ) :=
    Algebra.FormallySmooth.of_isLocalization (graphPrime φ).primeCompl
  exact Algebra.FormallySmooth.comp A (A ⊗[k] B) _

/-- The local ring of the graph is essentially of finite type over `A`. -/
instance : Algebra.EssFiniteType A (GraphRing φ) := Algebra.EssFiniteType.comp A (A ⊗[k] B) _

/-- The local ring of the graph is a regular local ring. -/
instance : IsRegularLocalRing (GraphRing φ) := by
  have := formallySmooth_of_perfectField k A
  have : Algebra.FormallySmooth k (GraphRing φ) := Algebra.FormallySmooth.comp k A _
  exact TauCeti.IsRegularLocalRing.of_formallySmooth (R := k)

variable [IsLocalHom φ]

/-- The map from `A` to the local ring of the graph is a local homomorphism. -/
instance : IsLocalHom (algebraMap A (GraphRing φ)) :=
  ⟨fun a h ↦ by
    have h' := h.map (graphMap φ)
    rw [graphMap_algebraMap_left] at h'
    exact isUnit_of_map_unit φ a h'⟩

omit [PerfectField k] [IsDomain A] [Algebra.EssFiniteType k A] [IsDomain B]
  [Algebra.EssFiniteType k B] in
/-- The map from `A` to the local ring of the graph is injective. -/
theorem algebraMap_graphRing_injective :
    Function.Injective (algebraMap A (GraphRing φ)) :=
  have : Module.FaithfullyFlat A (GraphRing φ) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  FaithfulSMul.algebraMap_injective A (GraphRing φ)

variable (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]

/-- The closed fibre of `A → GraphRing φ` is a regular local ring. -/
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

omit [IsDomain A] [IsDomain B] in
/-- `F → Frac (GraphRing φ)` extends `A → GraphRing φ` along the fraction fields. -/
theorem graphFieldMap_algebraMap (a : A) :
    graphFieldMap φ F (algebraMap A F a) =
      algebraMap (GraphRing φ) (FractionRing (GraphRing φ)) (algebraMap A (GraphRing φ) a) :=
  IsFractionRing.lift_algebraMap _ a

/-- The class of `α` pulled back to the local ring of the graph. -/
def graphClass : S.unramifiedOn A F →+
    S.unramifiedOn (GraphRing φ) (FractionRing (GraphRing φ)) :=
  ((S.map (graphFieldMap φ F)).comp (S.unramifiedOn A F).subtype).codRestrict _ fun α ↦
    S.toUnramifiedTheory.map_mem_unramifiedOn_of_flat _ (graphFieldMap_algebraMap φ F) α.property

variable (K : Type u) [Field K] [Algebra B K] [IsFractionRing B K]

/-- **The pullback of unramified classes along a local homomorphism** `φ : A → B`, with values in
`M(Frac B)`: the pullback to the local ring of the graph, followed by the restriction to
`Spec B` (Morel's `s(φ) = s(Γ) ∘ s(pr)`). -/
def pullback : S.unramifiedOn A F →+ S.obj K :=
  (S.restrictAlong (graphMap φ) (graphMap_surjective φ) (FractionRing (GraphRing φ)) K).comp
    (S.graphClass φ F)

/-- The pullback of an unramified class of `M(A)` is an unramified class of `M(B)`. -/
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
    (α : S.unramifiedOn A F) (α' : S.unramifiedOn A' F) (hα : α'.val = α.val) :
    S.pullback φ F K α = S.map j (S.restrictAlong χ hχ F K₀ α') := by
  set Q := RingHom.ker (graphMap φ) with hQ
  have : Q.IsPrime := RingHom.ker_isPrime _
  let C := GraphRing φ
  let C' := Localization.AtPrime Q
  let := localizationAlgebra (F := FractionRing C) Q
  have := localization_isScalarTower (F := FractionRing C) Q
  have := localization_isFractionRing (F := FractionRing C) Q
  have : IsRegularLocalRing C' := inferInstanceAs (IsRegularLocalRing (Localization.AtPrime Q))
  have : IsDomain C' :=
    IsLocalization.isDomain_localization Q.primeCompl_le_nonZeroDivisors
  have : Algebra.EssFiniteType k C' := Algebra.EssFiniteType.comp k C _
  obtain ⟨χ', hχ', hχ'f⟩ := exists_residueMap (graphMap φ) (graphMap_surjective φ) C' K Q hQ
  have hu : ∀ s : p.primeCompl, IsUnit (algebraMap A C' s) := fun s ↦ by
    have h : algebraMap A C (s : A) ∈ Q.primeCompl := fun h ↦ by
      have h' : graphMap φ (algebraMap A C (s : A)) = 0 := h
      rw [graphMap_algebraMap_left] at h'
      exact s.property ((hp _).2 h')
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
  have hcomp : ∀ a, χ' (algebraMap A' C' a) = j (χ a) :=
    localization_ringHom_apply_eq p.primeCompl (φ := χ'.comp (algebraMap A' C'))
      (ψ := j.comp χ) fun a ↦ by
        change χ' (algebraMap A' C' (algebraMap A A' a)) = j (χ (algebraMap A A' a))
        rw [hj, ← IsScalarTower.algebraMap_apply A A' C', IsScalarTower.algebraMap_apply A C C',
          hχ'f, graphMap_algebraMap_left]
  have : IsLocalHom (algebraMap A' C') := by
    refine ⟨fun a h ↦ ?_⟩
    have h1 : j (χ a) ≠ 0 := hcomp a ▸ (h.map χ').ne_zero
    by_contra hn
    have ha : a ∈ RingHom.ker χ := IsLocalRing.ker_eq_maximalIdeal χ hχ ▸ hn
    exact h1 (by rw [RingHom.mem_ker.1 ha, map_zero])
  have := isRegularLocalRing_closedFibre A' C'
  have hφF : ∀ a, graphFieldMap φ F (algebraMap A' F a) =
      algebraMap C' (FractionRing C) (algebraMap A' C' a) :=
    localization_ringHom_apply_eq p.primeCompl (φ := (graphFieldMap φ F).comp (algebraMap A' F))
      (ψ := (algebraMap C' (FractionRing C)).comp (algebraMap A' C')) fun a ↦ by
        change graphFieldMap φ F (algebraMap A' F (algebraMap A A' a)) =
          algebraMap C' (FractionRing C) (algebraMap A' C' (algebraMap A A' a))
        rw [← IsScalarTower.algebraMap_apply A A' F, graphFieldMap_algebraMap,
          ← IsScalarTower.algebraMap_apply A A' C', IsScalarTower.algebraMap_apply A C C',
          ← IsScalarTower.algebraMap_apply C C' (FractionRing C)]
  have hβ : (S.graphClass φ F α).val ∈ S.unramifiedOn C' (FractionRing C) :=
    mem_unramifiedOn_localization S.toUnramifiedTheory Q C' (S.graphClass φ F α).property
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
