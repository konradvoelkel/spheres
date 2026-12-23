import AtlasOfSpheres.Theory.Steenrod.MotivicExtPairs

/-!
# Classical Ext from a resolution over the motivic Steenrod algebra

At `τ = 1` a checked certificate over the ℂ-motivic Steenrod algebra is a resolution over the
classical one (`ExtCertificateC.Valid.tauOne`): the lists are the same, only the powers of `τ` go.
It is not minimal. The generators that cancel in pairs with the coefficient `τ` now cancel with the
coefficient `1`, so the classical `Extˢ,ᵗ` has one dimension for each generator in no pair, that is
for each copy of `𝔽₂[τ]` in the motivic `Extˢ,ᵗ` (`ExtCertificateC.Valid.finrank_extA_succ`).
-/

namespace AtlasOfSpheres

open CategoryTheory TauCeti TauCeti.GradedModuleCat DualSteenrod ExtCheck

namespace SteenrodAlgebra

/-- The shift `𝔽₂{t}` is all of `𝔽₂` in degree `t`. -/
theorem point_shift_piece_self (t : ℤ) : (point.shiftObj t).grading.piece t = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x ↦ (mem_shiftObj_piece_iff point t t x).2 ?_
  rw [sub_self, point_piece_zero]
  exact Submodule.mem_top

open Classical in
/-- The augmentation of `Sq(r)` is `1` for `r = 0` and `0` otherwise. -/
theorem aug_milnor (r : ℕ →₀ ℕ) : aug (milnor r) = if 0 = r then 1 else 0 :=
  coeff_milnor r 0

end SteenrodAlgebra

namespace ExtCertificateC

variable {c : ExtCertificateC}

/-- A sum over places of constant polynomials is the constant polynomial of the sum. -/
theorem sumOn_C (f : ℕ × ℕ → ZMod 2) (l : Places) :
    sumOn (fun p ↦ (Polynomial.C (f p) : F2τ)) l = Polynomial.C (sumOn f l) := by
  induction l with
  | nil => simp
  | cons p l ih => rw [sumOn_cons, sumOn_cons, ih, map_add]

/-- **The certificate at `τ = 1`** describes a resolution over the classical Steenrod algebra. -/
theorem Valid.tauOne (hc : c.Valid) : c.base.Valid where
  top_lt := hc.top_lt
  degs_zero := hc.degs_zero
  le_top := hc.le_top
  terms s i hi q hq := by
    obtain ⟨h1, h2, h3, h4, -⟩ := hc.terms s i hi q hq
    exact ⟨h1, h2, h3, h4⟩
  rows s hs t ht := by
    obtain ⟨h, -, hrows⟩ := hc.rows s hs t ht
    refine ⟨h, fun r hr ↦ ?_⟩
    obtain ⟨L, L₀, c1, c0, c2, c3, c4⟩ := hrows r hr
    refine ⟨L, L₀, c1, c0, fun f ↦ Polynomial.C_injective ?_, fun f ↦ Polynomial.C_injective ?_,
      fun f ↦ Polynomial.C_injective ?_⟩
    · rw [← sumOn_C, ← sumOn_C]
      exact c2 _
    · rw [← sumOn_C, map_zero]
      exact c3 _
    · rw [← sumOn_C, map_zero]
      exact c4 _

open SteenrodAlgebra

/-- The augmentation of the coordinate `j` of `d eᵢ` counts the terms `S = 1` at `j`. -/
theorem aug_dgen_tauOne (hc : c.base.Valid) {s i : ℕ} (hi : i < c.base.num (s + 1))
    (j : Fin (c.base.num s)) : aug (c.base.dgen s i j) =
      ((c.units s i).map fun u ↦ if u.1 = (j : ℕ) then (1 : ZMod 2) else 0).sum := by
  classical
  have key : ∀ T : Places, (∀ q ∈ T, Good q.2) →
      aug ((T.map fun q ↦ if q.1 = (j : ℕ) then milnor (expo q.2) else 0).sum) =
        ((T.filterMap fun q ↦ if q.2 = 1 then some (q.1, c.eterm s i q) else none).map
          fun u ↦ if u.1 = (j : ℕ) then (1 : ZMod 2) else 0).sum := by
    intro T
    induction T with
    | nil => intro _; simp
    | cons q T ih =>
      intro hT
      rw [List.map_cons, List.sum_cons, map_add, ih fun q' hq' ↦ hT q' (List.mem_cons_of_mem _ hq')]
      by_cases h1 : q.2 = 1
      · by_cases h : q.1 = j <;> simp [h, h1, aug_milnor, expo_one]
      · have : expo q.2 ≠ 0 := fun h0 ↦ h1 (calc
          q.2 = ExtCheck.code (expo q.2) := (hT q List.mem_cons_self).symm
          _ = ExtCheck.code 0 := by rw [h0]
          _ = 1 := by simp [ExtCheck.code])
        by_cases h : q.1 = j <;> simp [h, h1, aug_milnor, Ne.symm this]
  exact key _ fun q hq ↦ (hc.exists_term hi hq).1

/-- The maps `Cₛ ⟶ 𝔽₂{t}` at `τ = 1` are the families of elements of `𝔽₂`, one for each generator of
degree `t`. -/
noncomputable def homEquivOne (c : ExtCertificateC) (s t : ℕ) :
    (free SteenrodAlgebra.deg (c.base.fam s) ⟶ point.shiftObj (t : ℤ)) ≃ₗ[ZMod 2]
      (c.Gens s t → ZMod 2) :=
  homFreeEquiv (fun i : Fin (c.base.num s) ↦ c.base.dgr s i)
    (fun _ ↦ point_shift_piece (t : ℤ)) (point_shift_piece_self (t : ℤ))

/-- The cochain differential at `τ = 1`: `(d ≫ f)(eᵢ) = ∑ⱼ aug (d eᵢ)ⱼ • f(eⱼ)`. -/
theorem diff_comp_apply_tauOne (hc : c.base.Valid) {s : ℕ} (t : ℤ) (i : Fin (c.base.num (s + 1)))
    (f : free SteenrodAlgebra.deg (c.base.fam s) ⟶ point.shiftObj t) :
    (((hc.diff s ≫ f).hom (freeGenerator i) : point.shiftObj t) : F2) =
      ∑ j : Fin (c.base.num s),
        aug (c.base.dgen s i j) • ((f.hom (freeGenerator j) : point.shiftObj t) : F2) := by
  change (f.hom ((hc.diff s).hom (freeGenerator i)) : point.shiftObj t) = _
  rw [show (hc.diff s).hom (freeGenerator i) = c.base.dgen s i from freeLift_generator _ i,
    free_hom_apply_sum]
  rfl

/-- The differential of `Hom(C, 𝔽₂{t})` pairs the generators, with the coefficient `1`. -/
theorem homEquivOne_diff (hc : c.base.Valid) (h : c.pairCheck = true) (s t : ℕ)
    (f : free SteenrodAlgebra.deg (c.base.fam s) ⟶ point.shiftObj (t : ℤ)) :
    homEquivOne c (s + 1) t (hc.diff s ≫ f) =
      pairMap 1 (c.partner s t) (homEquivOne c s t f) := by
  funext i
  refine (diff_comp_apply_tauOne hc (t : ℤ) i.1 f).trans ?_
  rw [pairMap_apply]
  cases hp : c.partner s t i with
  | none =>
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [aug_dgen_tauOne hc i.1.2, (partner_eq_none h i).1 hp]
    exact zero_smul _ _
  | some j =>
    have hu := (partner_eq_some h i j).1 hp
    refine (Finset.sum_eq_single j.1 (fun j' _ hj' ↦ ?_) (by simp)).trans ?_
    · rw [aug_dgen_tauOne hc i.1.2, hu]
      have : j.1.1 ≠ j'.1 := fun e ↦ hj' (Fin.ext e.symm)
      simp [this]
    · rw [aug_dgen_tauOne hc i.1.2, hu]
      simp
      rfl

/-- **The classical `Extˢ⁺¹,ᵗ` from the pairs**: its dimension is the number of generators in no
pair. -/
theorem Valid.finrank_extA_succ (hc : c.Valid) (h : c.pairCheck = true) {s t : ℕ}
    (ht : t ≤ c.base.top) :
    Module.finrank (ZMod 2) (ExtA (s + 1) t) = Fintype.card (c.FreeGens s t) := by
  obtain ⟨e⟩ := hc.tauOne.resolution.nonempty_ext_equiv_of_pairs (Y := point.shiftObj (t : ℤ))
    (t := t) (by exact_mod_cast ht) (fun _ ↦ point_shift_piece t) (fun _ ↦ deg_eq_bot)
    (a := (1 : ZMod 2)) (fun x hx ↦ by simpa using hx) (G := fun s ↦ c.Gens s t)
    (fun s ↦ homEquivOne c s t) (fun s ↦ c.partner s t)
    (fun s f ↦ homEquivOne_diff hc.tauOne h s t f) s (partner_inj h) (partner_partner h)
  have : Subsingleton (ZMod 2 ⧸ (Ideal.span {1} : Ideal (ZMod 2))) :=
    Submodule.Quotient.subsingleton_iff.2 Ideal.span_singleton_one
  have : Unique ({b // c.partner s t b ≠ none} → ZMod 2 ⧸ (Ideal.span {1} : Ideal (ZMod 2))) :=
    ⟨⟨0⟩, fun _ ↦ Subsingleton.elim _ _⟩
  refine (e.trans LinearEquiv.prodUnique).finrank_eq.trans ?_
  exact Module.finrank_fintype_fun_eq_card (ZMod 2)

/-- The classical `Ext⁰,ᵗ` has one dimension for each generator of `C₀` of degree `t`. -/
theorem Valid.finrank_extA_zero (hc : c.Valid) (h : c.pairCheck = true) {t : ℕ}
    (ht : t ≤ c.base.top) :
    Module.finrank (ZMod 2) (ExtA 0 t) = Fintype.card (c.Gens 0 t) := by
  have hmin (f : free SteenrodAlgebra.deg (c.base.fam 0) ⟶ point.shiftObj (t : ℤ)) :
      hc.tauOne.diff 0 ≫ f = 0 := by
    refine (homEquivOne c 1 t).injective ?_
    rw [homEquivOne_diff hc.tauOne h, map_zero]
    funext i
    have : c.partner 0 t i = none := (partner_eq_none h i).2 <| by
      rcases units_of_pairCheck h 0 i.1 i.1.2 with hu | ⟨-, -, -, -, h0, -⟩
      · exact hu
      · exact absurd rfl h0
    rw [pairMap_apply, this]
    rfl
  have e := (hc.tauOne.resolution.ext0Equiv (Y := point.shiftObj (t : ℤ)) (t := t)
    (by exact_mod_cast ht) (fun _ ↦ point_shift_piece t) (fun _ ↦ deg_eq_bot) hmin).trans
      (homEquivOne c 0 t)
  exact e.finrank_eq.trans (Module.finrank_fintype_fun_eq_card (ZMod 2))

end ExtCertificateC

end AtlasOfSpheres
