import AtlasOfSpheres.Theory.Realization.MappingPresheaf
import AtlasOfSpheres.Theory.Realization.NisnevichHomotopy

/-!
# The double mapping cylinder with an involution

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`NisnevichHomotopy.lean` shows that the double mapping cylinder of a topological Nisnevich square is
homotopy equivalent to the base. Here the square carries an involution (`onX`, `onV`), for
example complex conjugation on the complex points of a real scheme, or the identity. The homotopy
equivalence can then be chosen equivariant (`DoubleCyl.isEqHomotopyEquiv`): the section `s` is
replaced by its restriction to the open set where `s` commutes with it, which contains the
complement of `U` since preimages there are unique, and the function `l` by the minimum of `l` and
its translate. -/

open Topology Set unitInterval

universe u

noncomputable section

namespace AtlasOfSpheres

namespace DoubleCyl

variable {X V : Type*} [TopologicalSpace X] [TopologicalSpace V] {U : Set X} {p : V → X}

/-- An involution of a square `U ⊆ X`, `p : V ⟶ X`. -/
structure Involution (U : Set X) (p : V → X) where
  /-- On the base. -/
  onX : C(X, X)
  /-- On `V`. -/
  onV : C(V, V)
  onX_onX (x : X) : onX (onX x) = x
  onV_onV (v : V) : onV (onV v) = v
  p_onV (v : V) : p (onV v) = onX (p v)
  mem (x : X) (hx : x ∈ U) : onX x ∈ U

namespace Involution

variable (i : Involution U p)

/-- The involution preserves `U` in both directions. -/
lemma mem_iff (x : X) : i.onX x ∈ U ↔ x ∈ U :=
  ⟨fun h ↦ i.onX_onX x ▸ i.mem _ h, i.mem x⟩

/-- On `U`. -/
def onU : C(U, U) := ⟨fun u ↦ ⟨i.onX u, i.mem u u.2⟩, by fun_prop⟩

/-- On `p⁻¹ U`. -/
def onW : C({v // p v ∈ U}, {v // p v ∈ U}) :=
  ⟨fun w ↦ ⟨i.onV w, by rw [i.p_onV]; exact i.mem _ w.2⟩, by fun_prop⟩

/-- On the double mapping cylinder. -/
def actFun : DoubleCyl U p → DoubleCyl U p :=
  Quot.map (Sum.map i.onU (Sum.map (Prod.map i.onW id) i.onV)) (by
    rintro _ _ (w | w)
    · have : i.onU ⟨p w, w.2⟩ = ⟨p (i.onW w), (i.onW w).2⟩ := Subtype.ext (i.p_onV w).symm
      change Rel U p (.inr (.inl (i.onW w, 0))) (.inl (i.onU ⟨p w, w.2⟩))
      rw [this]
      exact .zero _
    · exact .one (i.onW w))

/-- On the double mapping cylinder, as a continuous map. -/
def act : C(DoubleCyl U p, DoubleCyl U p) :=
  ⟨i.actFun, continuous_quot_lift _ (continuous_quot_mk.comp (by fun_prop))⟩

/-- The involution acts on the `U` part of the cylinder by `onU`. -/
@[simp] lemma act_left (u : U) : i.act (left u) = left (i.onU u) := rfl
/-- The involution acts on the cylinder part by `onW`, keeping the cylinder coordinate. -/
@[simp] lemma act_cyl (w : {v // p v ∈ U}) (t : I) : i.act (cyl w t) = cyl (i.onW w) t := rfl
/-- The involution acts on the `V` part of the cylinder by `onV`. -/
@[simp] lemma act_right (v : V) : i.act (right v) = right (i.onV v) := rfl

/-- The projection of the cylinder to the base commutes with the involution. -/
lemma proj_act (q : DoubleCyl U p) : proj (i.act q) = i.onX (proj q) := by
  obtain ⟨u | w | v⟩ := q
  exacts [rfl, i.p_onV _, i.p_onV _]

end Involution

namespace Datum

variable (D : Datum U p) (i : Involution U p)

/-- The data are compatible with the involution. -/
structure IsEquivariant : Prop where
  mem_O (x : X) : i.onX x ∈ D.O ↔ x ∈ D.O
  l_onX (x : X) : D.l (i.onX x) = D.l x
  s_onX (x : X) (hx : x ∈ D.O) : D.s (i.onX x) = i.onV (D.s x)

namespace IsEquivariant

variable {D i} (h : D.IsEquivariant i)

include h

/-- The map `down` commutes with the involution. -/
lemma down_act (u : U) (k : I) : D.down (i.onU u, k) = i.act (D.down (u, k)) := by
  by_cases hO : (u : X) ∈ D.O
  · have hO' : (i.onU u : X) ∈ D.O := (h.mem_O u).2 hO
    rw [D.down_of_mem hO, D.down_of_mem hO', Involution.act_cyl]
    have e : D.l (i.onU u) = D.l u := h.l_onX u
    rw [e]
    congr 1
    exact Subtype.ext (h.s_onX u hO)
  · have hO' : (i.onU u : X) ∉ D.O := fun h' ↦ hO ((h.mem_O u).1 h')
    rw [down, down, dite_eq_right hO, dite_eq_right hO', Involution.act_left]

/-- The homotopy inverse `inv` of the projection commutes with the involution. -/
lemma inv_act (x : X) : D.inv (i.onX x) = i.act (D.inv x) := by
  by_cases hU : x ∈ U
  · rw [D.inv_of_mem hU, D.inv_of_mem (i.mem x hU), ← h.down_act]
    rfl
  · rw [D.inv_of_notMem hU, D.inv_of_notMem (fun h' ↦ hU ((i.mem_iff x).1 h')),
      h.s_onX x (D.N_subset (D.compl_subset hU)), Involution.act_right]

/-- The involution of `V` preserves the sheet of the section. -/
lemma mem_sheet (v : V) : i.onV v ∈ D.sheet ↔ v ∈ D.sheet := by
  change p (i.onV v) ∈ D.O ∧ D.s (p (i.onV v)) = i.onV v ↔ p v ∈ D.O ∧ D.s (p v) = v
  rw [i.p_onV, h.mem_O]
  refine and_congr_right fun hO ↦ ?_
  rw [h.s_onX _ hO]
  exact ⟨fun h' ↦ by rw [← i.onV_onV (D.s (p v)), h', i.onV_onV], congrArg i.onV⟩

/-- The map `off` commutes with the involution. -/
lemma off_act (w : {v // p v ∈ U}) (t τ : I) :
    D.off ((i.onW w, t), τ) = i.act (D.off ((w, t), τ)) := by
  by_cases hτ : (τ : ℝ) ≤ 1 / 2
  · rw [off, off, ite_eq_left hτ, ite_eq_left hτ, ← h.down_act]
    congr 2
    exact Subtype.ext (i.p_onV w)
  · rw [off, off, ite_eq_right hτ, ite_eq_right hτ, Involution.act_cyl]

/-- The map `mid` commutes with the involution. -/
lemma mid_act (w : {v // p v ∈ U}) (t τ : I) :
    D.mid ((i.onW w, t), τ) = i.act (D.mid ((w, t), τ)) := by
  by_cases hs : (w : V) ∈ D.sheet
  · have hs' : (i.onW w : V) ∈ D.sheet := (h.mem_sheet w).2 hs
    have e : D.l (p (i.onW w)) = D.l (p w) :=
      (congrArg D.l (i.p_onV w)).trans (h.l_onX _)
    rw [mid, mid, ite_eq_left hs, ite_eq_left hs', Involution.act_cyl, e]
  · have hs' : (i.onW w : V) ∉ D.sheet := fun h' ↦ hs ((h.mem_sheet w).1 h')
    rw [mid, mid, ite_eq_right hs, ite_eq_right hs', h.off_act]

/-- The map `top` commutes with the involution. -/
lemma top_act (v : V) (τ : I) : D.top (i.onV v, τ) = i.act (D.top (v, τ)) := by
  by_cases hU : p v ∈ U
  · have hU' : p (i.onV v) ∈ U := by rw [i.p_onV]; exact i.mem _ hU
    rw [D.top_of_mem hU, D.top_of_mem hU', ← h.mid_act]
    rfl
  · have hU' : p (i.onV v) ∉ U := fun h' ↦ hU (by rwa [i.p_onV, i.mem_iff] at h')
    rw [D.top_of_notMem hU, D.top_of_notMem hU', Involution.act_right]

/-- The homotopy `homotopyFun` is equivariant: it commutes with the involution at every time. -/
lemma homotopyFun_act (q : DoubleCyl U p) (τ : I) :
    D.homotopyFun (i.act q, τ) = i.act (D.homotopyFun (q, τ)) := by
  obtain ⟨u | w | v⟩ := q
  exacts [h.down_act u _, h.mid_act w.1 w.2 τ, h.top_act v τ]

end IsEquivariant

end Datum

/-- The set where a section of a locally injective `p` commutes with the involution is open. -/
theorem isOpen_setOf_section_comm (hp : IsLocallyInjective p) (i : Involution U p) {O : Set X}
    (hO : IsOpen O) {s : X → V} (hs : ContinuousOn s O) (hsec : ∀ x ∈ O, p (s x) = x) :
    IsOpen {x | (x ∈ O ∧ i.onX x ∈ O) ∧ s (i.onX x) = i.onV (s x)} := by
  let B : Set X := O ∩ i.onX ⁻¹' O
  have hB : IsOpen B := hO.inter (hO.preimage i.onX.continuous)
  have h := hp.isOpen_eqLocus (g₁ := fun x : B ↦ s (i.onX x)) (g₂ := fun x : B ↦ i.onV (s x))
    (hs.comp_continuous (by fun_prop) fun x ↦ x.2.2)
    (i.onV.continuous.comp (hs.comp_continuous continuous_subtypeVal fun x ↦ x.2.1))
    (funext fun x ↦ (hsec _ x.2.2).trans ((i.p_onV _).trans (congrArg _ (hsec _ x.2.1))).symm)
  convert hB.isOpenMap_subtypeVal _ h using 1
  ext x
  exact ⟨fun h ↦ ⟨⟨x, h.1⟩, h.2, rfl⟩, by rintro ⟨x, h, rfl⟩; exact ⟨x.2, h⟩⟩

/-- Data compatible with the involution exist. -/
theorem exists_isEquivariant [ParacompactSpace X] [NormalSpace X] [Nonempty V]
    (hU : IsOpen U) (hp : IsLocalHomeomorph p) (hu : ∀ x ∉ U, ∃! v, p v = x)
    (i : Involution U p) : ∃ D : Datum U p, D.IsEquivariant i := by
  obtain ⟨O, s, hO, hZO, hs, hsec⟩ :=
    hp.exists_section_of_isClosed hU.isClosed_compl hu
  let O' : Set X := {x | (x ∈ O ∧ i.onX x ∈ O) ∧ s (i.onX x) = i.onV (s x)}
  have hZO' : Uᶜ ⊆ O' := fun x hx ↦ by
    have hx' : i.onX x ∈ Uᶜ := fun h ↦ hx ((i.mem_iff x).1 h)
    refine ⟨⟨hZO hx, hZO hx'⟩, (hu _ hx').unique (hsec _ (hZO hx')) ?_⟩
    rw [i.p_onV, hsec _ (hZO hx)]
  have hO' : IsOpen O' := isOpen_setOf_section_comm hp.isLocallyInjective i hO hs hsec
  have hsymm (x : X) (hx : x ∈ O') : i.onX x ∈ O' := by
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hx
    refine ⟨⟨h₂, by rwa [i.onX_onX]⟩, ?_⟩
    rw [h₃, i.onX_onX, i.onV_onV]
  obtain ⟨l, N, C, hN, hC, hZN, hNO, hCO, hl₁, hl₀⟩ := exists_cutoff hU.isClosed_compl hO' hZO'
  refine ⟨{
    s
    O := O'
    N := N ∩ i.onX ⁻¹' N
    C := C ∩ i.onX ⁻¹' C
    l := ⟨fun x ↦ min (l x) (l (i.onX x)), by fun_prop⟩
    isOpen_U := hU
    isOpen_O := hO'
    isOpen_N := hN.inter (hN.preimage i.onX.continuous)
    isClosed_C := hC.inter (hC.preimage i.onX.continuous)
    N_subset := inter_subset_left.trans hNO
    C_subset := inter_subset_left.trans hCO
    compl_subset := fun x hx ↦ ⟨hZN hx, hZN fun h ↦ hx ((i.mem_iff x).1 h)⟩
    l_one := fun x hx ↦ by
      change min (l x) (l (i.onX x)) = 1
      rw [hl₁ _ hx.1, hl₁ _ hx.2, min_self]
    l_zero := fun x hx ↦ by
      change min (l x) (l (i.onX x)) = 0
      by_cases h : x ∈ C
      · rw [hl₀ (i.onX x) fun h' ↦ hx ⟨h, h'⟩]
        exact min_eq_right unitInterval.nonneg'
      · rw [hl₀ x h]
        exact min_eq_left unitInterval.nonneg'
    continuousOn := hs.mono fun x hx ↦ hx.1.1
    section_ := fun x hx ↦ hsec x hx.1.1
    unique := fun v hv ↦ (hu _ hv).unique (hsec _ (hZO hv)) rfl
    continuous_p := hp.continuous
    locInj := hp.isLocallyInjective },
      ⟨fun x ↦ ⟨fun h ↦ i.onX_onX x ▸ hsymm _ h, hsymm x⟩, fun x ↦ ?_,
      fun x hx ↦ hx.2⟩⟩
  change min (l (i.onX x)) (l (i.onX (i.onX x))) = min (l x) (l (i.onX x))
  rw [i.onX_onX, min_comm]

end DoubleCyl

variable {X V : Type u} [TopologicalSpace X] [TopologicalSpace V] {U : Set X} {p : V → X}

/-- **The double mapping cylinder of a topological Nisnevich square with an involution is
equivariantly homotopy equivalent to the base.** -/
theorem DoubleCyl.isEqHomotopyEquiv [ParacompactSpace X] [NormalSpace X] [T2Space V]
    (hU : IsOpen U) (hp : IsLocalHomeomorph p) (hu : ∀ x ∉ U, ∃! v, p v = x)
    (i : DoubleCyl.Involution U p) :
    IsEqHomotopyEquiv (fun _ : Unit ↦ i.onX) (fun _ ↦ i.act)
      ⟨DoubleCyl.proj, DoubleCyl.continuous_proj hp.continuous⟩ := by
  refine ⟨fun _ ↦ i.proj_act, ?_⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · have hall : ∀ x, x ∈ U := fun x ↦ by
      by_contra h
      exact hV.elim (hu x h).choose
    refine ⟨⟨fun x ↦ DoubleCyl.left ⟨x, hall x⟩, by fun_prop⟩, ⟨Prod.snd, continuous_snd⟩,
      ⟨Prod.snd, continuous_snd⟩, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, ?_, fun _ ↦ rfl, fun _ _ _ ↦ rfl,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
    rintro ⟨u | w | v⟩
    · rfl
    · exact hV.elim w.1
    · exact hV.elim v
  · obtain ⟨D, hD⟩ := DoubleCyl.exists_isEquivariant hU hp hu i
    exact ⟨⟨D.inv, D.continuous_inv⟩,
      ⟨fun q ↦ D.homotopyFun (q.2, q.1), D.continuous_homotopyFun.comp continuous_swap⟩,
      ⟨Prod.snd, continuous_snd⟩, fun _ ↦ hD.inv_act, fun t _ q ↦ hD.homotopyFun_act q t,
      D.homotopyFun_zero, D.homotopyFun_one, fun _ _ _ ↦ rfl, fun x ↦ (D.proj_inv x).symm,
      fun _ ↦ rfl⟩

/-- The double mapping cylinder is glued from spaces identified with `U` and `p⁻¹ U`. -/
def DoubleCyl.model {U' W' : Type u} [TopologicalSpace U'] [TopologicalSpace W'] {f : W' → U'}
    {g : W' → V} (eU : U' ≃ₜ U) (eW : W' ≃ₜ {v // p v ∈ U}) (hf : ∀ w, p (eW w) = eU (f w))
    (hg : ∀ w, (eW w : V) = g w) : CylinderModel f g (DoubleCyl U p) where
  left u := DoubleCyl.left (eU u)
  cyl x := DoubleCyl.cyl (eW x.1) x.2
  right := DoubleCyl.right
  cyl_zero w := (DoubleCyl.cyl_zero _).trans (congrArg DoubleCyl.left (Subtype.ext (hf w)))
  cyl_one w := (DoubleCyl.cyl_one _).trans (congrArg DoubleCyl.right (hg w))
  isQuotientMap := by
    have h : IsQuotientMap (Quot.mk (DoubleCyl.Rel U p)) := isQuotientMap_quot_mk
    have h' := h.comp (eU.sumCongr
      ((eW.prodCongr (Homeomorph.refl I)).sumCongr (Homeomorph.refl V))).isQuotientMap
    have e : Sum.elim (fun u ↦ DoubleCyl.left (eU u)) (Sum.elim (fun x : W' × I ↦
        DoubleCyl.cyl (eW x.1) x.2) DoubleCyl.right) = Quot.mk (DoubleCyl.Rel U p) ∘
          eU.sumCongr ((eW.prodCongr (Homeomorph.refl I)).sumCongr (Homeomorph.refl V)) := by
      funext q
      rcases q with q | q | q <;> rfl
    exact e ▸ h'
  desc a c b h₀ h₁ := by
    refine ⟨Quot.lift (Sum.elim (fun u ↦ a (eU.symm u))
      (Sum.elim (fun q ↦ c (eW.symm q.1, q.2)) b)) ?_, fun u ↦ ?_, fun x ↦ ?_, fun _ ↦ rfl⟩
    · rintro _ _ (w | w)
      · refine (h₀ (eW.symm w)).trans (congrArg a ((eU.eq_symm_apply).2 (Subtype.ext ?_)))
        rw [← hf, eW.apply_symm_apply]
      · refine (h₁ (eW.symm w)).trans (congrArg b ?_)
        rw [← hg, eW.apply_symm_apply]
    · exact congrArg a (eU.symm_apply_apply u)
    · exact congrArg (fun w ↦ c (w, x.2)) (eW.symm_apply_apply x.1)

end AtlasOfSpheres

end
