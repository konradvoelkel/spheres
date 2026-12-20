import AtlasOfSpheres.Theory.Foundations.CartesianUpTo
import AtlasOfSpheres.Theory.Foundations.CubeExtension
import TauCeti.Topology.Homotopy.Extension.Cube
import TauCeti.Topology.Homotopy.SerreFibration.Connected
import TauCeti.Topology.Homotopy.MappingPath.WeakHomotopyEquivalence

/-!
# Connectivity from a square that is cartesian up to a degree

If a commutative square `b ∘ f' = f ∘ a` is cartesian up to degree `m + 1` (`IsCartesianUpTo`) and
the homotopy fibres of `f` over the points `b y'` are contractible, then `f'` is `m`-connected
(`IsCartesianUpTo.isNConnected`; `IsCartesianUpTo.isNConnected_of_weaklyContractible` for weakly
contractible fibres). The homotopy fibres of `f'` inherit the fillers of spheres from those of `f`
(`IsCartesianUpTo.exists_extension`), and a space in which every sphere has a filler has trivial
homotopy groups (`subsingleton_homotopyGroup_of_extension`). This is the gluing step of Rezk's
proofs of the theorems of Freudenthal and of Blakers and Massey, where `f` goes between contractible
homotopy pushouts.

## Main results

* `exists_extension_cubeBoundary_contractible`: a map from `∂Iᴺ` into a contractible space extends
  over the cube.
* `subsingleton_homotopyGroup_of_extension`: if every map from `∂I^{k+1}` extends, `π_k` is trivial.
* `IsCartesianUpTo.isNConnected_of_fillers`, `IsCartesianUpTo.isNConnected`,
  `IsCartesianUpTo.isNConnected_of_weaklyContractible`: Theorem A.
-/

open Set Topology unitInterval TauCeti

namespace AtlasOfSpheres

universe u v u' v'

/-- **A map from the boundary of a cube into a contractible space extends over the cube.** -/
theorem exists_extension_cubeBoundary_contractible {N : Type} [Finite N] {W : Type*}
    [TopologicalSpace W] [ContractibleSpace W] (g : C(Cube.boundary N, W)) :
    ∃ G : C(N → I, W), ∀ z : Cube.boundary N, G z = g z := by
  obtain ⟨c, ⟨Hh⟩⟩ := (contractible_iff_id_nullhomotopic W).1 inferInstance
  obtain ⟨G, hG0, hG⟩ := HasHomotopyExtensionProperty.exists_extension_of_isClosed
    Cube.isClosed_boundary hasHomotopyExtensionProperty_cubeBoundary
    (ContinuousMap.const (N → I) c)
    ⟨fun p ↦ Hh (σ p.1, g p.2), by fun_prop⟩ (fun a ↦ by simp [Hh.apply_one])
  refine ⟨⟨fun x ↦ G (1, x), by fun_prop⟩, fun z ↦ ?_⟩
  change G (1, z) = g z
  rw [show G (1, (z : N → I)) = G (1, z) from rfl, hG 1 z]
  simp [Hh.apply_zero]

section Fillers

open scoped Topology.Homotopy

/-- A point `(t, u)` of `I × I^k` lies in the boundary of `I^{k+1}` if `t` is `0` or `1` or `u`
lies in the boundary of `I^k`. -/
theorem cons_mem_cubeBoundary {k : ℕ} {t : I} {u : Fin k → I}
    (h : t = 0 ∨ t = 1 ∨ u ∈ Cube.boundary (Fin k)) :
    (Fin.cons t u : Fin (k + 1) → I) ∈ Cube.boundary (Fin (k + 1)) := by
  rcases h with h | h | ⟨j, hj⟩
  · exact ⟨0, Or.inl (by simpa using h)⟩
  · exact ⟨0, Or.inr (by simpa using h)⟩
  · exact ⟨j.succ, by simpa using hj⟩

variable {W : Type*} [TopologicalSpace W] {e : W} {k : ℕ}

open Classical in
/-- The function that is the generalized loop `γ` on the bottom face `{0} × I^k` and the base point
elsewhere is continuous on `∂I^{k+1}`: the bottom face and the rest of the boundary are closed, and
they meet in `{0} × ∂I^k`, which `γ` sends to the base point. -/
theorem continuousOn_bottomFace (γ : GenLoop (Fin k) W e) :
    ContinuousOn (fun x : Fin (k + 1) → I ↦ if x 0 = 0 then γ (Fin.tail x) else e)
      (Cube.boundary (Fin (k + 1))) := by
  let tl : C(Fin (k + 1) → I, Fin k → I) := ⟨Fin.tail, by fun_prop⟩
  let A₁ : Set (Fin (k + 1) → I) := {x | x ∈ Cube.boundary (Fin (k + 1)) ∧ x 0 = 0}
  let A₂ : Set (Fin (k + 1) → I) := {x | x ∈ Cube.boundary (Fin (k + 1)) ∧
      (x 0 = 1 ∨ Fin.tail x ∈ Cube.boundary (Fin k))}
  have hA₁ : IsClosed A₁ :=
    Cube.isClosed_boundary.inter (isClosed_eq (continuous_apply 0) continuous_const)
  have hA₂ : IsClosed A₂ :=
    Cube.isClosed_boundary.inter ((isClosed_eq (continuous_apply 0) continuous_const).union
      (Cube.isClosed_boundary.preimage tl.continuous))
  have hcov : Cube.boundary (Fin (k + 1)) ⊆ A₁ ∪ A₂ := fun x hx ↦ by
    obtain ⟨j, hj⟩ := hx
    induction j using Fin.cases with
    | zero =>
      rcases hj with h | h
      · exact Or.inl ⟨⟨0, Or.inl h⟩, h⟩
      · exact Or.inr ⟨⟨0, Or.inr h⟩, Or.inl h⟩
    | succ j' => exact Or.inr ⟨⟨j'.succ, hj⟩, Or.inr ⟨j', hj⟩⟩
  have hc₁ : ContinuousOn (fun x : Fin (k + 1) → I ↦ if x 0 = 0 then γ (Fin.tail x) else e) A₁ :=
    (γ.1.continuous.comp tl.continuous).continuousOn.congr fun x hx ↦ by simp [hx.2, tl]
  have hc₂ : ContinuousOn (fun x : Fin (k + 1) → I ↦ if x 0 = 0 then γ (Fin.tail x) else e) A₂ :=
    continuousOn_const.congr fun x hx ↦ by
      by_cases h0 : x 0 = 0
      · have : Fin.tail x ∈ Cube.boundary (Fin k) := by
          rcases hx.2 with h | h
          · exact absurd (h0.symm.trans h) zero_ne_one
          · exact h
        simp only [h0, ite_true]
        exact GenLoop.boundary γ _ this
      · simp [h0]
  exact (hc₁.union_of_isClosed hc₂ hA₁ hA₂).mono hcov

open Classical in
/-- The map on `∂I^{k+1}` that is the generalized loop `γ` on the bottom face `{0} × I^k` and the
base point on the rest of the boundary. -/
noncomputable def bottomFaceMap (γ : GenLoop (Fin k) W e) : C(Cube.boundary (Fin (k + 1)), W) :=
  ⟨fun x ↦ if x.1 0 = 0 then γ (Fin.tail x.1) else e,
    continuousOn_iff_continuous_domRestrict.1 (continuousOn_bottomFace γ)⟩

/-- On the bottom face, `bottomFaceMap γ` is `γ`. -/
theorem bottomFaceMap_cons_zero (γ : GenLoop (Fin k) W e) (z : Fin k → I)
    (hz : (Fin.cons 0 z : Fin (k + 1) → I) ∈ Cube.boundary (Fin (k + 1))) :
    bottomFaceMap γ ⟨Fin.cons 0 z, hz⟩ = γ z :=
  ite_eq_left rfl

/-- Off the bottom face, `bottomFaceMap γ` is the base point. -/
theorem bottomFaceMap_cons_of_ne_zero (γ : GenLoop (Fin k) W e) {t : I} (ht : t ≠ 0)
    (z : Fin k → I) (hz : (Fin.cons t z : Fin (k + 1) → I) ∈ Cube.boundary (Fin (k + 1))) :
    bottomFaceMap γ ⟨Fin.cons t z, hz⟩ = e :=
  ite_eq_right ht

/-- If every map of `∂I^{k+1}` into `W` extends over the cube, then `π_k(W, e)` is trivial: an
extension of `bottomFaceMap γ` is a homotopy from `γ` to the constant loop. -/
theorem subsingleton_homotopyGroup_of_extension (k : ℕ)
    (hext : ∀ g : C(Cube.boundary (Fin (k + 1)), W),
      ∃ G : C(Fin (k + 1) → I, W), ∀ z : Cube.boundary (Fin (k + 1)), G z = g z) :
    Subsingleton (HomotopyGroup (Fin k) W e) := by
  refine ⟨fun a b ↦ ?_⟩
  suffices h : ∀ a : HomotopyGroup (Fin k) W e, a = ⟦GenLoop.const⟧ from (h a).trans (h b).symm
  intro a
  induction a using Quotient.inductionOn with
  | h γ =>
    refine Quotient.sound ?_
    obtain ⟨G, hG⟩ := hext (bottomFaceMap γ)
    have hG' (t : I) (z : Fin k → I) (h : t = 0 ∨ t = 1 ∨ z ∈ Cube.boundary (Fin k)) :
        G (Fin.cons t z) = bottomFaceMap γ ⟨_, cons_mem_cubeBoundary h⟩ :=
      hG ⟨_, cons_mem_cubeBoundary h⟩
    refine GenLoop.homotopic_of_continuousMap (q := GenLoop.const)
      ⟨fun p ↦ G (Fin.cons p.1 p.2), by fun_prop⟩ (fun z ↦ ?_) (fun z ↦ ?_) (fun t z hz ↦ ?_)
    · exact (hG' 0 z (Or.inl rfl)).trans (bottomFaceMap_cons_zero γ z _)
    · exact (hG' 1 z (Or.inr (Or.inl rfl))).trans
        (bottomFaceMap_cons_of_ne_zero γ one_ne_zero z _)
    · refine (hG' t z (Or.inr (Or.inr hz))).trans ?_
      by_cases ht : t = 0
      · subst ht
        exact (bottomFaceMap_cons_zero γ z _).trans (GenLoop.boundary γ z hz)
      · exact bottomFaceMap_cons_of_ne_zero γ ht z _

end Fillers

section Square

variable {X : Type u} {Y : Type v} {X' : Type u'} {Y' : Type v'} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']

/-- The homotopy fibre of `f` over `y`: the points of the mapping-path space with endpoint `y`. -/
abbrev hoFibre (f : C(X, Y)) (y : Y) : Type _ :=
  {w : MappingPathSpace f // MappingPathSpace.endpoint f w = y}

/-- **Fillers of spheres in the homotopy fibre of `f'`.** If the fibre of `f` over `b y'` is
contractible and the square is cartesian up to degree `n`, then every map of the boundary of an
`i`-cube, `i < n`, into the homotopy fibre of `f'` over `y'` extends over the cube. -/
theorem IsCartesianUpTo.exists_extension {f' : C(X', Y')} {f : C(X, Y)} {a : C(X', X)}
    {b : C(Y', Y)} {h : b.comp f' = f.comp a} {n : ℕ} (H : IsCartesianUpTo h n) {i : ℕ}
    (hi : i < n) (y' : Y')
    (hfill : ∀ g : C(Cube.boundary (Fin i), hoFibre f (b y')),
      ∃ G : C(Fin i → I, hoFibre f (b y')), ∀ z : Cube.boundary (Fin i), G z = g z)
    (ψ' : C(Cube.boundary (Fin i), MappingPathSpace f'))
    (hψ' : ∀ z, MappingPathSpace.endpoint f' (ψ' z) = y') :
    ∃ Ψ' : C(Fin i → I, MappingPathSpace f'),
      (∀ z, MappingPathSpace.endpoint f' (Ψ' z) = y') ∧
        ∀ z : Cube.boundary (Fin i), Ψ' z = ψ' z := by
  have hend (w : MappingPathSpace f') (hw : MappingPathSpace.endpoint f' w = y') :
      MappingPathSpace.endpoint f (MappingPathSpace.map a b h w) = b y' := by
    rw [← hw]; rfl
  obtain ⟨G, hG⟩ := hfill
    ⟨fun z ↦ ⟨MappingPathSpace.map a b h (ψ' z), hend _ (hψ' z)⟩, by fun_prop⟩
  obtain ⟨-, Ψ', -, h₂, -, h₄, -⟩ := H i hi (.const _ (b y')) (.const _ y')
    ⟨fun x ↦ (G x.1.2).1, by fun_prop⟩ ψ' (fun _ ↦ rfl) (fun x ↦ (G x.1.2).2) hψ'
    (fun z ↦ by
      change (G z).1 = _
      exact congrArg Subtype.val (hG z))
  exact ⟨Ψ', h₂, h₄⟩

/-- **Theorem A: connectivity of `f'` from a cartesian square over a contractible fibre.** In a
commutative square `b ∘ f' = f ∘ a` that is cartesian up to degree `m + 1`, if the homotopy fibres
of `f` over the points `b y'` are contractible, then `f'` is `m`-connected. (This is the form in
which Rezk's proofs of the theorems of Freudenthal and of Blakers and Massey use the gluing
step: the map `f` goes between contractible homotopy pushouts.) -/
theorem IsCartesianUpTo.isNConnected_of_fillers {X' Y' : Type u} [TopologicalSpace X']
    [TopologicalSpace Y']
    {f' : C(X', Y')} {f : C(X, Y)} {a : C(X', X)} {b : C(Y', Y)} {h : b.comp f' = f.comp a}
    {m : ℕ} (H : IsCartesianUpTo h (m + 1))
    (hF : ∀ y' {i : ℕ}, i < m + 1 → ∀ g : C(Cube.boundary (Fin i), hoFibre f (b y')),
      ∃ G : C(Fin i → I, hoFibre f (b y')), ∀ z : Cube.boundary (Fin i), G z = g z) :
    f'.IsNConnected m := by
  let p : TopCat.of (MappingPathSpace f') ⟶ TopCat.of Y' :=
    TopCat.ofHom (MappingPathSpace.endpoint f')
  have hp : TopCat.serreFibrations p :=
    (MappingPathSpace.isHurewiczFibration_endpoint.{u, u, u} f').mem_serreFibrations
  have hext (y' : Y') {i : ℕ} (hi : i < m + 1) (g : C(Cube.boundary (Fin i), p.fiber y')) :
      ∃ G : C(Fin i → I, p.fiber y'), ∀ z : Cube.boundary (Fin i), G z = g z := by
    obtain ⟨Ψ', h₂, h₄⟩ := H.exists_extension hi y' (hF y' hi)
      ⟨fun z ↦ (g z).1, continuous_subtypeVal.comp g.continuous⟩ (fun z ↦ (g z).2)
    exact ⟨⟨fun x ↦ ⟨Ψ' x, h₂ x⟩, by fun_prop⟩, fun z ↦ Subtype.ext (h₄ z)⟩
  have hconn : (MappingPathSpace.endpoint f').IsNConnected m := by
    refine (TopCat.isNConnected_iff_of_mem_serreFibrations hp m).2 fun y' ↦ ⟨?_, fun e k hk ↦ ?_⟩
    · have hemp : IsEmpty (Cube.boundary (Fin 0)) := ⟨fun z ↦ z.2.elim fun i _ ↦ i.elim0⟩
      obtain ⟨G, -⟩ := hext y' (i := 0) m.succ_pos
        ⟨isEmptyElim, continuous_of_const fun z ↦ isEmptyElim z⟩
      exact ⟨G Fin.elim0⟩
    · exact subsingleton_homotopyGroup_of_extension k
        (fun g ↦ hext y' (i := k + 1) (by omega) g)
  have := (MappingPathSpace.isWeakHomotopyEquivalence_incl f').isNConnected_comp_iff'.2 hconn
  rwa [MappingPathSpace.endpoint_comp_incl] at this

/-- **Theorem A** for contractible homotopy fibres of `f`. -/
theorem IsCartesianUpTo.isNConnected {X' Y' : Type u} [TopologicalSpace X'] [TopologicalSpace Y']
    {f' : C(X', Y')} {f : C(X, Y)} {a : C(X', X)} {b : C(Y', Y)} {h : b.comp f' = f.comp a}
    {m : ℕ} (H : IsCartesianUpTo h (m + 1)) (hF : ∀ y', ContractibleSpace (hoFibre f (b y'))) :
    f'.IsNConnected m :=
  H.isNConnected_of_fillers fun y' _ _ g ↦ by
    have := hF y'
    exact exists_extension_cubeBoundary_contractible g

/-- **Theorem A** for weakly contractible homotopy fibres of `f`: non-empty, with all homotopy
groups trivial (so it applies when `f` is a weak homotopy equivalence and a fibration up to
homotopy). -/
theorem IsCartesianUpTo.isNConnected_of_weaklyContractible {X' Y' : Type u}
    [TopologicalSpace X'] [TopologicalSpace Y']
    {f' : C(X', Y')} {f : C(X, Y)} {a : C(X', X)} {b : C(Y', Y)} {h : b.comp f' = f.comp a}
    {m : ℕ} (H : IsCartesianUpTo h (m + 1)) (hne : ∀ y', Nonempty (hoFibre f (b y')))
    (hπ : ∀ y' (j : ℕ) (w : hoFibre f (b y')), Subsingleton (π_ j (hoFibre f (b y')) w)) :
    f'.IsNConnected m :=
  H.isNConnected_of_fillers fun y' {i} _ g ↦ by
    have := hne y'
    exact exists_extension_cubeBoundary (fun j _ w ↦ hπ y' j w) g

end Square

end AtlasOfSpheres
