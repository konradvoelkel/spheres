/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import TauCeti.Topology.Homotopy.SerreFibration.Connected
public import AtlasOfSpheres.ForMathlib.Algebra.Exact.Basic
public import AtlasOfSpheres.ForTauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace

/-!
# Fibre sequences and their long exact sequence of homotopy groups

A **fibre sequence** `F --i--> E --p--> B` over a point `b` of `B` is a Serre fibration `p`
together with an embedding `i` of `F` onto the fibre `p⁻¹(b)` (`TauCeti.IsFiberSequence`). For a
point `f` of `F` with `i f = e`, its homotopy groups form the long exact sequence

`⋯ → π_{n+1}(E, e) → π_{n+1}(B, b) → π_n(F, f) → π_n(E, e) → π_n(B, b) → ⋯ → π_0(E, e) → π_0(B, b)`,

of groups as long as the degrees are positive and of pointed sets at its end. TauCeti proves the
exactness for the fibre itself, with homotopy groups indexed by a finite type `N` and its
`Option N` (`TauCeti.Topology.Homotopy.SerreFibration.Exact`). This file states it once in the
form in which it is used: the fibre is any space `F` with its inclusion, the two degrees are any
index types `M` and `N` with `c : M ≃ Option N` (for natural numbers `Fin (n + 1)` and `Fin n`),
the base points are arbitrary, and the consequences that are read off the sequence again and again
are lemmas.

## Main definitions

* `TauCeti.IsFiberSequence i p b`: `p` is a Serre fibration and `i` is an embedding onto `p⁻¹(b)`.
* `TauCeti.IsFiberSequence.boundaryOf c f`: the boundary map `∂ : π_M(B, b) → π_N(F, f)` for
  `c : M ≃ Option N`; `TauCeti.IsFiberSequence.boundary f n` is the case
  `∂ : π_{n+1}(B, b) → π_n(F, f)` with `c = finSuccEquiv n`. As homomorphisms of groups, for `N`
  nonempty: `TauCeti.IsFiberSequence.boundaryOfHom` and `TauCeti.IsFiberSequence.boundaryHom`.
* `TauCeti.IsFiberSequence.projMulEquiv`: `π_{n+1}(E) ≃* π_{n+1}(B)` when `π_n(F)` and
  `π_{n+1}(F)` are trivial.
* `TauCeti.IsFiberSequence.inclMulEquiv`: `π_n(F) ≃* π_n(E)` when `π_n(B)` and `π_{n+1}(B)` are
  trivial, `n ≥ 1`.
* `TauCeti.IsFiberSequence.boundaryMulEquiv`: `π_{n+1}(B) ≃* π_n(F)` when `π_n(E)` and
  `π_{n+1}(E)` are trivial, `n ≥ 1`.

## Main results

Let `S : TauCeti.IsFiberSequence i p b` and `he : i f = e`. A statement about `S.boundaryOf c f`
applies to `S.boundary f n` as it stands, since the latter is an abbreviation.

* Exactness as pointed sets, also at the end of the sequence:
  `S.mem_range_map_incl_iff` at `π_N(E)`, `S.mem_range_map_proj_iff` at `π_M(B)`,
  `S.mem_range_boundaryOf_iff` at `π_N(F)`.
* Exactness of groups, for `N` nonempty (`Function.MulExact`): `S.mulExact_incl_proj`,
  `S.mulExact_proj_boundaryOf`, `S.mulExact_boundaryOf_incl`; the image of one map as the kernel
  of the next: `S.ker_projHom`, `S.ker_boundaryOfHom`, `S.ker_inclHom`.
* Naturality of the boundary map in maps of fibre sequences: `S.boundaryOf_map`. (The other two
  maps of the sequence are induced by continuous maps, so their naturality is
  `HomotopyGroup.map_comp_map_of_comp_eq`.)
* One trivial group: `S.surjective_map_proj`, `S.injective_map_proj` (fibre),
  `S.surjective_map_incl`, `S.injective_map_incl` (base), `S.surjective_boundary`,
  `S.injective_boundary` (total space).
* Two trivial groups: `S.bijective_map_proj`, `S.bijective_map_incl`, `S.bijective_boundary`.
* A group between two trivial groups is trivial: `S.subsingleton_total`, `S.subsingleton_fiber`,
  `S.subsingleton_base`.
* Connectivity: `S.isNConnected_incl`, the inclusion of the fibre is `n`-connected if `π_k(B)` is
  trivial for `k ≤ n`.
* A surjection next to an injection: `S.injective_map_proj_of_surjective_boundaryOf`,
  `S.surjective_map_proj_of_injective_map_incl`, its converse
  `S.injective_map_incl_of_surjective_map_proj`, `S.map_incl_eq_const_of_surjective_boundaryOf`.
* `TauCeti.TopCat.isFiberSequence_fiberι`: the fibre of a Serre fibration with its inclusion, in
  particular of a covering map (`TauCeti.TopCat.isFiberSequence_fiberι_of_isCoveringMap`), with
  the boundary map `TauCeti.TopCat.fibrationBoundary` (`TauCeti.TopCat.boundaryOf_fiberι`) and
  three statements with a point of the fibre as base point
  (`TauCeti.TopCat.mulExact_proj_boundaryOf_fiberι` and the two after it);
  `TauCeti.IsFiberSequence.of_homeomorph`: a space identified with the fibre by a homeomorphism,
  which is how TauCeti presents its fibrations (`TauCeti.TopCat.fibrationBoundaryOfHomeomorph`),
  with the boundary maps compared in `S.boundaryOf_eq_fibrationBoundaryOfHomeomorph` and, for
  the index types `Option N` and `N` of TauCeti, in `S.boundaryOf_refl`.

The consequences that relate two degrees without naming the boundary map are stated for the
degrees `n` and `n + 1`; each has a form for index types, with the suffix `_of_equiv`.

## Conventions

The group `π_{n+1}` is `π_ (n + 1)`, modelled on the cube `I^(Fin (n + 1))`, and `S.boundary f n`
takes the coordinate `0` of that cube as the direction that is lifted: it is TauCeti's
`fibrationBoundary` after reindexing along `finSuccEquiv n : Fin (n + 1) ≃ Option (Fin n)`, as in
all statements of TauCeti in degrees `n + 1`. Another identification `c` of `Fin (n + 1)` with
`Option (Fin n)`, for example `finSuccEquivLast n` for the last coordinate, gives the boundary map
`S.boundaryOf c f`; the two differ by a bijection of `π_{n+1}(B, b)` (`S.boundaryOf_congrEquiv`),
so the image, the fibre over the base point and every statement of exactness hold for each `c`.
For `n ≥ 1` the bijection is the sign of the permutation, which is not proved here.

## Generality

Any Serre fibration, any point of the base whose fibre is identified with `F`, any base point of
`F`, any degree. The spaces `E` and `B` lie in one universe, since `TauCeti.TopCat.serreFibrations`
is a property of morphisms of `TopCat.{u}`; `F` lies in any universe. Nothing is assumed about
path-connectedness: a statement is about the fibre over `b` and the base point `f` only.

The hypotheses of the consequences are single homotopy groups at the given base points, written as
explicit arguments of type `Subsingleton _`. Injectivity statements need `n ≥ 1`, where the kernel
of a homomorphism decides it; at `π_0` only the fibre over the base point is controlled. For the
boundary map `π_1(B, b) → π_0(F, f)` injectivity for a simply connected total space holds as well,
through the monodromy action (`TauCeti.TopCat.fibrationBoundary_eq_fiberMonodromy`); it is not
stated here.

## References

The statements are the textbook ones; the proofs are TauCeti's, and no source was read for this
file. The long exact sequence of a Serre fibration is in

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (not read);
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978 (not read).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology
open scoped Topology Topology.Homotopy

universe u v v'

namespace TauCeti

variable {F : Type v} {E B : Type u} [TopologicalSpace F] [TopologicalSpace E]
  [TopologicalSpace B]

/-- A **fibre sequence** `F --i--> E --p--> B` over the point `b`: the map `p` is a Serre
fibration, and `i` is an embedding of `F` onto the fibre `p⁻¹(b)`. -/
structure IsFiberSequence (i : C(F, E)) (p : C(E, B)) (b : B) : Prop where
  /-- The projection `p` is a Serre fibration. -/
  mem_serreFibrations : TopCat.serreFibrations (_root_.TopCat.ofHom p)
  /-- The map `i` is an embedding. -/
  isEmbedding : IsEmbedding i
  /-- The image of `i` is the fibre of `p` over `b`. -/
  range_eq : range i = p ⁻¹' {b}

namespace IsFiberSequence

variable {i : C(F, E)} {p : C(E, B)} {b : B} (S : IsFiberSequence i p b)

/-! ### The fibre -/

include S in
/-- The points of `F` lie over `b`. -/
lemma proj_incl (x : F) : p (i x) = b := by
  have h : i x ∈ p ⁻¹' {b} := S.range_eq ▸ mem_range_self x
  exact h

include S in
/-- A point of `E` that comes from `F` lies over `b`. -/
lemma proj_eq {f : F} {e : E} (he : i f = e) : p e = b :=
  he ▸ S.proj_incl f

/-- The homeomorphism from the fibre of `p` over `b` to `F` that inverts `i`. -/
def fiberHomeomorph : (_root_.TopCat.ofHom p).fiber b ≃ₜ F :=
  (S.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr S.range_eq)).symm

/-- The inverse of `S.fiberHomeomorph` is `i`. -/
@[simp]
lemma coe_fiberHomeomorph_symm_apply (x : F) : (S.fiberHomeomorph.symm x : E) = i x :=
  rfl

/-- The homeomorphism `S.fiberHomeomorph` inverts `i` on the fibre. -/
lemma incl_fiberHomeomorph_apply (y : (_root_.TopCat.ofHom p).fiber b) :
    i (S.fiberHomeomorph y) = y.val :=
  (S.coe_fiberHomeomorph_symm_apply (S.fiberHomeomorph y)).symm.trans
    (congrArg Subtype.val (S.fiberHomeomorph.symm_apply_apply y))

/-- A point of `F`, as a point of the fibre of `p` over `b`. -/
abbrev fiberPoint (f : F) : (_root_.TopCat.ofHom p).fiber b :=
  S.fiberHomeomorph.symm f

/-- A homeomorphism from the fibre to `F` whose inverse is `i` is `S.fiberHomeomorph`. -/
lemma fiberHomeomorph_eq (ψ : (_root_.TopCat.ofHom p).fiber b ≃ₜ F)
    (hψ : ∀ x, i x = (ψ.symm x).val) : ψ = S.fiberHomeomorph := by
  have h : ψ.symm = S.fiberHomeomorph.symm :=
    Homeomorph.ext fun x ↦ Subtype.ext ((hψ x).symm.trans (S.coe_fiberHomeomorph_symm_apply x).symm)
  rw [← ψ.symm_symm, h, Homeomorph.symm_symm]

/-- **A Serre fibration with a space identified with its fibre is a fibre sequence.** If
`ψ : p⁻¹(b) ≃ₜ F` is a homeomorphism and `i : F → E` is its inverse followed by the inclusion of
the fibre, then `F --i--> E --p--> B` is a fibre sequence. -/
theorem of_homeomorph {i : C(F, E)} {p : C(E, B)} {b : B}
    (hp : TopCat.serreFibrations (_root_.TopCat.ofHom p))
    (ψ : (_root_.TopCat.ofHom p).fiber b ≃ₜ F) (hψ : ∀ x, i x = (ψ.symm x).val) :
    IsFiberSequence i p b where
  mem_serreFibrations := hp
  isEmbedding := by
    have h : ⇑i = Subtype.val ∘ ψ.symm := funext hψ
    rw [h]
    exact IsEmbedding.subtypeVal.comp ψ.symm.isEmbedding
  range_eq := by
    have h : ⇑i = Subtype.val ∘ ψ.symm := funext hψ
    rw [h, range_comp, ψ.symm.surjective.range_eq, image_univ, Subtype.range_coe]
    rfl

/-! ### The boundary map -/

section Boundary

variable {M N : Type*} [Finite N] (c : M ≃ Option N) {f : F} {e : E}

/-- The **boundary map** `∂ : π_M(B, b) → π_N(F, f)` of a fibre sequence, for index types with an
identification `c : M ≃ Option N`, so that `M` has one element more than `N`: TauCeti's boundary
map of the Serre fibration `p`, from the cube `I^(Option N)` with its coordinate `none` as the
direction that is lifted, read in `F` and on the cube `I^M`. -/
def boundaryOf (f : F) : HomotopyGroup M B b → HomotopyGroup N F f :=
  TopCat.fibrationBoundaryOfHomeomorph N S.mem_serreFibrations S.fiberHomeomorph
      (S.fiberHomeomorph.apply_symm_apply f) ∘
    HomotopyGroup.congrEquiv c

/-- The **boundary map** `∂ : π_{n+1}(B, b) → π_n(F, f)` of a fibre sequence, in degrees indexed
by natural numbers: the coordinate `0` of the cube `I^(Fin (n + 1))` is the direction that is
lifted. -/
abbrev boundary (f : F) (n : ℕ) : π_ (n + 1) B b → π_ n F f :=
  S.boundaryOf (finSuccEquiv n) f

/-- The boundary map in terms of TauCeti's boundary map read in a model of the fibre. -/
lemma boundaryOf_apply (a : HomotopyGroup M B b) :
    S.boundaryOf c f a =
      TopCat.fibrationBoundaryOfHomeomorph N S.mem_serreFibrations S.fiberHomeomorph
        (S.fiberHomeomorph.apply_symm_apply f) (HomotopyGroup.congrEquiv c a) :=
  rfl

/-- **The boundary map is TauCeti's, for any identification of the fibre with `F`.** If
`ψ : p⁻¹(b) ≃ₜ F` is a homeomorphism inverse to `i`, then the boundary map of the fibre sequence is
`TauCeti.TopCat.fibrationBoundaryOfHomeomorph` for `ψ`, after reindexing the cube. -/
lemma boundaryOf_eq_fibrationBoundaryOfHomeomorph (ψ : (_root_.TopCat.ofHom p).fiber b ≃ₜ F)
    (hψ : ∀ x, i x = (ψ.symm x).val) {e' : (_root_.TopCat.ofHom p).fiber b} (he' : ψ e' = f)
    (a : HomotopyGroup M B b) :
    S.boundaryOf c f a =
      TopCat.fibrationBoundaryOfHomeomorph N S.mem_serreFibrations ψ he'
        (HomotopyGroup.congrEquiv c a) := by
  obtain rfl := S.fiberHomeomorph_eq ψ hψ
  obtain rfl : e' = S.fiberPoint f := (Homeomorph.symm_apply_eq _).2 he'.symm |>.symm
  rfl

/-- For the identity of `Option N` the boundary map is TauCeti's boundary map read in `F`, with
no reindexing. -/
lemma boundaryOf_refl (a : HomotopyGroup (Option N) B b) :
    S.boundaryOf (Equiv.refl (Option N)) f a =
      TopCat.fibrationBoundaryOfHomeomorph N S.mem_serreFibrations S.fiberHomeomorph
        (S.fiberHomeomorph.apply_symm_apply f) a := by
  rw [boundaryOf_apply, HomotopyGroup.congrEquiv_refl, Equiv.refl_apply]

/-- The boundary map sends the class of the constant loop to the class of the constant loop. -/
@[simp]
lemma boundaryOf_const :
    S.boundaryOf c f (⟦GenLoop.const⟧ : HomotopyGroup M B b) = ⟦GenLoop.const⟧ :=
  (congrArg _ (HomotopyGroup.congrEquiv_const c)).trans
    (TopCat.fibrationBoundaryOfHomeomorph_const _ _ _)

/-- **Another direction of the cube changes the boundary map by a reindexing of `π_M(B, b)`.**
For an equivalence `d : M' ≃ M`, the boundary map for `c` after reindexing along `d` is the
boundary map for `d` followed by `c`. In particular the image of the boundary map and its fibre
over the base point do not depend on the identification `c`. -/
theorem boundaryOf_congrEquiv {M' : Type*} (d : M' ≃ M) (a : HomotopyGroup M' B b) :
    S.boundaryOf c f (HomotopyGroup.congrEquiv d a) = S.boundaryOf (d.trans c) f a := by
  rw [boundaryOf_apply, boundaryOf_apply, HomotopyGroup.congrEquiv_congrEquiv]

/-! ### Exactness, as pointed sets -/

/-- **Exactness at `π_N(E, e)`.** A class of the total space comes from the fibre exactly when it
becomes trivial in the base. -/
theorem mem_range_map_incl_iff (he : i f = e) {a : HomotopyGroup N E e} :
    a ∈ range (HomotopyGroup.map (N := N) i he) ↔
      HomotopyGroup.map p (S.proj_eq he) a = ⟦GenLoop.const⟧ := by
  obtain rfl : (S.fiberPoint f).val = e := (S.coe_fiberHomeomorph_symm_apply f).trans he
  exact TopCat.mem_range_homotopyGroupMap_of_homeomorph_iff S.mem_serreFibrations
    (S.fiberHomeomorph.apply_symm_apply f) (fun x ↦ (S.coe_fiberHomeomorph_symm_apply x).symm) he

variable {c}

/-- **Exactness at `π_M(B, b)`.** A class of the base comes from the total space exactly when
its boundary is trivial. -/
theorem mem_range_map_proj_iff (he : i f = e) {a : HomotopyGroup M B b} :
    a ∈ range (HomotopyGroup.map (N := M) p (S.proj_eq he)) ↔
      S.boundaryOf c f a = ⟦GenLoop.const⟧ := by
  obtain rfl : (S.fiberPoint f).val = e := (S.coe_fiberHomeomorph_symm_apply f).trans he
  rw [← HomotopyGroup.congrEquiv_mem_range_map_iff p _ c]
  exact TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundaryOfHomeomorph_eq
    S.mem_serreFibrations (S.fiberHomeomorph.apply_symm_apply f)

/-- **Exactness at `π_N(F, f)`.** A class of the fibre is a boundary exactly when it becomes
trivial in the total space. -/
theorem mem_range_boundaryOf_iff (he : i f = e) {a : HomotopyGroup N F f} :
    a ∈ range (S.boundaryOf c f) ↔ HomotopyGroup.map i he a = ⟦GenLoop.const⟧ := by
  obtain rfl : (S.fiberPoint f).val = e := (S.coe_fiberHomeomorph_symm_apply f).trans he
  rw [boundaryOf, range_comp, (HomotopyGroup.congrEquiv c).surjective.range_eq, image_univ]
  exact TopCat.mem_range_fibrationBoundaryOfHomeomorph_iff S.mem_serreFibrations
    (S.fiberHomeomorph.apply_symm_apply f) (fun x ↦ (S.coe_fiberHomeomorph_symm_apply x).symm) he

/-- The composite `π_N(F, f) → π_N(E, e) → π_N(B, b)` is trivial. -/
theorem map_proj_map_incl (he : i f = e) (a : HomotopyGroup N F f) :
    HomotopyGroup.map p (S.proj_eq he) (HomotopyGroup.map i he a) = ⟦GenLoop.const⟧ :=
  (S.mem_range_map_incl_iff he).1 ⟨a, rfl⟩

variable (c) in
/-- The composite `π_M(E, e) → π_M(B, b) → π_N(F, f)` is trivial. -/
theorem boundaryOf_map_proj (he : i f = e) (a : HomotopyGroup M E e) :
    S.boundaryOf c f (HomotopyGroup.map p (S.proj_eq he) a) = ⟦GenLoop.const⟧ :=
  (S.mem_range_map_proj_iff he).1 ⟨a, rfl⟩

variable (c) in
/-- The composite `π_M(B, b) → π_N(F, f) → π_N(E, e)` is trivial. -/
theorem map_incl_boundaryOf (he : i f = e) (a : HomotopyGroup M B b) :
    HomotopyGroup.map i he (S.boundaryOf c f a) = ⟦GenLoop.const⟧ :=
  (S.mem_range_boundaryOf_iff he).1 ⟨a, rfl⟩

/-! ### Naturality -/

section Naturality

variable {F' : Type v'} {E' B' : Type u} [TopologicalSpace F'] [TopologicalSpace E']
  [TopologicalSpace B'] {i' : C(F', E')} {p' : C(E', B')} {b' : B'}

variable (c) in
/-- **Naturality of the boundary map.** A map of fibre sequences, that is, maps `φ : F → F'`,
`g : E → E'` and `h : B → B'` commuting with the inclusions and the projections and with
`h b = b'`, intertwines the boundary maps with the maps induced by `h` and by `φ`.

Proof: read between the fibres $p^{-1}(b)$ and $p'^{-1}(b')$ themselves (`S.fiberHomeomorph`), `φ`
is the restriction of `g`, and for a map of Serre fibrations with its restriction to the fibres
the statement is TauCeti's `TauCeti.TopCat.fibrationBoundary_map_of_eq`. The reindexing of the
cube commutes with the map induced by `h` (`HomotopyGroup.map_congrEquiv`, TauCeti). -/
theorem boundaryOf_map (S' : IsFiberSequence i' p' b') (φ : C(F, F')) (g : C(E, E'))
    (h : C(B, B')) (hi : g.comp i = i'.comp φ) (hp : p'.comp g = h.comp p) (hb : h b = b')
    {f' : F'} (hf : φ f = f') (a : HomotopyGroup M B b) :
    S'.boundaryOf c f' (HomotopyGroup.map h hb a) =
      HomotopyGroup.map φ hf (S.boundaryOf c f a) := by
  have sq : CommSq (_root_.TopCat.ofHom g) (_root_.TopCat.ofHom p) (_root_.TopCat.ofHom p')
      (_root_.TopCat.ofHom h) := ⟨congrArg _root_.TopCat.ofHom hp⟩
  -- the map of fibres, read between the fibres themselves
  let Φ : C((_root_.TopCat.ofHom p).fiber b, (_root_.TopCat.ofHom p').fiber b') :=
    ⟨fun x ↦ S'.fiberHomeomorph.symm (φ (S.fiberHomeomorph x)), by fun_prop⟩
  have hΦ (x : (_root_.TopCat.ofHom p).fiber b) : (Φ x : E') = g x.val := by
    change (S'.fiberHomeomorph.symm (φ (S.fiberHomeomorph x)) : E') = g x.val
    rw [S'.coe_fiberHomeomorph_symm_apply, ← S.incl_fiberHomeomorph_apply x]
    exact (DFunLike.congr_fun hi (S.fiberHomeomorph x)).symm
  have hΦ₀ : Φ (S.fiberPoint f) = S'.fiberPoint f' := by
    change S'.fiberHomeomorph.symm (φ (S.fiberHomeomorph (S.fiberHomeomorph.symm f))) = _
    rw [Homeomorph.apply_symm_apply, hf]
  have key := TopCat.fibrationBoundary_map_of_eq (N := N) sq S.mem_serreFibrations
    S'.mem_serreFibrations hb Φ hΦ hΦ₀ (HomotopyGroup.congrEquiv c a)
  rw [boundaryOf_apply, boundaryOf_apply, ← HomotopyGroup.map_congrEquiv,
    TopCat.fibrationBoundaryOfHomeomorph_apply, TopCat.fibrationBoundaryOfHomeomorph_apply]
  refine (congrArg _ key).trans ?_
  rw [HomotopyGroup.homeomorphEquivOfEq_apply, HomotopyGroup.homeomorphEquivOfEq_apply,
    HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
  refine HomotopyGroup.map_congr (ContinuousMap.ext fun x ↦ ?_) _ _ _
  change S'.fiberHomeomorph (S'.fiberHomeomorph.symm (φ (S.fiberHomeomorph x))) =
    φ (S.fiberHomeomorph x)
  rw [Homeomorph.apply_symm_apply]

end Naturality

/-! ### Exactness, as groups -/

section Group

variable [DecidableEq N] [Nonempty N]

/-- **Exactness of groups at `π_N(E, e)`,** `N` nonempty: the sequence
`π_N(F, f) → π_N(E, e) → π_N(B, b)` is exact. -/
theorem mulExact_incl_proj (he : i f = e) :
    MulExact (HomotopyGroup.mapHom (N := N) i he)
      (HomotopyGroup.mapHom (N := N) p (S.proj_eq he)) := fun a ↦ by
  rw [HomotopyGroup.mapHom_apply, ← HomotopyGroup.mk_const_eq_one]
  exact (S.mem_range_map_incl_iff he).symm

/-- For `N` nonempty, the kernel of `π_N(E, e) → π_N(B, b)` is the image of `π_N(F, f)`. -/
lemma ker_projHom (he : i f = e) :
    (HomotopyGroup.mapHom (N := N) p (S.proj_eq he)).ker =
      (HomotopyGroup.mapHom (N := N) i he).range :=
  (S.mulExact_incl_proj he).monoidHom_ker_eq

variable [DecidableEq M] [Nonempty M]

variable (c) in
/-- For `N` nonempty, the boundary map `π_M(B, b) →* π_N(F, f)` as a homomorphism of groups. -/
def boundaryOfHom (f : F) : HomotopyGroup M B b →* HomotopyGroup N F f :=
  (TopCat.fibrationBoundaryOfHomeomorphHom N S.mem_serreFibrations S.fiberHomeomorph
      (S.fiberHomeomorph.apply_symm_apply f)).comp
    (HomotopyGroup.congrMulEquiv c).toMonoidHom

/-- For `n ≥ 1`, the boundary map `π_{n+1}(B, b) →* π_n(F, f)` as a homomorphism of groups. -/
abbrev boundaryHom (f : F) (n : ℕ) [NeZero n] : π_ (n + 1) B b →* π_ n F f :=
  S.boundaryOfHom (finSuccEquiv n) f

/-- The homomorphism `S.boundaryOfHom` is the boundary map. -/
@[simp]
lemma coe_boundaryOfHom : ⇑(S.boundaryOfHom c f) = S.boundaryOf c f := by
  funext a
  change TopCat.fibrationBoundaryOfHomeomorphHom N S.mem_serreFibrations S.fiberHomeomorph
    (S.fiberHomeomorph.apply_symm_apply f) (HomotopyGroup.congrMulEquiv c a) = _
  rw [TopCat.coe_fibrationBoundaryOfHomeomorphHom, HomotopyGroup.congrMulEquiv_apply]
  rfl

/-- The homomorphism `S.boundaryOfHom` is the boundary map, on elements. -/
lemma boundaryOfHom_apply (a : HomotopyGroup M B b) :
    S.boundaryOfHom c f a = S.boundaryOf c f a :=
  congrFun S.coe_boundaryOfHom a

/-- For `N` nonempty the boundary map is multiplicative. -/
lemma boundaryOf_mul (a a' : HomotopyGroup M B b) :
    S.boundaryOf c f (a * a') = S.boundaryOf c f a * S.boundaryOf c f a' := by
  simpa only [boundaryOfHom_apply] using map_mul (S.boundaryOfHom c f) a a'

/-- For `N` nonempty the boundary map sends the neutral element to the neutral element. -/
@[simp]
lemma boundaryOf_one : S.boundaryOf c f (1 : HomotopyGroup M B b) = 1 := by
  simpa only [boundaryOfHom_apply] using map_one (S.boundaryOfHom c f)

/-- For `N` nonempty the boundary map commutes with inverses. -/
lemma boundaryOf_inv (a : HomotopyGroup M B b) :
    S.boundaryOf c f a⁻¹ = (S.boundaryOf c f a)⁻¹ := by
  simpa only [boundaryOfHom_apply] using map_inv (S.boundaryOfHom c f) a

/-- **Exactness of groups at `π_M(B, b)`,** `N` nonempty: the sequence
`π_M(E, e) → π_M(B, b) → π_N(F, f)` is exact. -/
theorem mulExact_proj_boundaryOf (he : i f = e) :
    MulExact (HomotopyGroup.mapHom (N := M) p (S.proj_eq he)) (S.boundaryOfHom c f) :=
  fun a ↦ by
    rw [boundaryOfHom_apply, ← HomotopyGroup.mk_const_eq_one]
    exact (S.mem_range_map_proj_iff he).symm

/-- **Exactness of groups at `π_N(F, f)`,** `N` nonempty: the sequence
`π_M(B, b) → π_N(F, f) → π_N(E, e)` is exact. -/
theorem mulExact_boundaryOf_incl (he : i f = e) :
    MulExact (S.boundaryOfHom c f) (HomotopyGroup.mapHom (N := N) i he) := fun a ↦ by
  rw [HomotopyGroup.mapHom_apply, ← HomotopyGroup.mk_const_eq_one, coe_boundaryOfHom]
  exact (S.mem_range_boundaryOf_iff he).symm

/-- For `N` nonempty, the kernel of the boundary map `π_M(B, b) → π_N(F, f)` is the image of
`π_M(E, e)`. -/
lemma ker_boundaryOfHom (he : i f = e) :
    (S.boundaryOfHom c f).ker = (HomotopyGroup.mapHom (N := M) p (S.proj_eq he)).range :=
  (S.mulExact_proj_boundaryOf he).monoidHom_ker_eq

/-- For `N` nonempty, the kernel of `π_N(F, f) → π_N(E, e)` is the image of the boundary map. -/
lemma ker_inclHom (he : i f = e) :
    (HomotopyGroup.mapHom (N := N) i he).ker = (S.boundaryOfHom c f).range :=
  (S.mulExact_boundaryOf_incl he).monoidHom_ker_eq

end Group

/-! ### One trivial group -/

/-- **A trivial `π_N(F)` makes `π_M(E) → π_M(B)` surjective.** -/
theorem surjective_map_proj_of_equiv (c : M ≃ Option N)
    (he : i f = e) (hF : Subsingleton (HomotopyGroup N F f)) :
    Surjective (HomotopyGroup.map (N := M) p (S.proj_eq he)) := fun _ ↦
  (S.mem_range_map_proj_iff (c := c) he).2 (Subsingleton.elim _ _)

/-- **A trivial `π_N(F)` makes `π_N(E) → π_N(B)` injective,** `N` nonempty. -/
theorem injective_map_proj [Nonempty N] (he : i f = e)
    (hF : Subsingleton (HomotopyGroup N F f)) :
    Injective (HomotopyGroup.map (N := N) p (S.proj_eq he)) := by
  classical
  exact (S.mulExact_incl_proj he).injective_of_subsingleton

include S in
/-- **A trivial `π_N(B)` makes `π_N(F) → π_N(E)` surjective.** -/
theorem surjective_map_incl (he : i f = e) (hB : Subsingleton (HomotopyGroup N B b)) :
    Surjective (HomotopyGroup.map (N := N) i he) := fun _ ↦
  (S.mem_range_map_incl_iff he).2 (Subsingleton.elim _ _)

include S in
/-- **A trivial `π_M(B)` makes `π_N(F) → π_N(E)` injective,** `N` nonempty. -/
theorem injective_map_incl_of_equiv (c : M ≃ Option N) [Nonempty N] (he : i f = e)
    (hB : Subsingleton (HomotopyGroup M B b)) : Injective (HomotopyGroup.map (N := N) i he) := by
  classical
  have : Nonempty M := ⟨c.symm none⟩
  exact (S.mulExact_boundaryOf_incl (c := c) he).injective_of_subsingleton

variable (c) in
/-- **A trivial `π_N(E)` makes the boundary map `π_M(B) → π_N(F)` surjective.** -/
theorem surjective_boundaryOf (he : i f = e) (hE : Subsingleton (HomotopyGroup N E e)) :
    Surjective (S.boundaryOf c f) := fun _ ↦
  (S.mem_range_boundaryOf_iff he).2 (Subsingleton.elim _ _)

variable (c) in
/-- **A trivial `π_M(E)` makes the boundary map `π_M(B) → π_N(F)` injective,** `N` nonempty. -/
theorem injective_boundaryOf [Nonempty N] (he : i f = e)
    (hE : Subsingleton (HomotopyGroup M E e)) : Injective (S.boundaryOf c f) := by
  classical
  have : Nonempty M := ⟨c.symm none⟩
  rw [← coe_boundaryOfHom]
  exact (S.mulExact_proj_boundaryOf he).injective_of_subsingleton

/-! ### Two trivial groups -/

/-- **The projection is bijective where the fibre has no homotopy.** If `π_N(F, f)` and
`π_M(F, f)` are trivial, then `p` induces a bijection `π_M(E, e) → π_M(B, b)`. -/
theorem bijective_map_proj_of_equiv (c : M ≃ Option N) (he : i f = e)
    (hF₀ : Subsingleton (HomotopyGroup N F f)) (hF₁ : Subsingleton (HomotopyGroup M F f)) :
    Bijective (HomotopyGroup.map (N := M) p (S.proj_eq he)) := by
  have : Nonempty M := ⟨c.symm none⟩
  have : Finite M := Finite.of_equiv _ c.symm
  exact ⟨S.injective_map_proj he hF₁, S.surjective_map_proj_of_equiv c he hF₀⟩

include S in
/-- **The inclusion of the fibre is bijective where the base has no homotopy,** `N` nonempty. If
`π_N(B, b)` and `π_M(B, b)` are trivial, then `i` induces a bijection `π_N(F, f) → π_N(E, e)`. -/
theorem bijective_map_incl_of_equiv (c : M ≃ Option N) [Nonempty N] (he : i f = e)
    (hB₀ : Subsingleton (HomotopyGroup N B b))
    (hB₁ : Subsingleton (HomotopyGroup M B b)) :
    Bijective (HomotopyGroup.map (N := N) i he) :=
  ⟨S.injective_map_incl_of_equiv c he hB₁, S.surjective_map_incl he hB₀⟩

variable (c) in
/-- **The boundary map is bijective where the total space has no homotopy,** `N` nonempty. If
`π_N(E, e)` and `π_M(E, e)` are trivial, then the boundary map `π_M(B, b) → π_N(F, f)` is
bijective. -/
theorem bijective_boundaryOf [Nonempty N] (he : i f = e)
    (hE₀ : Subsingleton (HomotopyGroup N E e))
    (hE₁ : Subsingleton (HomotopyGroup M E e)) : Bijective (S.boundaryOf c f) :=
  ⟨S.injective_boundaryOf c he hE₁, S.surjective_boundaryOf c he hE₀⟩

/-! ### A group between two trivial groups -/

include S in
/-- **The total space has no more homotopy than the fibre and the base.** If `π_N(F, f)` and
`π_N(B, b)` are trivial, then so is `π_N(E, e)`. -/
theorem subsingleton_total (he : i f = e) (hF : Subsingleton (HomotopyGroup N F f))
    (hB : Subsingleton (HomotopyGroup N B b)) : Subsingleton (HomotopyGroup N E e) :=
  (S.surjective_map_incl he hB).subsingleton

include S in
/-- **The fibre has no more homotopy than the total space and the base one degree up.** If
`π_N(E, e)` and `π_M(B, b)` are trivial, then so is `π_N(F, f)`. -/
theorem subsingleton_fiber_of_equiv (c : M ≃ Option N)
    (he : i f = e) (hE : Subsingleton (HomotopyGroup N E e))
    (hB : Subsingleton (HomotopyGroup M B b)) : Subsingleton (HomotopyGroup N F f) :=
  (S.surjective_boundaryOf c he hE).subsingleton

include S in
/-- **The base has no more homotopy than the total space and the fibre one degree down.** If
`π_M(E, e)` and `π_N(F, f)` are trivial, then so is `π_M(B, b)`. -/
theorem subsingleton_base_of_equiv (c : M ≃ Option N)
    (he : i f = e) (hE : Subsingleton (HomotopyGroup M E e))
    (hF : Subsingleton (HomotopyGroup N F f)) : Subsingleton (HomotopyGroup M B b) :=
  (S.surjective_map_proj_of_equiv c he hF).subsingleton

/-! ### A surjection next to an injection -/

/-- If the boundary map `π_M(B) → π_N(F)` is surjective, every class of `π_N(F, f)` becomes
trivial in `π_N(E, e)`. -/
theorem map_incl_eq_const_of_surjective_boundaryOf (he : i f = e)
    (h : Surjective (S.boundaryOf c f)) (a : HomotopyGroup N F f) :
    HomotopyGroup.map i he a = ⟦GenLoop.const⟧ :=
  (S.mem_range_boundaryOf_iff he).1 (h a)

/-- **A surjective boundary map makes the projection injective,** `N` nonempty. If
`π_M(B) → π_N(F)` is surjective, then `π_N(E) → π_N(B)` is injective. -/
theorem injective_map_proj_of_surjective_boundaryOf [Nonempty N] (he : i f = e)
    (h : Surjective (S.boundaryOf c f)) :
    Injective (HomotopyGroup.map (N := N) p (S.proj_eq he)) := by
  classical
  refine (injective_iff_map_eq_one (HomotopyGroup.mapHom (N := N) p (S.proj_eq he))).2
    fun a ha ↦ ?_
  obtain ⟨d, rfl⟩ := (S.mulExact_incl_proj he a).1 ha
  rw [HomotopyGroup.mapHom_apply, S.map_incl_eq_const_of_surjective_boundaryOf he h,
    HomotopyGroup.mk_const_eq_one]

/-- **An injective inclusion of the fibre makes the projection surjective one degree up.** If
`π_N(F) → π_N(E)` is injective, then `π_M(E) → π_M(B)` is surjective. -/
theorem surjective_map_proj_of_injective_map_incl_of_equiv (c : M ≃ Option N) (he : i f = e)
    (h : Injective (HomotopyGroup.map (N := N) i he)) :
    Surjective (HomotopyGroup.map (N := M) p (S.proj_eq he)) := fun a ↦
  (S.mem_range_map_proj_iff (c := c) he).2 (h ((S.map_incl_boundaryOf c he a).trans
    ((HomotopyGroup.map_mk _ _ _).trans (congrArg _ (GenLoop.map_const _ _))).symm))

/-- **A surjective projection makes the inclusion of the fibre injective one degree down,** `N`
nonempty. If `π_M(E) → π_M(B)` is surjective, then `π_N(F) → π_N(E)` is injective.

Proof: by exactness at `π_N(F)` an element of the kernel is a boundary `∂d`; `d` is the image of
a class of `π_M(E)`, and the boundary of such a class is trivial by exactness at `π_M(B)`. -/
theorem injective_map_incl_of_surjective_map_proj_of_equiv (c : M ≃ Option N) [Nonempty N]
    (he : i f = e) (h : Surjective (HomotopyGroup.map (N := M) p (S.proj_eq he))) :
    Injective (HomotopyGroup.map (N := N) i he) := by
  classical
  have : Nonempty M := ⟨c.symm none⟩
  refine (injective_iff_map_eq_one (HomotopyGroup.mapHom (N := N) i he)).2 fun a ha ↦ ?_
  obtain ⟨d, rfl⟩ := (S.mulExact_boundaryOf_incl (c := c) he a).1 ha
  obtain ⟨d', rfl⟩ := h d
  exact (S.mulExact_proj_boundaryOf (c := c) he _).2 ⟨d', rfl⟩

end Boundary

/-! ### Degrees indexed by natural numbers

The statements above that relate two degrees without naming the boundary map, for the degrees `n`
and `n + 1`, and the isomorphisms of groups. -/

section Nat

variable {f : F} {e : E} {n : ℕ}

/-- **A trivial `π_n(F)` makes `π_{n+1}(E) → π_{n+1}(B)` surjective.** -/
theorem surjective_map_proj (he : i f = e) (hF : Subsingleton (π_ n F f)) :
    Surjective (HomotopyGroup.map (N := Fin (n + 1)) p (S.proj_eq he)) :=
  S.surjective_map_proj_of_equiv (finSuccEquiv n) he hF

include S in
/-- **A trivial `π_{n+1}(B)` makes `π_n(F) → π_n(E)` injective,** `n ≥ 1`. -/
theorem injective_map_incl [NeZero n] (he : i f = e) (hB : Subsingleton (π_ (n + 1) B b)) :
    Injective (HomotopyGroup.map (N := Fin n) i he) :=
  S.injective_map_incl_of_equiv (finSuccEquiv n) he hB

/-- **A trivial `π_n(E)` makes the boundary map `π_{n+1}(B) → π_n(F)` surjective.** -/
theorem surjective_boundary (he : i f = e) (hE : Subsingleton (π_ n E e)) :
    Surjective (S.boundary f n) :=
  S.surjective_boundaryOf _ he hE

/-- **A trivial `π_{n+1}(E)` makes the boundary map `π_{n+1}(B) → π_n(F)` injective,**
`n ≥ 1`. -/
theorem injective_boundary [NeZero n] (he : i f = e) (hE : Subsingleton (π_ (n + 1) E e)) :
    Injective (S.boundary f n) :=
  S.injective_boundaryOf _ he hE

/-- **The projection is bijective where the fibre has no homotopy.** If `π_n(F, f)` and
`π_{n+1}(F, f)` are trivial, then `p` induces a bijection `π_{n+1}(E, e) → π_{n+1}(B, b)`. -/
theorem bijective_map_proj (he : i f = e) (hF₀ : Subsingleton (π_ n F f))
    (hF₁ : Subsingleton (π_ (n + 1) F f)) :
    Bijective (HomotopyGroup.map (N := Fin (n + 1)) p (S.proj_eq he)) :=
  S.bijective_map_proj_of_equiv (finSuccEquiv n) he hF₀ hF₁

/-- The isomorphism `π_{n+1}(E, e) ≃* π_{n+1}(B, b)` induced by the projection of a fibre sequence
whose fibre has trivial `π_n` and `π_{n+1}`. -/
def projMulEquiv (he : i f = e) (hF₀ : Subsingleton (π_ n F f))
    (hF₁ : Subsingleton (π_ (n + 1) F f)) : π_ (n + 1) E e ≃* π_ (n + 1) B b :=
  MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin (n + 1)) p (S.proj_eq he))
    (S.bijective_map_proj he hF₀ hF₁)

/-- The isomorphism `S.projMulEquiv` is the map induced by the projection. -/
@[simp]
lemma projMulEquiv_apply (he : i f = e) (hF₀ : Subsingleton (π_ n F f))
    (hF₁ : Subsingleton (π_ (n + 1) F f)) (a : π_ (n + 1) E e) :
    S.projMulEquiv he hF₀ hF₁ a = HomotopyGroup.map p (S.proj_eq he) a :=
  rfl

include S in
/-- **The inclusion of the fibre is bijective where the base has no homotopy,** `n ≥ 1`. If
`π_n(B, b)` and `π_{n+1}(B, b)` are trivial, then `i` induces a bijection
`π_n(F, f) → π_n(E, e)`. -/
theorem bijective_map_incl [NeZero n] (he : i f = e) (hB₀ : Subsingleton (π_ n B b))
    (hB₁ : Subsingleton (π_ (n + 1) B b)) :
    Bijective (HomotopyGroup.map (N := Fin n) i he) :=
  S.bijective_map_incl_of_equiv (finSuccEquiv n) he hB₀ hB₁

/-- The isomorphism `π_n(F, f) ≃* π_n(E, e)`, `n ≥ 1`, induced by the inclusion of the fibre of a
fibre sequence whose base has trivial `π_n` and `π_{n+1}`. -/
def inclMulEquiv [NeZero n] (he : i f = e) (hB₀ : Subsingleton (π_ n B b))
    (hB₁ : Subsingleton (π_ (n + 1) B b)) : π_ n F f ≃* π_ n E e :=
  MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin n) i he)
    (S.bijective_map_incl he hB₀ hB₁)

/-- The isomorphism `S.inclMulEquiv` is the map induced by the inclusion of the fibre. -/
@[simp]
lemma inclMulEquiv_apply [NeZero n] (he : i f = e) (hB₀ : Subsingleton (π_ n B b))
    (hB₁ : Subsingleton (π_ (n + 1) B b)) (a : π_ n F f) :
    S.inclMulEquiv he hB₀ hB₁ a = HomotopyGroup.map i he a :=
  rfl

/-- **The boundary map is bijective where the total space has no homotopy,** `n ≥ 1`. If
`π_n(E, e)` and `π_{n+1}(E, e)` are trivial, then the boundary map `π_{n+1}(B, b) → π_n(F, f)` is
bijective. -/
theorem bijective_boundary [NeZero n] (he : i f = e) (hE₀ : Subsingleton (π_ n E e))
    (hE₁ : Subsingleton (π_ (n + 1) E e)) : Bijective (S.boundary f n) :=
  S.bijective_boundaryOf _ he hE₀ hE₁

/-- The isomorphism `π_{n+1}(B, b) ≃* π_n(F, f)`, `n ≥ 1`, given by the boundary map of a fibre
sequence whose total space has trivial `π_n` and `π_{n+1}`. -/
def boundaryMulEquiv [NeZero n] (he : i f = e) (hE₀ : Subsingleton (π_ n E e))
    (hE₁ : Subsingleton (π_ (n + 1) E e)) : π_ (n + 1) B b ≃* π_ n F f :=
  MulEquiv.ofBijective (S.boundaryHom f n)
    (by rw [coe_boundaryOfHom]; exact S.bijective_boundary he hE₀ hE₁)

/-- The isomorphism `S.boundaryMulEquiv` is the boundary map. -/
@[simp]
lemma boundaryMulEquiv_apply [NeZero n] (he : i f = e) (hE₀ : Subsingleton (π_ n E e))
    (hE₁ : Subsingleton (π_ (n + 1) E e)) (a : π_ (n + 1) B b) :
    S.boundaryMulEquiv he hE₀ hE₁ a = S.boundary f n a :=
  S.boundaryOfHom_apply a

include S in
/-- **The fibre has no more homotopy than the total space and the base one degree up.** If
`π_n(E, e)` and `π_{n+1}(B, b)` are trivial, then so is `π_n(F, f)`. -/
theorem subsingleton_fiber (he : i f = e) (hE : Subsingleton (π_ n E e))
    (hB : Subsingleton (π_ (n + 1) B b)) : Subsingleton (π_ n F f) :=
  S.subsingleton_fiber_of_equiv (finSuccEquiv n) he hE hB

include S in
/-- **The base has no more homotopy than the total space and the fibre one degree down.** If
`π_{n+1}(E, e)` and `π_n(F, f)` are trivial, then so is `π_{n+1}(B, b)`. -/
theorem subsingleton_base (he : i f = e) (hE : Subsingleton (π_ (n + 1) E e))
    (hF : Subsingleton (π_ n F f)) : Subsingleton (π_ (n + 1) B b) :=
  S.subsingleton_base_of_equiv (finSuccEquiv n) he hE hF

/-- **An injective inclusion of the fibre makes the projection surjective one degree up.** If
`π_n(F) → π_n(E)` is injective, then `π_{n+1}(E) → π_{n+1}(B)` is surjective. -/
theorem surjective_map_proj_of_injective_map_incl (he : i f = e)
    (h : Injective (HomotopyGroup.map (N := Fin n) i he)) :
    Surjective (HomotopyGroup.map (N := Fin (n + 1)) p (S.proj_eq he)) :=
  S.surjective_map_proj_of_injective_map_incl_of_equiv (finSuccEquiv n) he h

/-- **A surjective projection makes the inclusion of the fibre injective one degree down.** If
`π_{n+1}(E) → π_{n+1}(B)` is surjective, then `π_n(F) → π_n(E)` is injective, `n ≥ 1`. -/
theorem injective_map_incl_of_surjective_map_proj [NeZero n] (he : i f = e)
    (h : Surjective (HomotopyGroup.map (N := Fin (n + 1)) p (S.proj_eq he))) :
    Injective (HomotopyGroup.map (N := Fin n) i he) :=
  S.injective_map_incl_of_surjective_map_proj_of_equiv (finSuccEquiv n) he h

end Nat

/-! ### Connectivity -/

include S in
/-- **The inclusion of the fibre over an `n`-connected base is an `n`-connected map.** If
`π_k(B, b)` is trivial for every `k ≤ n` (for `k = 0` this says that `B` is path-connected), then
`i : F → E` induces bijections on `π_k` for `k < n` and surjections on `π_n`, at every base point,
and every point of `E` is joined to the fibre.

Proof: `i` is the inclusion of the fibre $p^{-1}(b)$ after the homeomorphism
`S.fiberHomeomorph` of `F` with it. The inclusion of the fibre is `n`-connected
(`TauCeti.TopCat.isNConnected_fiberι_of_mem_serreFibrations`, TauCeti, from the long exact
sequence), a homeomorphism is a weak homotopy equivalence, and `n`-connected maps compose. -/
theorem isNConnected_incl {n : ℕ} (hB : ∀ k ≤ n, Subsingleton (π_ k B b)) : i.IsNConnected n := by
  have h := (TopCat.isNConnected_fiberι_of_mem_serreFibrations S.mem_serreFibrations hB).comp
    (S.fiberHomeomorph.symm.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected n)
  convert h using 1
  refine ContinuousMap.ext fun x ↦ ?_
  have hx : ((_root_.TopCat.ofHom p).fiberι b).hom (S.fiberHomeomorph.symm x) =
      (S.fiberHomeomorph.symm x : E) :=
    _root_.TopCat.Hom.fiberι_apply (_root_.TopCat.ofHom p) b (S.fiberHomeomorph.symm x)
  exact (S.coe_fiberHomeomorph_symm_apply x).symm.trans hx.symm

end IsFiberSequence

/-! ### The fibre of a Serre fibration -/

/-- **A Serre fibration and the inclusion of its fibre form a fibre sequence.** -/
theorem TopCat.isFiberSequence_fiberι {E B : TopCat.{u}} {p : E ⟶ B}
    (hp : TopCat.serreFibrations p) (b : B) :
    IsFiberSequence (p.fiberι b).hom p.hom b where
  mem_serreFibrations := hp
  isEmbedding := by
    have h : ⇑(p.fiberι b).hom = Subtype.val := funext fun x ↦ _root_.TopCat.Hom.fiberι_apply p b x
    rw [h]
    exact IsEmbedding.subtypeVal
  range_eq := by
    have h : ⇑(p.fiberι b).hom = Subtype.val := funext fun x ↦ _root_.TopCat.Hom.fiberι_apply p b x
    rw [h]
    exact Subtype.range_coe

/-- The boundary map of the fibre sequence of a Serre fibration and its fibre is TauCeti's
boundary map `TauCeti.TopCat.fibrationBoundary`, after reindexing the cube `I^M` by `Option N`. -/
lemma TopCat.boundaryOf_fiberι {E B : TopCat.{u}} {p : E ⟶ B} (hp : TopCat.serreFibrations p)
    {b : B} {M N : Type*} [Finite N] (c : M ≃ Option N) (e : p.fiber b)
    (a : HomotopyGroup M B b) :
    (TopCat.isFiberSequence_fiberι hp b).boundaryOf c e a =
      TopCat.fibrationBoundary hp e (HomotopyGroup.congrEquiv c a) := by
  refine ((TopCat.isFiberSequence_fiberι hp b).boundaryOf_eq_fibrationBoundaryOfHomeomorph c
    (Homeomorph.refl _) (fun x ↦ _root_.TopCat.Hom.fiberι_apply p b x) rfl a).trans ?_
  rw [TopCat.fibrationBoundaryOfHomeomorph_apply, HomotopyGroup.homeomorphEquivOfEq_apply]
  exact HomotopyGroup.map_id_apply _

/-! The statements that the atlas reads off this fibre sequence, with a point `e` of the fibre as
the base point of the fibre and of the total space: the equation `(p.fiberι b).hom e = e.val`,
which the general forms ask for, is supplied here once. -/

/-- **Exactness at the base, for the fibre of a Serre fibration.** For a point `e` of the fibre
$p^{-1}(b)$, the sequence $\pi_M(E, e) \to \pi_M(B, b) \to \pi_N(p^{-1}(b), e)$ of groups is
exact. -/
theorem TopCat.mulExact_proj_boundaryOf_fiberι {E B : TopCat.{u}} {p : E ⟶ B}
    (hp : TopCat.serreFibrations p) {b : B} (e : p.fiber b) {M N : Type*} [Finite N]
    [DecidableEq N] [Nonempty N] [DecidableEq M] [Nonempty M] (c : M ≃ Option N) :
    MulExact (HomotopyGroup.mapHom (N := M) p.hom (Set.mem_singleton_iff.1 e.property))
      ((TopCat.isFiberSequence_fiberι hp b).boundaryOfHom c e) :=
  (TopCat.isFiberSequence_fiberι hp b).mulExact_proj_boundaryOf
    (_root_.TopCat.Hom.fiberι_apply p b e)

/-- **A surjective boundary map makes the projection of a Serre fibration injective.** If
$\pi_M(B, b) \to \pi_N(p^{-1}(b), e)$ is surjective, then $\pi_N(E, e) \to \pi_N(B, b)$ is
injective, `N` nonempty. -/
theorem TopCat.injective_map_proj_of_surjective_boundaryOf_fiberι {E B : TopCat.{u}} {p : E ⟶ B}
    (hp : TopCat.serreFibrations p) {b : B} (e : p.fiber b) {M N : Type*} [Finite N]
    [Nonempty N] (c : M ≃ Option N)
    (h : Surjective ((TopCat.isFiberSequence_fiberι hp b).boundaryOf c e)) :
    Injective (HomotopyGroup.map (N := N) p.hom (Set.mem_singleton_iff.1 e.property)) :=
  (TopCat.isFiberSequence_fiberι hp b).injective_map_proj_of_surjective_boundaryOf
    (_root_.TopCat.Hom.fiberι_apply p b e) h

/-- **An injective inclusion of the fibre makes the projection of a Serre fibration surjective
one degree up.** If $\pi_n(p^{-1}(b), e) \to \pi_n(E, e)$ is injective, then
$\pi_{n+1}(E, e) \to \pi_{n+1}(B, b)$ is surjective. -/
theorem TopCat.surjective_map_proj_of_injective_map_fiberι {E B : TopCat.{u}} {p : E ⟶ B}
    (hp : TopCat.serreFibrations p) {b : B} (e : p.fiber b) {n : ℕ}
    (h : Injective (HomotopyGroup.map (N := Fin n) (p.fiberι b).hom
      (_root_.TopCat.Hom.fiberι_apply p b e))) :
    Surjective (HomotopyGroup.map (N := Fin (n + 1)) p.hom
      (Set.mem_singleton_iff.1 e.property)) :=
  (TopCat.isFiberSequence_fiberι hp b).surjective_map_proj_of_injective_map_incl
    (_root_.TopCat.Hom.fiberι_apply p b e) h

/-- **A covering map and the inclusion of its fibre form a fibre sequence.** -/
theorem TopCat.isFiberSequence_fiberι_of_isCoveringMap {E B : TopCat.{u}} {p : E ⟶ B}
    (hp : IsCoveringMap p) (b : B) : IsFiberSequence (p.fiberι b).hom p.hom b :=
  TopCat.isFiberSequence_fiberι (_root_.IsCoveringMap.mem_serreFibrations hp) b

end TauCeti
