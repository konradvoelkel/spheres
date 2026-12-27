import AtlasOfSpheres.Theory.Motivic.GmSmashSpace
import Mathlib.Topology.ExtremallyDisconnected
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Locally constant functions on smooth schemes

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The locally constant functions `V ↦ C(V, A)` with values in a set `A` are the constant Nisnevich
sheaf. On the smooth schemes over a field they have three properties, which together say that the
classifying space of the constant sheaf of a group should be motivically fibrant (not proved here):

* they glue along elementary distinguished squares (`locallyConstantPresheaf.isPullback`);
* they do not change under `V × 𝔸¹ ⟶ V` (`isIso_map_affineLineπ`);
* for a distinguished square, *every* function on `U ×_X V` extends to `V`
  (`surjective_map_wv`). So the Mayer–Vietoris sequence of a square is short exact, the
  form in which the vanishing of `H¹_Nis` with constant coefficients is used.

The third property holds because a smooth scheme over a field is extremally disconnected: its
connected components are irreducible, so the closure of an open set is open
(`extremallyDisconnected_of_smooth`).

## Main results

* `LocallyConstant.exists_extend`: on an extremally disconnected space a locally constant function
  with finitely many values on an open subset extends to the space.
* `extremallyDisconnected_of_smooth`.
* `locallyConstantSpace A k a`: the sheaf as a local discrete motivic space, for a pointed set `A`.

## Generality

Smooth schemes of finite type over any field. The gluing holds over every base.

## References

None was read for this file; the argument is ours (V5 of `research/lean-plan.md`).
-/

universe u v

open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial Topology TauCeti
  TauCeti.AlgebraicGeometry


noncomputable section

namespace AtlasOfSpheres

/-! ## Extension of locally constant functions -/

section Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Type*}

/-- *On an extremally disconnected space a locally constant function with finitely many values on
an open subset extends to the whole space.* The closures of its fibres are open and disjoint. -/
theorem _root_.LocallyConstant.exists_extend [ExtremallyDisconnected X] [CompactSpace Y]
    [Nonempty A] {j : Y → X} (hj : IsOpenEmbedding j) (f : LocallyConstant Y A) :
    ∃ g : LocallyConstant X A, ∀ y, g (j y) = f y := by
  classical
  let F (a : A) : Set X := closure (j '' (f ⁻¹' {a}))
  have hO (a : A) : IsOpen (j '' (f ⁻¹' {a})) := hj.isOpenMap _ (f.isLocallyConstant _)
  have hF (a : A) : IsOpen (F a) := ExtremallyDisconnected.open_closure _ (hO a)
  have hd {a b : A} (hab : a ≠ b) : Disjoint (F a) (F b) := by
    refine ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen ?_ (hO a) (hO b)
    refine (Set.disjoint_image_iff hj.injective).2 (Set.disjoint_left.2 fun y ha hb ↦ hab ?_)
    exact Eq.trans (Eq.symm ha) hb
  have hu {x : X} {a b : A} (ha : x ∈ F a) (hb : x ∈ F b) : a = b := by
    by_contra hab
    exact Set.disjoint_left.1 (hd hab) ha hb
  let a₀ : A := Classical.arbitrary A
  let g (x : X) : A := if h : ∃ a, x ∈ F a then h.choose else a₀
  have hg {x : X} {a : A} (ha : x ∈ F a) : g x = a := by
    have h : ∃ a, x ∈ F a := ⟨a, ha⟩
    simp only [g, dite_eq_left h]
    exact hu h.choose_spec ha
  have hfin : (Set.range f).Finite := f.range_finite
  have hcl : IsClosed (⋃ a ∈ Set.range f, F a) := hfin.isClosed_biUnion fun a _ ↦ isClosed_closure
  have hempty {x : X} (hx : x ∉ ⋃ a ∈ Set.range f, F a) : ¬∃ a, x ∈ F a := by
    rintro ⟨a, ha⟩
    refine hx (Set.mem_biUnion ?_ ha)
    by_contra hn
    have : f ⁻¹' {a} = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦ hn ⟨y, hy⟩
    simp [F, this] at ha
  refine ⟨⟨g, (IsLocallyConstant.iff_exists_open _).2 fun x ↦ ?_⟩, fun y ↦
    hg (subset_closure ⟨y, rfl, rfl⟩)⟩
  by_cases hx : ∃ a, x ∈ F a
  · obtain ⟨a, ha⟩ := hx
    exact ⟨F a, hF a, ha, fun y hy ↦ (hg hy).trans (hg ha).symm⟩
  · refine ⟨(⋃ a ∈ Set.range f, F a)ᶜ, hcl.isOpen_compl, fun h ↦ hx ?_, fun y hy ↦ ?_⟩
    · obtain ⟨a, -, ha⟩ := Set.mem_iUnion₂.1 h
      exact ⟨a, ha⟩
    · simp only [g, dite_eq_right hx, dite_eq_right (hempty hy)]

end Topology

/-! ## Smooth schemes over a field are extremally disconnected -/

/-- *A locally noetherian scheme whose stalks are domains is extremally disconnected*: every point
has an irreducible open neighbourhood, its irreducible component. -/
theorem extremallyDisconnected_of_isDomain_stalk (X : Scheme.{u}) [IsLocallyNoetherian X]
    [∀ x : X, IsDomain (X.presheaf.stalk x)] : ExtremallyDisconnected X where
  open_closure U hU := by
    refine isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_
    let c := irreducibleComponentOf x
    have hxc : x ∈ (c : Set X) := irreducibleComponentOf_eq_iff.1 rfl
    have hco : IsOpen (c : Set X) :=
      isOpen_of_mem_irreducibleComponents_of_unique_minimalPrime_stalk (fun _ ↦ inferInstance)
        c.property
    refine ⟨c, fun y hy ↦ mem_closure_iff.2 fun O hO hyO ↦ ?_, hco, hxc⟩
    obtain ⟨z, hzc, hzU⟩ := mem_closure_iff.1 hx c hco hxc
    obtain ⟨w, -, hwO, hwU⟩ := c.property.1.2 O U hO hU ⟨y, hy, hyO⟩ ⟨z, hzc, hzU⟩
    exact ⟨w, hwO, hwU⟩

/-- *A smooth scheme over a field is extremally disconnected.* -/
theorem extremallyDisconnected_of_smooth (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] : ExtremallyDisconnected X :=
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have := isDomain_stalk_of_smooth k f
  extremallyDisconnected_of_isDomain_stalk X

/-! ## The presheaf -/

variable {S : Scheme.{u}} {A B : Type u}

/-- The continuous map of a morphism of the site. -/
abbrev SmFtSite.cont {V W : SmFtSite S} (f : V ⟶ W) : C(V.obj.left, W.obj.left) :=
  ⟨f.hom.left, f.hom.left.continuous⟩

variable (S A) in
/-- *The presheaf of locally constant functions with values in `A`* on the smooth schemes of
finite type. -/
def locallyConstantPresheaf : (SmFtSite S)ᵒᵖ ⥤ Type u where
  obj V := LocallyConstant V.unop.obj.left A
  map f := TypeCat.ofHom (LocallyConstant.comap (SmFtSite.cont f.unop))
  map_id V := by
    ext s
    rfl
  map_comp f g := by
    ext s
    rfl

namespace locallyConstantPresheaf

/-- The restriction of a function is the composite. -/
theorem map_apply {V W : (SmFtSite S)ᵒᵖ} (f : V ⟶ W) (s : LocallyConstant V.unop.obj.left A)
    (x : W.unop.obj.left) :
    (show LocallyConstant W.unop.obj.left A from (locallyConstantPresheaf S A).map f s) x =
      s (f.unop.hom.left x) := rfl

/-- *Locally constant functions glue along a distinguished square.* -/
theorem isPullback (D : SmFtSite.DistSquare S) :
    IsPullback ((locallyConstantPresheaf S A).map D.j.op) ((locallyConstantPresheaf S A).map D.p.op)
      ((locallyConstantPresheaf S A).map D.wu.op) ((locallyConstantPresheaf S A).map D.wv.op) := by
  rw [Types.isPullback_iff]
  refine ⟨by rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, D.comm],
    fun s t ⟨h₁, h₂⟩ ↦ LocallyConstant.ext fun x ↦ ?_, fun s t h ↦ ?_⟩
  · rcases D.jointly_surjective x with ⟨u, rfl⟩ | ⟨v, rfl⟩
    · exact LocallyConstant.congr_fun h₁ u
    · exact LocallyConstant.congr_fun h₂ v
  · let s' : LocallyConstant D.Q.U A := s
    let t' : LocallyConstant D.Q.V A := t
    have hst {u : D.Q.U} {v : D.Q.V} (huv : D.Q.j u = D.Q.p v) : s' u = t' v := by
      obtain ⟨w, rfl, rfl⟩ := D.exists_pullback_point huv
      exact LocallyConstant.congr_fun h w
    have hval (x : D.X.obj.left) :
        ∃ a, (∀ u, D.Q.j u = x → s' u = a) ∧ ∀ v, D.Q.p v = x → t' v = a := by
      by_cases hx : x ∈ Set.range D.Q.j
      · obtain ⟨u, rfl⟩ := hx
        exact ⟨s' u, fun u' hu ↦ congrArg s' (D.Q.j.isOpenEmbedding.injective hu),
          fun v hv ↦ (hst hv.symm).symm⟩
      · obtain ⟨v, rfl⟩ := (D.jointly_surjective x).resolve_left hx
        exact ⟨t' v, fun u hu ↦ absurd ⟨u, hu⟩ hx,
          fun v' hv ↦ congrArg t' (D.p_injective_off hv (by rwa [hv]))⟩
    choose g hg₁ hg₂ using hval
    refine ⟨(⟨g, fun Z ↦ D.isOpen_of_preimage ?_ ?_⟩ : LocallyConstant D.X.obj.left A),
      LocallyConstant.ext fun u ↦ (hg₁ _ u rfl).symm,
      LocallyConstant.ext fun v ↦ (hg₂ _ v rfl).symm⟩
    · convert s'.isLocallyConstant Z using 1
      ext u
      exact iff_of_eq (congrArg (· ∈ Z) (hg₁ _ u rfl).symm)
    · convert t'.isLocallyConstant Z using 1
      ext v
      exact iff_of_eq (congrArg (· ∈ Z) (hg₂ _ v rfl).symm)

section Field

variable {k : Type u} [Field k]

local notation "𝒮" => Spec (CommRingCat.of k)

/-- *Locally constant functions are `𝔸¹`-invariant.* -/
theorem isIso_map_affineLineπ (U : SmFtSite 𝒮) :
    IsIso ((locallyConstantPresheaf 𝒮 A).map U.affineLineπ.op) := by
  rw [isIso_iff_bijective]
  refine ⟨fun s t h ↦ ?_, fun s ↦ ⟨(locallyConstantPresheaf 𝒮 A).map U.affineLineZero.op s, ?_⟩⟩
  · have := congrArg ((locallyConstantPresheaf 𝒮 A).map U.affineLineZero.op) h
    simpa only [← Functor.map_comp_apply, ← op_comp, U.affineLineZero_π, op_id,
      Functor.map_id_apply] using this
  · refine LocallyConstant.ext fun x ↦ ?_
    let s' : LocallyConstant U.affineLine.obj.left A := s
    have hZ : IsClopen (s' ⁻¹' {s' x}) := s'.isLocallyConstant.isClopen_fiber _
    have h := preimage_zero_clopen (X := U.obj.left) PUnit.{u + 1} hZ
    exact (Set.ext_iff.1 h x).2 rfl

/-- *For a distinguished square every locally constant function on `U ×_X V` extends to `V`*, over
a field. -/
theorem surjective_map_wv [Nonempty A] (D : SmFtSite.DistSquare 𝒮) :
    Function.Surjective ((locallyConstantPresheaf 𝒮 A).map D.wv.op) := by
  intro s
  have := extremallyDisconnected_of_smooth k D.V.str
  have hj : IsOpenEmbedding D.wv.hom.left := (pullback.snd D.Q.j D.Q.p).isOpenEmbedding
  obtain ⟨g, hg⟩ := LocallyConstant.exists_extend hj s
  exact ⟨g, LocallyConstant.ext hg⟩

end Field

end locallyConstantPresheaf

/-! ## The discrete motivic space -/

variable {k : Type u} [Field k]

local notation "𝒮" => Spec (CommRingCat.of k)

variable (A k) in
/-- The constant sheaf as a simplicial presheaf, constant in the simplicial direction. -/
abbrev locallyConstantSPsh : SPsh 𝒮 :=
  locallyConstantPresheaf 𝒮 A ⋙ Functor.const SimplexCategoryᵒᵖ

variable (A k) in
/-- The base point: the constant functions. -/
def locallyConstantBasePoint (a : A) : (locallyConstantSPsh A k).BasePoint where
  pt V := LocallyConstant.const V.unop.obj.left a
  map_pt _ := rfl

variable (A k) in
/-- *The constant sheaf of a pointed set*, as a pointed space on the smooth `k`-schemes of finite
type: `V ↦ C(V, A)`. -/
def locallyConstantSpace (a : A) : MotSpaceFtOn 𝒮 := (locallyConstantBasePoint A k a).toPointed

/-- *The constant sheaf of a pointed set is a local discrete space*, so it is motivically fibrant
and has no homotopy in positive degrees. -/
instance isLocalDiscrete_locallyConstantSpace (a : A) :
    (locallyConstantSpace A k a).IsLocalDiscrete where
  out :=
    { discrete := fun V ↦ inferInstanceAs (IsDiscreteSSet
        ((Functor.const SimplexCategoryᵒᵖ).obj ((locallyConstantPresheaf 𝒮 A).obj V)))
      empty := fun V hV ↦ by
        have : Unique ((locallyConstantPresheaf 𝒮 A).obj (op V)) :=
          { default := LocallyConstant.const V.obj.left a
            uniq := fun s ↦ LocallyConstant.ext fun x ↦ hV.elim x }
        exact ⟨((Types.isTerminalEquivUnique _).symm this).isTerminalObj
          (Functor.const SimplexCategoryᵒᵖ)⟩
      square := fun D ↦ isPullback_const (locallyConstantPresheaf.isPullback D)
      affineLine := fun U ↦
        have := locallyConstantPresheaf.isIso_map_affineLineπ (A := A) U
        inferInstanceAs (IsIso ((Functor.const SimplexCategoryᵒᵖ).map
          ((locallyConstantPresheaf 𝒮 A).map U.affineLineπ.op))) }

end AtlasOfSpheres

end
