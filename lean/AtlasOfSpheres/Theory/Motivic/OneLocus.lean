import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-!
# The locus where a function is locally `1`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For a global function `g` on a scheme `X`, `oneLocus g` is the set of points where the germ of `g`
is `1`, that is, where `g` is `1` on a neighbourhood. It is open (`isOpen_oneLocus`), contains the
preimage of the locus of `g` under a morphism (`preimage_oneLocus_subset`), and the loci of `a` and
`b` meet inside that of `a * b` (`oneLocus_inter_subset_mul`).

*When the stalks are domains* and `X` is locally noetherian, the locus is also closed
(`isClosed_oneLocus`): its points are those of the irreducible components on which `g` is `1`.
The irreducible components are then open (TauCeti), and a function on a reduced scheme that is `1`
on a nonempty open subset of an irreducible open set is `1` on all of it. This holds for every
scheme smooth over a field (`isClopen_oneLocus_of_smooth`), whose stalks are regular local rings
(TauCeti).

This is the first piece of the local model of `𝔾ₘ^{∧q}` (V4, step 1): over `U`, a section is a
clopen part `Z` of `U` with a tuple of units none of which is locally `1` on `Z`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TauCeti TauCeti.AlgebraicGeometry

noncomputable section

namespace AtlasOfSpheres

variable {X Y : Scheme.{u}}

/-- *The locus where `g` is locally `1`*: the points where its germ is `1`. -/
def oneLocus (g : Γ(X, ⊤)) : Set X := {x | X.presheaf.germ ⊤ x trivial g = 1}

/-- A point is in the locus of `g` when the germ of `g` there is `1`. -/
lemma mem_oneLocus {g : Γ(X, ⊤)} {x : X} :
    x ∈ oneLocus g ↔ X.presheaf.germ ⊤ x trivial g = 1 := Iff.rfl

/-- The function `1` is `1` everywhere. -/
@[simp]
lemma oneLocus_one : oneLocus (1 : Γ(X, ⊤)) = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ map_one _

/-- The loci of `a` and `b` meet inside the locus of `a * b`. -/
lemma oneLocus_inter_subset_mul (a b : Γ(X, ⊤)) : oneLocus a ∩ oneLocus b ⊆ oneLocus (a * b) :=
  fun x ⟨ha, hb⟩ ↦ by
    rw [mem_oneLocus, map_mul, ha, hb, one_mul]

/-- *The locus is open.* -/
lemma isOpen_oneLocus (g : Γ(X, ⊤)) : IsOpen (oneLocus g) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have h : X.presheaf.germ ⊤ x trivial g = X.presheaf.germ ⊤ x trivial 1 :=
    hx.trans (map_one _).symm
  obtain ⟨W, hxW, i₁, i₂, e⟩ := X.presheaf.germ_eq x trivial trivial g 1 h
  refine ⟨W, fun y hy ↦ ?_, W.isOpen, hxW⟩
  rw [mem_oneLocus, ← X.presheaf.germ_res_apply i₁ y hy, e, X.presheaf.germ_res_apply, map_one]

/-- *Pulling back*: where `g` is locally `1`, so is its pullback. -/
lemma preimage_oneLocus_subset (f : Y ⟶ X) (g : Γ(X, ⊤)) :
    f ⁻¹' oneLocus g ⊆ oneLocus (f.appTop g) := fun y hy ↦ by
  have := Scheme.Hom.germ_stalkMap_apply f ⊤ y trivial g
  have hy' : X.presheaf.germ ⊤ (f y) trivial g = 1 := hy
  rw [hy', map_one] at this
  exact this.symm

/-- *With domain stalks, the locus is closed*: on the irreducible component of a point outside it,
`g` is nowhere locally `1`. -/
theorem isClosed_oneLocus [IsLocallyNoetherian X] [∀ x : X, IsDomain (X.presheaf.stalk x)]
    (g : Γ(X, ⊤)) : IsClosed (oneLocus g) := by
  have : IsReduced X := isReduced_of_isReduced_stalk _
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  let c := irreducibleComponentOf x
  have hxc : x ∈ (c : Set X) := irreducibleComponentOf_eq_iff.1 rfl
  have hco : IsOpen (c : Set X) :=
    isOpen_of_mem_irreducibleComponents_of_unique_minimalPrime_stalk (fun _ ↦ inferInstance)
      c.property
  refine ⟨c, fun y hyc hy ↦ hx ?_, hco, hxc⟩
  let U : X.Opens := ⟨c, hco⟩
  let s : Γ(X, U) := X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op (g - 1)
  have hs : X.basicOpen s = ⊥ := by
    rw [Scheme.basicOpen_res]
    refine eq_bot_iff.2 fun z ⟨hzc, hzb⟩ ↦ ?_
    by_contra
    obtain ⟨w, hwc, hwb, hwo⟩ := c.property.1.2 _ _ (X.basicOpen (g - 1)).isOpen (isOpen_oneLocus g)
      ⟨z, hzc, hzb⟩ ⟨y, hyc, hy⟩
    rw [SetLike.mem_coe, Scheme.mem_basicOpen _ _ _ trivial, map_sub, map_one] at hwb
    rw [mem_oneLocus] at hwo
    rw [hwo, sub_self] at hwb
    exact not_isUnit_zero hwb
  have h0 := congrArg (X.presheaf.germ U x hxc) (eq_zero_of_basicOpen_eq_bot s hs)
  rw [X.presheaf.germ_res_apply, map_zero, map_sub, map_one, sub_eq_zero] at h0
  exact h0

/-- On a scheme smooth over a field the stalks are domains (regular local rings). -/
lemma isDomain_stalk_of_smooth (k : Type u) [Field k] (f : X ⟶ Spec (.of k)) [Smooth f] (x : X) :
    IsDomain (X.presheaf.stalk x) :=
  have : ∀ y : Spec (.of k), IsRegularLocalRing ((Spec (.of k)).presheaf.stalk y) :=
    fun _ ↦ inferInstance
  have := isRegularLocalRing_stalk_of_smooth f x
  IsRegularLocalRing.isDomain

/-- *On a scheme smooth over a field the locus is clopen.* -/
theorem isClopen_oneLocus_of_smooth (k : Type u) [Field k] (f : X ⟶ Spec (.of k)) [Smooth f]
    (g : Γ(X, ⊤)) : IsClopen (oneLocus g) :=
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have := isDomain_stalk_of_smooth k f
  ⟨isClosed_oneLocus g, isOpen_oneLocus g⟩

end AtlasOfSpheres

end
