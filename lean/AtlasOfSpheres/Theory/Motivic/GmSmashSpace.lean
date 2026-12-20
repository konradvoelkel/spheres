import AtlasOfSpheres.Theory.Motivic.GmSmashAffineLine
import AtlasOfSpheres.Theory.Motivic.MotivicDiscreteLoops

/-!
# The local model `Q_q` as a local discrete motivic space

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The presheaf of sets `gmSmashModel k q` (`GmSmashModel.lean`), constant in the simplicial direction
and pointed by `gmSmashModel.point`, is a pointed space `gmSmashSpace k q` on smooth `k`-schemes of
finite type. It is local and discrete (`MotSpaceFtOn.IsLocalDiscrete`, the criterion of
Morel–Voevodsky §3.1, Proposition 1.4) by the four facts proved before:

* its values are discrete (constant simplicial sets);
* it is a point on the empty scheme (`gmSmashModel.isTerminal_of_isEmpty`);
* it sends elementary distinguished squares to pullback squares (`gmSmashModel.isPullback`);
* it is `𝔸¹`-invariant (`isIso_gmSmashModel_map_affineLineπ`).

So `Q_q` is motivically fibrant, and its homotopy sheaves in positive simplicial degree vanish
(`gmSmashSpace_subsingleton_motivicPiPresheaf`, from `MotivicDiscreteLoops.lean`): the presheaf of
groups behind `π_{n+1+w,w}(Q_q)` is trivial for all `n, w`. V4, step 3.

## Not here

The values `π_{w,w}(Q_q)`, which need the `𝔾ₘ`-loops of `Q_q` (sections over `𝔾ₘ × V` that are the
base point on the unit section) and a version of `MotSpaceFtOn.VertexIso` for presheaves of pointed
sets; and the comparison of `Q_q` with `𝔾ₘ^{∧q}` in the homotopy category (V4.3), which uses the
Nisnevich local isomorphism of `GmSmashLocalIso.lean`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial

noncomputable section

namespace AtlasOfSpheres

variable (k : Type u) [Field k] (q : ℕ)

local notation "𝒮" => Spec (CommRingCat.of k)

/-- `Q_q` as a simplicial presheaf, constant in the simplicial direction. -/
abbrev gmSmashModelSPsh : SPsh 𝒮 := gmSmashModel k q ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The base point of `Q_q`: the section that is nowhere live. -/
def gmSmashModelBasePoint : (gmSmashModelSPsh k q).BasePoint where
  pt V := gmSmashModel.point V
  map_pt f := gmSmashModel.map_point f

/-- **The local model `Q_q` of `𝔾ₘ^{∧q}`, as a pointed space** on smooth `k`-schemes of finite
type. -/
abbrev gmSmashSpace : MotSpaceFtOn 𝒮 := (gmSmashModelBasePoint k q).toPointed

/-- **`Q_q` is a local discrete space**: discrete values, a point on the empty scheme, pullbacks
for distinguished squares, and `𝔸¹`-invariance. -/
instance isLocalDiscrete_gmSmashSpace : (gmSmashSpace k q).IsLocalDiscrete where
  out :=
    { discrete := fun V ↦ inferInstanceAs (IsDiscreteSSet
        ((Functor.const SimplexCategoryᵒᵖ).obj ((gmSmashModel k q).obj V)))
      empty := fun V hV ↦ (gmSmashModel.isTerminal_of_isEmpty V hV).map fun t ↦
        t.isTerminalObj (Functor.const SimplexCategoryᵒᵖ)
      square := fun D ↦ isPullback_const (gmSmashModel.isPullback D)
      affineLine := fun U ↦
        have := isIso_gmSmashModel_map_affineLineπ (k := k) (q := q) U
        inferInstanceAs (IsIso ((Functor.const SimplexCategoryᵒᵖ).map
          ((gmSmashModel k q).map U.affineLineπ.op))) }

/-- `Q_q` is motivically fibrant. -/
theorem isFibrant_gmSmashSpace : (gmSmashSpace k q).IsFibrant := inferInstance

/-- **The homotopy groups of `Q_q` in positive simplicial degree vanish**: the presheaf of groups
behind `π_{n+1+w,w}(Q_q)` is trivial. -/
theorem gmSmashSpace_subsingleton_motivicPiPresheaf (n w : ℕ) (V : (SmFtSite 𝒮)ᵒᵖ) :
    Subsingleton ((motivicPiPresheaf (gmSmashSpace k q) n w).obj V) :=
  MotSpaceFtOn.subsingleton_motivicPiPresheaf _ n w V

end AtlasOfSpheres

end
