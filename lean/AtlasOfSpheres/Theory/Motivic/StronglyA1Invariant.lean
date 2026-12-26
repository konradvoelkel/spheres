import AtlasOfSpheres.ForMathlib.CategoryTheory.Sites.NonabelianCohomology.H1Site
import AtlasOfSpheres.Theory.Motivic.MotivicHomotopySet
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup

/-!
# Strongly `𝔸¹`-invariant sheaves of groups, and the free one on a pointed sheaf of sets

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Morel calls a Nisnevich sheaf of groups $`G` on the smooth schemes over a field _strongly
$`\mathbb{A}^1`-invariant_ if for every smooth $`X` the projection $`X \times \mathbb{A}^1 \to X`
induces bijections $`H^i_{Nis}(X; G) \to H^i_{Nis}(X \times \mathbb{A}^1; G)` for $`i = 0` and
$`i = 1`. For a pointed sheaf of sets $`P` he shows that $`\pi_1^{\mathbb{A}^1}(\Sigma P)`, with the
canonical map $`\theta_P \colon P \to \pi_1^{\mathbb{A}^1}(\Sigma P)`, is the _free strongly
$`\mathbb{A}^1`-invariant sheaf of groups on $`P`_: every pointed map from $`P` to a strongly
$`\mathbb{A}^1`-invariant sheaf of groups $`G` factors through $`\theta_P` by exactly one
homomorphism.

This file has the two notions and no more. $`H^1` is the set `PresheafOfGroups.H1At` of Čech
cocycles on covering sieves (`ForMathlib/CategoryTheory/Sites/NonabelianCohomology/H1Site.lean`).
The free sheaf of groups is given by its universal property, as a structure
(`FreeStronglyA1Invariant`), so a statement about it is a statement about every sheaf of groups
with that property.

## Main definitions

* `IsStronglyA1Invariant G`: Morel's definition.
* `FreeStronglyA1Invariant P p`: a free strongly `𝔸¹`-invariant sheaf of groups on the sheaf of
  sets `P` with the base point `p`.

## Main results

* `isStronglyA1Invariant_of_subsingleton`: the trivial sheaf of groups is strongly
  `𝔸¹`-invariant.
* `FreeStronglyA1Invariant.exists_iso`: *two free strongly `𝔸¹`-invariant sheaves of groups on
  the same pointed sheaf are isomorphic*, by an isomorphism under it.

## What is not proved

* That a free strongly `𝔸¹`-invariant sheaf of groups exists. Morel's proof needs that
  $`\pi_1^{\mathbb{A}^1}` of a pointed space is strongly `𝔸¹`-invariant, which is one of the main
  theorems of his book. No statement here assumes it.
* That `IsStronglyA1Invariant` is invariant under isomorphisms of sheaves of groups (it is; the
  proof needs the functoriality of `H1At` in the presheaf of groups, which is not written).
* That `H1At` of a sheaf of groups is the set of isomorphism classes of its torsors. TauCeti has
  torsors and their classes (`CategoryTheory.Sheaf.NonabelianH1`, with the restriction along a map
  and the map of a homomorphism of sheaves of groups); with them as the definition of $`H^1` the
  invariance under isomorphisms would come with the library. The definition here uses the Čech
  set, and the two are not compared.
* Morel's Remark 8(2): $`G` is strongly `𝔸¹`-invariant if and only if its classifying space is
  `𝔸¹`-local.

## Generality

The definitions make sense over any base scheme `S`, and are stated so; Morel works over a field,
and the atlas uses the free sheaf of groups on `𝔾ₘ` over a perfect field. The smooth schemes `X`
of the definition are the quasi-compact separated ones (`SmFtSite S`, the site of Morel and
Voevodsky), on which `X × 𝔸¹` is defined; the sheaves and their cohomology live on all smooth
`S`-schemes. A base point of a sheaf of sets is a section over `S`, the terminal object. The next
instance would be the free sheaf of groups on `𝔾ₘ^{∧ n}` (Morel's $`\mathbf{F}^{\mathbb{A}^1}(n)`),
which needs the smash product of pointed sheaves of sets.

## References

* F. Morel, _`𝔸¹`-algebraic topology over a field_, the author's manuscript (the numbering of the
  Springer edition differs): Definition 7 and Remark 8 of the introduction (p. 8, strongly
  `𝔸¹`-invariant), Lemma 6.23 and the paragraph after it (p. 219, the universal property and the
  name $`\mathbf{F}^{\mathbb{A}^1}(P)`). Read in the text layer of the manuscript.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-- Nisnevich sheaves of groups on the smooth `S`-schemes, written additively though not
necessarily commutative. -/
abbrev GrpSheafOn (S : Scheme.{u}) : Type (u + 1) :=
  Sheaf (smNisnevichTopology S) AddGrpCat.{u}

/-- Nisnevich sheaves of sets on the smooth `S`-schemes. -/
abbrev SetSheafOn (S : Scheme.{u}) : Type (u + 1) :=
  Sheaf (smNisnevichTopology S) (Type u)

/-- The underlying sheaf of sets of a sheaf of groups, as a functor: `grpSheafToSet` on objects. -/
def grpSheafToSetFunctor (S : Scheme.{u}) : GrpSheafOn S ⥤ SetSheafOn S where
  obj := grpSheafToSet
  map ψ := ObjectProperty.homMk (Functor.whiskerRight ψ.hom (forget AddGrpCat.{u}))

/-- The presheaf of groups of a sheaf of groups, written multiplicatively: the form in which
mathlib has the cocycles of a presheaf of groups. -/
def GrpSheafOn.toPresheafOfGroups (G : GrpSheafOn S) : (SmSite S)ᵒᵖ ⥤ GrpCat.{u} :=
  G.obj ⋙ AddGrpCat.toGrp

/-- The first Nisnevich cohomology $`H^1_{Nis}(X; G)` of a sheaf of groups at a smooth
`S`-scheme: Čech cocycles on covering sieves of `X`, up to being cohomologous on a smaller
covering sieve. -/
abbrev nisnevichH1 (G : GrpSheafOn S) (X : SmSite S) : Type (u + 1) :=
  PresheafOfGroups.H1At (smNisnevichTopology S) G.toPresheafOfGroups X

/-- *A strongly $`\mathbb{A}^1`-invariant sheaf of groups* (Morel): for every smooth `S`-scheme
$`X` the projection $`X \times \mathbb{A}^1 \to X` induces a bijection on the sections of $`G` and
on $`H^1_{Nis}(-; G)`.

`X` runs through the quasi-compact separated smooth `S`-schemes, on which `X × 𝔸¹` is
`SmFtSite.affineLine`; the sections and the cohomology are those of `G` on all smooth
`S`-schemes. -/
structure IsStronglyA1Invariant (G : GrpSheafOn S) : Prop where
  /-- $`G(X) \to G(X \times \mathbb{A}^1)` is bijective. -/
  bijective_map (X : SmFtSite S) :
    Function.Bijective (G.obj.map ((SmFtSite.toSm S).map X.affineLineπ).op).hom
  /-- $`H^1_{Nis}(X; G) \to H^1_{Nis}(X \times \mathbb{A}^1; G)` is bijective. -/
  bijective_pullback (X : SmFtSite S) :
    Function.Bijective (PresheafOfGroups.H1At.pullback (J := smNisnevichTopology S)
      (G := G.toPresheafOfGroups) ((SmFtSite.toSm S).map X.affineLineπ))

/-- *The trivial sheaf of groups is strongly $`\mathbb{A}^1`-invariant*: its sections and its
first cohomology are points (`PresheafOfGroups.H1At.subsingleton`). -/
theorem isStronglyA1Invariant_of_subsingleton (G : GrpSheafOn S)
    [∀ X : (SmSite S)ᵒᵖ, Subsingleton (G.obj.obj X)] : IsStronglyA1Invariant G where
  bijective_map _ := Function.bijective_of_subsingleton' _
  bijective_pullback X := by
    have : ∀ T : (SmSite S)ᵒᵖ, Subsingleton (G.toPresheafOfGroups.obj T) := fun T ↦
      inferInstanceAs (Subsingleton (Multiplicative (G.obj.obj T)))
    have := PresheafOfGroups.H1At.subsingleton (smNisnevichTopology S) G.toPresheafOfGroups
    have : Nonempty (nisnevichH1 G ((SmFtSite.toSm S).obj X)) := ⟨1⟩
    exact Function.bijective_of_subsingleton' _

/-- *A free strongly $`\mathbb{A}^1`-invariant sheaf of groups on a pointed sheaf of sets*
$`(P, p)`: a strongly $`\mathbb{A}^1`-invariant sheaf of groups `obj` with a pointed map
`unit : P ⟶ obj` such that every pointed map from $`P` to a strongly $`\mathbb{A}^1`-invariant
sheaf of groups $`G` is `unit` followed by exactly one homomorphism `obj ⟶ G`.

The base point `p` is a section of `P` over `S`; a map is pointed if it sends `p` to the zero of
the group of sections over `S`, and then it sends the restriction of `p` to any `X` to zero.
Morel's $`\mathbf{F}^{\mathbb{A}^1}(P)` is such a sheaf of groups, namely
$`\pi_1^{\mathbb{A}^1}(\Sigma P)` (his Lemma 6.23); that is not proved here, and neither is that
one exists. Any two are isomorphic (`FreeStronglyA1Invariant.exists_iso`). -/
structure FreeStronglyA1Invariant (P : SetSheafOn S) (p : P.obj.obj (op (smBase S))) where
  /-- The sheaf of groups. -/
  obj : GrpSheafOn S
  /-- The map from the generators. -/
  unit : P ⟶ (grpSheafToSetFunctor S).obj obj
  /-- The map from the generators is pointed. -/
  unit_base : unit.hom.app (op (smBase S)) p = (0 : obj.obj.obj (op (smBase S)))
  /-- The sheaf of groups is strongly $`\mathbb{A}^1`-invariant. -/
  isStronglyA1Invariant : IsStronglyA1Invariant obj
  /-- Every pointed map to a strongly $`\mathbb{A}^1`-invariant sheaf of groups is `unit` followed
  by exactly one homomorphism. -/
  existsUnique_lift (G : GrpSheafOn S) (_ : IsStronglyA1Invariant G)
    (φ : P ⟶ (grpSheafToSetFunctor S).obj G)
    (_ : φ.hom.app (op (smBase S)) p = (0 : G.obj.obj (op (smBase S)))) :
    ∃! ψ : obj ⟶ G, unit ≫ (grpSheafToSetFunctor S).map ψ = φ

namespace FreeStronglyA1Invariant

variable {P : SetSheafOn S} {p : P.obj.obj (op (smBase S))}

/-- The homomorphism from one free strongly $`\mathbb{A}^1`-invariant sheaf of groups on $`(P, p)`
to another that is compatible with the maps from $`P`. -/
def comparison (F F' : FreeStronglyA1Invariant P p) : F.obj ⟶ F'.obj :=
  (F.existsUnique_lift F'.obj F'.isStronglyA1Invariant F'.unit F'.unit_base).exists.choose

/-- The comparison homomorphism is compatible with the maps from the generators. -/
lemma unit_comparison (F F' : FreeStronglyA1Invariant P p) :
    F.unit ≫ (grpSheafToSetFunctor S).map (F.comparison F') = F'.unit :=
  (F.existsUnique_lift F'.obj F'.isStronglyA1Invariant F'.unit F'.unit_base).exists.choose_spec

/-- A homomorphism out of a free strongly $`\mathbb{A}^1`-invariant sheaf of groups is determined
by its values on the generators. -/
lemma hom_ext (F : FreeStronglyA1Invariant P p) {G : GrpSheafOn S} (hG : IsStronglyA1Invariant G)
    {ψ ψ' : F.obj ⟶ G}
    (h : F.unit ≫ (grpSheafToSetFunctor S).map ψ = F.unit ≫ (grpSheafToSetFunctor S).map ψ') :
    ψ = ψ' := by
  have h0 : (F.unit ≫ (grpSheafToSetFunctor S).map ψ').hom.app (op (smBase S)) p =
      (0 : G.obj.obj (op (smBase S))) := by
    change (ψ'.hom.app (op (smBase S))).hom (F.unit.hom.app (op (smBase S)) p) = 0
    rw [F.unit_base, map_zero]
  exact (F.existsUnique_lift G hG _ h0).unique h rfl

/-- The comparison homomorphisms of two free sheaves of groups are inverse to each other. -/
lemma comparison_comp (F F' : FreeStronglyA1Invariant P p) :
    F.comparison F' ≫ F'.comparison F = 𝟙 F.obj :=
  F.hom_ext F.isStronglyA1Invariant <| by
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, unit_comparison, unit_comparison,
      CategoryTheory.Functor.map_id, Category.comp_id]

/-- *Two free strongly $`\mathbb{A}^1`-invariant sheaves of groups on the same pointed sheaf of
sets are isomorphic*, by an isomorphism that is compatible with the maps from the sheaf of sets.

Proof: the universal property of each gives a homomorphism to the other (`comparison`), and the
two composites are the identity because a homomorphism out of a free one is determined on the
generators (`hom_ext`). -/
theorem exists_iso (F F' : FreeStronglyA1Invariant P p) :
    ∃ e : F.obj ≅ F'.obj, F.unit ≫ (grpSheafToSetFunctor S).map e.hom = F'.unit :=
  ⟨⟨F.comparison F', F'.comparison F, F.comparison_comp F', F'.comparison_comp F⟩,
    F.unit_comparison F'⟩

end FreeStronglyA1Invariant

end AtlasOfSpheres
