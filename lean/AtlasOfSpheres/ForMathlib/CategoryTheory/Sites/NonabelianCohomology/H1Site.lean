/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import Mathlib.CategoryTheory.Sites.NonabelianCohomology.H1
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The first cohomology of a presheaf of groups at an object of a site

Mathlib has the Čech cocycles of a presheaf of groups `G` on a family of objects
(`PresheafOfGroups.OneCocycle`, `PresheafOfGroups.H1`), and leaves the colimit over the coverings
as a TODO. This file takes that colimit at an object `X` of a site `(C, J)`:

* the coverings of `X` are the covering sieves `S ∈ J X`;
* a cocycle on `S` is a `OneCocycle` of the restriction of `G` to `Over X` on the family of all
  arrows of `S` (`PresheafOfGroups.sieveFamily`). For two arrows `f₁ : Y₁ ⟶ X` and `f₂ : Y₂ ⟶ X` of
  `S` it gives an element of `G(T)` for every `T` with maps to `Y₁` and `Y₂` over `X`; if the
  fibre product exists, this is an element of `G(Y₁ ×_X Y₂)`;
* `PresheafOfGroups.H1At J G X` is the set of pairs of a covering sieve and a cocycle on it, two
  pairs being identified if the cocycles are cohomologous on a covering sieve contained in both.

For a sheaf of groups `G` this is the set $`H^1(X; G)` of isomorphism classes of `G`-torsors over
`X` (for $`H^1` Čech cohomology computes cohomology on every site). That comparison is not
formalized. Mathlib has no torsors under a sheaf of groups. TauCeti has them
(`CategoryTheory.Sheaf.Torsor G`, with the pointed set `CategoryTheory.Sheaf.NonabelianH1 G` of
their isomorphism classes, the restriction `Torsor.overMapPullback` along a map of the site and the
map `NonabelianH1.map` of a homomorphism of sheaves of groups), so for a sheaf of groups
$`H^1(X; G)` can also be defined without cocycles, as `NonabelianH1` of the restriction of `G` to
`Over X`. This file does not use TauCeti and does not compare the two.

## Main definitions

* `PresheafOfGroups.OneCocycle.restrictSieve`, `PresheafOfGroups.OneCocycle.pullbackSieve`: a
  cocycle on a sieve restricts to a smaller sieve and pulls back along a map `X' ⟶ X`.
* `PresheafOfGroups.H1At J G X`: the first cohomology at `X`, a pointed set.
* `PresheafOfGroups.H1At.pullback`: the map `H1At J G X → H1At J G X'` of a map `X' ⟶ X`.

## Main results

* `PresheafOfGroups.LocalCocycle.equivalence_rel`: the identification is an equivalence relation.
* `PresheafOfGroups.H1At.subsingleton`: if all the groups `G(T)` are trivial, `H1At J G X` is a
  point.

## Generality

Any category with a Grothendieck topology and any presheaf of groups; nothing is used of the
topology but that covering sieves are stable under pullback and finite intersection. That
`H1At.pullback` is compatible with identities and composition is not proved (the two sides are
cocycles on families that are equal only up to `Over.map (𝟙 X)`), so `H1At J G` is not yet a
functor.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C]

namespace PresheafOfGroups

variable (G : Cᵒᵖ ⥤ GrpCat.{w})

/-- The restriction of a presheaf of groups to the objects over `X`. -/
abbrev over (X : C) : (Over X)ᵒᵖ ⥤ GrpCat.{w} := (Over.forget X).op ⋙ G

variable {X X' : C}

/-- The family of all arrows of a sieve on `X`, as objects over `X`. -/
abbrev sieveFamily (S : Sieve X) : {f : Over X // S.arrows f.hom} → Over X := Subtype.val

variable {G}

namespace ZeroCochain

/-- The restriction of a zero cochain on a sieve to a smaller sieve. -/
def restrictSieve {S S' : Sieve X} (α : ZeroCochain (over G X) (sieveFamily S)) (h : S' ≤ S) :
    ZeroCochain (over G X) (sieveFamily S') :=
  fun i ↦ α ⟨i.val, h _ i.property⟩

/-- The pullback of a zero cochain on a sieve along a map to `X`. -/
def pullbackSieve {S : Sieve X} (α : ZeroCochain (over G X) (sieveFamily S)) (f : X' ⟶ X) :
    ZeroCochain (over G X') (sieveFamily (S.pullback f)) :=
  fun i ↦ α ⟨(Over.map f).obj i.val, i.property⟩

end ZeroCochain

namespace OneCocycle

/-- The restriction of a cocycle on a sieve to a smaller sieve. -/
def restrictSieve {S S' : Sieve X} (γ : OneCocycle (over G X) (sieveFamily S)) (h : S' ≤ S) :
    OneCocycle (over G X) (sieveFamily S') where
  ev i j _ a b := γ.ev ⟨i.val, h _ i.property⟩ ⟨j.val, h _ j.property⟩ a b
  ev_precomp i j _ _ φ a b :=
    γ.ev_precomp ⟨i.val, h _ i.property⟩ ⟨j.val, h _ j.property⟩ φ a b
  ev_trans i j l _ a b c :=
    γ.ev_trans ⟨i.val, h _ i.property⟩ ⟨j.val, h _ j.property⟩ ⟨l.val, h _ l.property⟩ a b c

/-- The pullback of a cocycle on a sieve along a map `f : X' ⟶ X`: a cocycle on the pulled back
sieve, with the same values. -/
def pullbackSieve {S : Sieve X} (γ : OneCocycle (over G X) (sieveFamily S)) (f : X' ⟶ X) :
    OneCocycle (over G X') (sieveFamily (S.pullback f)) where
  ev i j _ a b := γ.ev ⟨(Over.map f).obj i.val, i.property⟩ ⟨(Over.map f).obj j.val, j.property⟩
    ((Over.map f).map a) ((Over.map f).map b)
  ev_precomp i j _ _ φ a b := by
    rw [Functor.map_comp, Functor.map_comp]
    exact γ.ev_precomp ⟨(Over.map f).obj i.val, i.property⟩ ⟨(Over.map f).obj j.val, j.property⟩
      ((Over.map f).map φ) _ _
  ev_trans i j l _ a b c :=
    γ.ev_trans ⟨(Over.map f).obj i.val, i.property⟩ ⟨(Over.map f).obj j.val, j.property⟩
      ⟨(Over.map f).obj l.val, l.property⟩ ((Over.map f).map a) ((Over.map f).map b)
      ((Over.map f).map c)

/-- Cohomologous cocycles restrict to cohomologous cocycles. -/
lemma IsCohomologous.restrictSieve {S S' : Sieve X}
    {γ₁ γ₂ : OneCocycle (over G X) (sieveFamily S)} (hγ : γ₁.IsCohomologous γ₂) (h : S' ≤ S) :
    (γ₁.restrictSieve h).IsCohomologous (γ₂.restrictSieve h) := by
  obtain ⟨α, hα⟩ := hγ
  exact ⟨α.restrictSieve h, fun i j _ a b ↦ hα ⟨i.val, h _ i.property⟩ ⟨j.val, h _ j.property⟩ a b⟩

/-- Cohomologous cocycles pull back to cohomologous cocycles. -/
lemma IsCohomologous.pullbackSieve {S : Sieve X}
    {γ₁ γ₂ : OneCocycle (over G X) (sieveFamily S)} (hγ : γ₁.IsCohomologous γ₂) (f : X' ⟶ X) :
    (γ₁.pullbackSieve f).IsCohomologous (γ₂.pullbackSieve f) := by
  obtain ⟨α, hα⟩ := hγ
  exact ⟨α.pullbackSieve f, fun i j _ a b ↦
    hα ⟨(Over.map f).obj i.val, i.property⟩ ⟨(Over.map f).obj j.val, j.property⟩
      ((Over.map f).map a) ((Over.map f).map b)⟩

end OneCocycle

/-- A cocycle of `G` on some covering sieve of `X`. -/
structure LocalCocycle (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{w}) (X : C) where
  /-- The covering sieve. -/
  sieve : Sieve X
  /-- The sieve is covering. -/
  mem : sieve ∈ J X
  /-- The cocycle on the arrows of the sieve. -/
  cocycle : OneCocycle (over G X) (sieveFamily sieve)

variable {J : GrothendieckTopology C}

namespace LocalCocycle

/-- Two local cocycles are identified if they are cohomologous on a covering sieve contained in
the sieves of both. -/
def Rel (c c' : LocalCocycle J G X) : Prop :=
  ∃ (S : Sieve X) (_ : S ∈ J X) (h : S ≤ c.sieve) (h' : S ≤ c'.sieve),
    (c.cocycle.restrictSieve h).IsCohomologous (c'.cocycle.restrictSieve h')

/-- Being cohomologous on a smaller covering sieve is an equivalence relation: for the
transitivity, intersect the two sieves. -/
lemma equivalence_rel (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{w}) (X : C) :
    _root_.Equivalence (Rel (J := J) (G := G) (X := X)) where
  refl c := ⟨c.sieve, c.mem, le_rfl, le_rfl, (OneCocycle.equivalence_isCohomologous _ _).refl _⟩
  symm := by
    rintro c c' ⟨S, hS, h, h', hc⟩
    exact ⟨S, hS, h', h, (OneCocycle.equivalence_isCohomologous _ _).symm hc⟩
  trans := by
    rintro c c' c'' ⟨S₁, hS₁, h₁, h₁', hc₁⟩ ⟨S₂, hS₂, h₂, h₂', hc₂⟩
    exact ⟨S₁ ⊓ S₂, J.intersection_covering hS₁ hS₂, inf_le_left.trans h₁, inf_le_right.trans h₂',
      (OneCocycle.equivalence_isCohomologous _ _).trans
        (hc₁.restrictSieve (inf_le_left : S₁ ⊓ S₂ ≤ S₁))
        (hc₂.restrictSieve (inf_le_right : S₁ ⊓ S₂ ≤ S₂))⟩

/-- The pullback of a local cocycle along a map `f : X' ⟶ X`. -/
def pullback (c : LocalCocycle J G X) (f : X' ⟶ X) : LocalCocycle J G X' where
  sieve := c.sieve.pullback f
  mem := J.pullback_stable f c.mem
  cocycle := c.cocycle.pullbackSieve f

/-- Identified local cocycles pull back to identified local cocycles. -/
lemma Rel.pullback {c c' : LocalCocycle J G X} (hc : c.Rel c') (f : X' ⟶ X) :
    (c.pullback f).Rel (c'.pullback f) := by
  obtain ⟨S, hS, h, h', hc⟩ := hc
  exact ⟨S.pullback f, J.pullback_stable f hS, Sieve.pullback_monotone f h,
    Sieve.pullback_monotone f h', hc.pullbackSieve f⟩

end LocalCocycle

/-- The first cohomology $`H^1(X; G)` of a presheaf of groups at an object `X` of a site: cocycles
on covering sieves of `X`, up to being cohomologous on a smaller covering sieve. A pointed set. -/
def H1At (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{w}) (X : C) : Type _ :=
  Quot (LocalCocycle.Rel (J := J) (G := G) (X := X))

namespace H1At

/-- The class of a local cocycle. -/
def mk (c : LocalCocycle J G X) : H1At J G X := Quot.mk _ c

/-- Two local cocycles have the same class if and only if they are cohomologous on a covering
sieve contained in both. -/
lemma mk_eq_mk_iff (c c' : LocalCocycle J G X) : mk c = mk c' ↔ c.Rel c' :=
  (LocalCocycle.equivalence_rel J G X).quot_mk_eq_iff _ _

/-- The base point: the class of the trivial cocycle on the maximal sieve. -/
instance : One (H1At J G X) where
  one := mk ⟨⊤, J.top_mem X, 1⟩

/-- The map $`H^1(X; G) \to H^1(X'; G)` of a map `f : X' ⟶ X`. -/
def pullback (f : X' ⟶ X) : H1At J G X → H1At J G X' :=
  Quot.map (fun c ↦ c.pullback f) fun _ _ h ↦ h.pullback f

/-- The pullback of the class of a local cocycle is the class of its pullback. -/
@[simp]
lemma pullback_mk (f : X' ⟶ X) (c : LocalCocycle J G X) :
    pullback f (mk c) = mk (c.pullback f) := rfl

/-- *If all the groups `G(T)` are trivial, $`H^1(X; G)` is a point.* -/
theorem subsingleton (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{w}) (X : C)
    [∀ T : Cᵒᵖ, Subsingleton (G.obj T)] : Subsingleton (H1At J G X) where
  allEq := by
    rintro ⟨c⟩ ⟨c'⟩
    exact Quot.sound ⟨c.sieve ⊓ c'.sieve, J.intersection_covering c.mem c'.mem, inf_le_left,
      inf_le_right, 1, fun _ _ T _ _ ↦ Subsingleton.elim (α := G.obj (op T.left)) _ _⟩

end H1At

end PresheafOfGroups

end CategoryTheory
