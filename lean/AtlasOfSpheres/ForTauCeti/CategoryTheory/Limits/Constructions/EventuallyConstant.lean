/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import TauCeti.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Concrete
public import Mathlib.Order.SuccPred.Nat

/-!
# The colimit of a sequence that is constant from some index on

A sequence `F : ℕ ⥤ C` whose maps `F n ⟶ F (n + 1)` are isomorphisms for `n ≥ m` has the term
`F m` as its colimit: the map from `F m` to the colimit is an isomorphism. This is the form in
which stabilization is used (the homotopy groups of a sequence of spaces, of spheres under
suspension, of spectra): a stable group is a colimit, and a theorem says from which term on the
maps are isomorphisms.

The file adds the statement about the colimit to what Mathlib and TauCeti have, for the index
categories they treat (a filtered succ-archimedean order, so `ℕ` and `ℤ`), and the versions for
one half of an isomorphism in a concrete category: if the maps are injective (surjective) from
`m` on, so is the map from `F m` to the colimit.

## Main results

* `CategoryTheory.Functor.map_mem_of_map_succ_mem`: if the successor maps of `F` from `m` on lie in
  a class of morphisms that is closed under composition and contains the identities, so does every
  map `F j ⟶ F j'` with `m ≤ j`.
* `CategoryTheory.Functor.isIso_ι_of_isIso_map_succ`: **if the successor maps are isomorphisms from
  `m` on, the map from `F m` to the colimit is an isomorphism**; `colimitIsoOfIsIsoMapSucc` is the
  isomorphism.
* `CategoryTheory.Functor.injective_ι_of_injective_map_succ`,
  `surjective_ι_of_surjective_map_succ`, `bijective_ι_of_bijective_map_succ`: the same for
  injective, surjective and bijective maps in a concrete category whose forgetful functor
  preserves the colimit.
* `CategoryTheory.Functor.ofSequence_isEventuallyConstantFrom`, `isIso_ι_ofSequence`,
  `injective_ι_ofSequence`, `surjective_ι_ofSequence`, `bijective_ι_ofSequence`: the statements
  for the sequence `Functor.ofSequence f` of maps `f n : X n ⟶ X (n + 1)`, in terms of the
  `f n`.

## What is used

Mathlib's `Functor.IsEventuallyConstantFrom` and `IsEventuallyConstantFrom.isIso_ι_of_isColimit`
(`Mathlib/CategoryTheory/Limits/Constructions/EventuallyConstant.lean`), and TauCeti's
`Functor.isEventuallyConstantFrom_of_isIso_map_succ`, of which `map_mem_of_map_succ_mem` is the
version for any multiplicative class of morphisms. For a concrete category Mathlib's description
of the elements of a filtered colimit (`Concrete.exists_hom_ι_eq_of_isColimit`,
`Concrete.isColimit_exists_of_rep_eq`).

## Generality

Any category, and any index order with successors in which every element is reached from a smaller
one by finitely many successors (`IsSuccArchimedean`); for the statements about a colimit it is
filtered. The statements about `Functor.ofSequence` are for `ℕ`, where it is defined.
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits

variable {J C : Type*} [Preorder J] [SuccOrder J] [IsSuccArchimedean J] [Category* C]

/-- If the successor maps of `F` from `m` on lie in a class of morphisms that is closed under
composition and contains the identities, so does every map `F j ⟶ F j'` with `m ≤ j`. -/
theorem map_mem_of_map_succ_mem (W : MorphismProperty C) [W.IsMultiplicative] {F : J ⥤ C} {m : J}
    (h : ∀ j, m ≤ j → W (F.map (homOfLE (Order.le_succ j)))) {j j' : J} (hj : m ≤ j)
    (f : j ⟶ j') : W (F.map f) := by
  rw [Subsingleton.elim f (homOfLE (leOfHom f))]
  generalize leOfHom f = hjj'
  clear f
  induction hjj' using Succ.rec with
  | rfl => rw [Subsingleton.elim (homOfLE _) (𝟙 j), F.map_id]; exact W.id_mem _
  | succ k hk ih =>
    rw [← homOfLE_comp hk (Order.le_succ k), F.map_comp]
    exact W.comp_mem _ _ ih (h k (hj.trans hk))

section Colimit

variable [IsFiltered J] {F : J ⥤ C} {m : J}

/-- **The colimit of a sequence that is constant from `m` on is its term `m`**: if the successor
maps of `F` are isomorphisms from `m` on, the map from `F m` to a colimit of `F` is an
isomorphism. -/
theorem isIso_ι_of_isIso_map_succ {c : Cocone F} (hc : IsColimit c)
    (h : ∀ j, m ≤ j → IsIso (F.map (homOfLE (Order.le_succ j)))) : IsIso (c.ι.app m) :=
  (isEventuallyConstantFrom_of_isIso_map_succ h).isIso_ι_of_isColimit hc

/-- The isomorphism from the term `m` to the colimit of a sequence whose successor maps are
isomorphisms from `m` on. -/
noncomputable def colimitIsoOfIsIsoMapSucc {c : Cocone F} (hc : IsColimit c)
    (h : ∀ j, m ≤ j → IsIso (F.map (homOfLE (Order.le_succ j)))) : F.obj m ≅ c.pt :=
  have := isIso_ι_of_isIso_map_succ hc h
  asIso (c.ι.app m)

@[simp]
lemma colimitIsoOfIsIsoMapSucc_hom {c : Cocone F} (hc : IsColimit c)
    (h : ∀ j, m ≤ j → IsIso (F.map (homOfLE (Order.le_succ j)))) :
    (colimitIsoOfIsIsoMapSucc hc h).hom = c.ι.app m :=
  rfl

variable {FC : C → C → Type*} {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory C FC] [PreservesColimit F (forget C)]

/-- If the successor maps of `F` are injective from `m` on, the map from `F m` to a colimit of `F`
is injective. -/
theorem injective_ι_of_injective_map_succ {c : Cocone F} (hc : IsColimit c)
    (h : ∀ j, m ≤ j → Function.Injective (F.map (homOfLE (Order.le_succ j)))) :
    Function.Injective (c.ι.app m) := fun x y hxy ↦ by
  obtain ⟨k, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq F hc x y hxy
  rw [Subsingleton.elim g f] at hfg
  exact map_mem_of_map_succ_mem (MorphismProperty.injective C) h le_rfl f hfg

/-- If the successor maps of `F` are surjective from `m` on, the map from `F m` to a colimit of
`F` is surjective. -/
theorem surjective_ι_of_surjective_map_succ {c : Cocone F} (hc : IsColimit c)
    (h : ∀ j, m ≤ j → Function.Surjective (F.map (homOfLE (Order.le_succ j)))) :
    Function.Surjective (c.ι.app m) := fun x ↦ by
  obtain ⟨j, f, y, rfl⟩ := Concrete.exists_hom_ι_eq_of_isColimit F hc x m
  obtain ⟨z, rfl⟩ := map_mem_of_map_succ_mem (MorphismProperty.surjective C) h le_rfl f y
  exact ⟨z, by rw [← ConcreteCategory.comp_apply, c.w f]⟩

/-- If the successor maps of `F` are bijective from `m` on, the map from `F m` to a colimit of `F`
is bijective. -/
theorem bijective_ι_of_bijective_map_succ {c : Cocone F} (hc : IsColimit c)
    (h : ∀ j, m ≤ j → Function.Bijective (F.map (homOfLE (Order.le_succ j)))) :
    Function.Bijective (c.ι.app m) :=
  ⟨injective_ι_of_injective_map_succ hc fun j hj ↦ (h j hj).1,
    surjective_ι_of_surjective_map_succ hc fun j hj ↦ (h j hj).2⟩

end Colimit

section OfSequence

variable {X : ℕ → C} (f : ∀ n, X n ⟶ X (n + 1)) {m : ℕ}

/-- The sequence of maps `f n : X n ⟶ X (n + 1)` is eventually constant from `m` if the `f n` are
isomorphisms for `n ≥ m`. -/
theorem ofSequence_isEventuallyConstantFrom (h : ∀ n, m ≤ n → IsIso (f n)) :
    (ofSequence f).IsEventuallyConstantFrom m :=
  isEventuallyConstantFrom_of_isIso_map_succ fun j hj ↦ by
    have := h j hj
    exact (ofSequence_map_homOfLE_succ f j).symm ▸ this

/-- **The colimit of a sequence of maps `f n : X n ⟶ X (n + 1)` that are isomorphisms for `n ≥ m`
is `X m`**: the map from `X m` to a colimit is an isomorphism. -/
theorem isIso_ι_ofSequence {c : Cocone (ofSequence f)} (hc : IsColimit c)
    (h : ∀ n, m ≤ n → IsIso (f n)) : IsIso (c.ι.app m) :=
  (ofSequence_isEventuallyConstantFrom f h).isIso_ι_of_isColimit hc

variable {FC : C → C → Type*} {CC : C → Type*} [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory C FC] [PreservesColimit (ofSequence f) (forget C)]

/-- If the maps `f n : X n ⟶ X (n + 1)` are injective for `n ≥ m`, the map from `X m` to a colimit
of the sequence is injective. -/
theorem injective_ι_ofSequence {c : Cocone (ofSequence f)} (hc : IsColimit c)
    (h : ∀ n, m ≤ n → Function.Injective (f n)) : Function.Injective (c.ι.app m) :=
  injective_ι_of_injective_map_succ hc fun j hj ↦ by
    have := h j hj
    exact (ofSequence_map_homOfLE_succ f j).symm ▸ this

/-- If the maps `f n : X n ⟶ X (n + 1)` are surjective for `n ≥ m`, the map from `X m` to a
colimit of the sequence is surjective. -/
theorem surjective_ι_ofSequence {c : Cocone (ofSequence f)} (hc : IsColimit c)
    (h : ∀ n, m ≤ n → Function.Surjective (f n)) : Function.Surjective (c.ι.app m) :=
  surjective_ι_of_surjective_map_succ hc fun j hj ↦ by
    have := h j hj
    exact (ofSequence_map_homOfLE_succ f j).symm ▸ this

/-- If the maps `f n : X n ⟶ X (n + 1)` are bijective for `n ≥ m`, the map from `X m` to a colimit
of the sequence is bijective. -/
theorem bijective_ι_ofSequence {c : Cocone (ofSequence f)} (hc : IsColimit c)
    (h : ∀ n, m ≤ n → Function.Bijective (f n)) : Function.Bijective (c.ι.app m) :=
  ⟨injective_ι_ofSequence f hc fun n hn ↦ (h n hn).1,
    surjective_ι_ofSequence f hc fun n hn ↦ (h n hn).2⟩

end OfSequence

end CategoryTheory.Functor
