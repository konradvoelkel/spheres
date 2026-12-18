import AtlasOfSpheres.Theory.KTheory.GrothendieckWitt
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Flags in an exact category, and Waldhausen's `wS•`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

For a preorder `P`, `Arr P` is the ordered set of pairs `p ≤ q` (the category `Fun([1], P)`). A
*flag* of a form category `𝓔` (only its objects, conflations and weak equivalences are used) on
`P` is a functor `A : Arr P ⥤ C` with `A_{p,p}` zero, all `A_{p,q}` objects of `𝓔`, and
`A_{p,q} ↣ A_{p,r} ↠ A_{q,r}` a conflation for `p ≤ q ≤ r` (Schlichting, arXiv:1209.0848v3, §4.1,
p. 40, after Waldhausen). Flags are stable under precomposition with monotone maps.

* `flagCat 𝓔 P`: the flags on `P` with the pointwise weak equivalences as morphisms.
* `flagPrecomp 𝓔 g`: precomposition with a monotone map `g`, strictly functorial.
* `waldhausenS 𝓔`: the simplicial category `[n] ↦ wS_n 𝓔` (flags on `[n] = {0 < ⋯ < n}`).

Misprints seen in the source (reported, not entered): p. 40 says that `[n] = {0 < 1 < ⋯ < n}` has
`n + 2` elements (it has `n + 1`), and p. 41 that `n̄ = {n' < ⋯ < 0' < 0 < ⋯ < n}` has `2n + 1`
(it has `2n + 2`; with two elements in `0̄`, `R₀ 𝓔 = 𝓔` as on p. 42).
-/

open CategoryTheory Limits Opposite

namespace AtlasOfSpheres

universe v u

/-! ## The arrow category of a preorder -/

/-- The pairs `p ≤ q` of a preorder, ordered pointwise: the category `Fun([1], P)`. -/
abbrev Arr (P : Type*) [Preorder P] : Type _ :=
  {x : P × P // x.1 ≤ x.2}

namespace Arr

variable {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]

instance : Preorder (Arr P) :=
  Subtype.preorder _

/-- The pair `p ≤ q`. -/
def mk (p q : P) (h : p ≤ q) : Arr P :=
  ⟨(p, q), h⟩

/-- A monotone map acts on pairs. -/
def map (g : P →o Q) : Arr P →o Arr Q where
  toFun x := ⟨(g x.1.1, g x.1.2), g.monotone x.2⟩
  monotone' _ _ h := ⟨g.monotone h.1, g.monotone h.2⟩

/-- The functor of a monotone map. -/
abbrev mapFunctor (g : P →o Q) : Arr P ⥤ Arr Q :=
  (map g).monotone.functor

end Arr

/-! ## Flags -/

variable {C : Type u} [Category.{v} C] [Preadditive C] (𝓔 : FormCategory C)
variable {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]

/-- The sequence `A_{p,q} → A_{p,r} → A_{q,r}` of a functor on pairs with `A_{q,q}` zero. -/
def flagSeq (A : Arr P ⥤ C) {p q r : P} (hpq : p ≤ q) (hqr : q ≤ r)
    (hq : IsZero (A.obj (Arr.mk q q le_rfl))) : ShortComplex C :=
  ShortComplex.mk (A.map (homOfLE (show Arr.mk p q hpq ≤ Arr.mk p r (hpq.trans hqr) from
      ⟨le_rfl, hqr⟩)))
    (A.map (homOfLE (show Arr.mk p r (hpq.trans hqr) ≤ Arr.mk q r hqr from ⟨hpq, le_rfl⟩))) (by
      rw [← A.map_comp]
      have h₁ : Arr.mk p q hpq ≤ Arr.mk q q le_rfl := ⟨hpq, le_rfl⟩
      have h₂ : Arr.mk q q le_rfl ≤ Arr.mk q r hqr := ⟨le_rfl, hqr⟩
      rw [Subsingleton.elim (homOfLE _ ≫ homOfLE _) (homOfLE h₁ ≫ homOfLE h₂), A.map_comp]
      rw [hq.eq_of_tgt (A.map (homOfLE h₁)) 0, zero_comp])

/-- **A flag on `P`**: `A_{p,p} = 0`, every `A_{p,q}` an object of `𝓔`, and
`A_{p,q} ↣ A_{p,r} ↠ A_{q,r}` a conflation for `p ≤ q ≤ r`. -/
structure IsFlag (A : Arr P ⥤ C) : Prop where
  zero : ∀ p : P, IsZero (A.obj (Arr.mk p p le_rfl))
  obj : ∀ x, 𝓔.obj (A.obj x)
  conf : ∀ ⦃p q r : P⦄ (hpq : p ≤ q) (hqr : q ≤ r), 𝓔.conf (flagSeq A hpq hqr (zero q))

/-- The flags on `P`, as a full subcategory of the functors. -/
abbrev Flag (P : Type*) [Preorder P] : Type _ :=
  ObjectProperty.FullSubcategory (IsFlag 𝓔 (P := P))

/-- The pointwise weak equivalences of flags. -/
def flagW (P : Type*) [Preorder P] : MorphismProperty (Flag 𝓔 P) :=
  fun _ _ f ↦ ∀ x, 𝓔.w (f.hom.app x)

instance [𝓔.w.IsMultiplicative] : (flagW 𝓔 P).IsMultiplicative where
  id_mem A x := by
    change 𝓔.w ((𝟙 A.obj : A.obj ⟶ A.obj).app x)
    exact 𝓔.w.id_mem _
  comp_mem f g hf hg x := by
    change 𝓔.w ((f.hom ≫ g.hom).app x)
    exact 𝓔.w.comp_mem _ _ (hf x) (hg x)

/-- **`wS`-type category of flags**: the flags on `P` with the weak equivalences as morphisms. -/
abbrev flagCat (P : Type*) [Preorder P] [𝓔.w.IsMultiplicative] : Type _ :=
  WideSubcategory (flagW 𝓔 P)

/-- Precomposition with a monotone map keeps flags. -/
theorem IsFlag.precomp {A : Arr Q ⥤ C} (hA : IsFlag 𝓔 A) (g : P →o Q) :
    IsFlag 𝓔 (Arr.mapFunctor g ⋙ A) where
  zero p := hA.zero (g p)
  obj _ := hA.obj _
  conf _ _ _ hpq hqr := hA.conf (g.monotone hpq) (g.monotone hqr)

variable [𝓔.w.IsMultiplicative]

/-- **Precomposition with a monotone map**, on the categories of flags and weak equivalences. -/
def flagPrecomp (g : P →o Q) : flagCat 𝓔 Q ⥤ flagCat 𝓔 P where
  obj A := ⟨⟨Arr.mapFunctor g ⋙ A.obj.obj, A.obj.property.precomp 𝓔 g⟩⟩
  map f := ⟨ObjectProperty.homMk (Functor.whiskerLeft (Arr.mapFunctor g) f.1.hom),
    fun x ↦ f.2 _⟩

theorem flagPrecomp_id : flagPrecomp 𝓔 (OrderHom.id : P →o P) = 𝟭 _ :=
  rfl

theorem flagPrecomp_comp (g : P →o Q) (h : Q →o R) :
    flagPrecomp 𝓔 (h.comp g) = flagPrecomp 𝓔 h ⋙ flagPrecomp 𝓔 g :=
  rfl

/-! ## Simplicial categories and their realization -/

/-- **Waldhausen's `wS• 𝓔`**: `[n] ↦` the flags on `{0 < ⋯ < n}` with the weak equivalences. -/
def waldhausenS : SimplexCategoryᵒᵖ ⥤ Cat where
  obj n := Cat.of (flagCat 𝓔 (Fin (n.unop.len + 1)))
  map θ := (flagPrecomp 𝓔 θ.unop.toOrderHom).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

end AtlasOfSpheres
