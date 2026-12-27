import AtlasOfSpheres.Theory.Motivic.MotivicSpace
import AtlasOfSpheres.Theory.Simplicial.DiscreteSSet

/-!
# The smash powers `𝔾ₘ^{∧q}`: discrete, with tuples of units as vertices

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The pointed motivic space `𝔾ₘ^{∧q}` is `gmSmashPow S q` (`MotivicSpace.lean`): the objectwise smash
power of `𝔾ₘ`, a presheaf, not sheafified. This file describes it, as the first step of V4
(`gm_smash_discrete_vanishing`, `gm_smash_higher_contractions`; the route is in
`research/lean-plan.md` §3.6):

* *Discreteness.* A smash product of discrete pointed simplicial sets is discrete
  (`IsDiscreteSSet.tensor`), and so is the unit `S⁰` (`IsDiscreteSSet.tensorUnit`); hence every
  value of `𝔾ₘ^{∧q}` is discrete (`isDiscreteSSet_gmSmashPow`), on all smooth schemes and on those of
  finite type, where it is the sphere `S^{q,q}` (`motSphereFtIsoGmSmash`).
* *Vertices.* `gmSmashVertex t` is the class of a `q`-tuple `t` of points of `𝔾ₘ` (invertible
  functions) over `U`. Every vertex is one, or the base point (`gmSmashVertex_or_point`); a class is
  the base point exactly when some entry is `1` (`gmSmashVertex_eq_point_iff`); two tuples with no
  entry `1` have the same class only if they are equal (`gmSmashVertex_injective`). So over `U` the
  vertices are the tuples of units none of which is `1`, together with the base point: the smash
  power of pointed sets, taken over `U` as a whole. Pulling back along `V ⟶ U` acts on the entries
  (`gmSmashVertex_naturality`).

## Not here

The presheaf of vertices is not a Nisnevich sheaf (a tuple can have an entry equal to `1` on one
component of `U` and not on another), so `𝔾ₘ^{∧q}` is not local in the sense of
`MotivicDiscrete.lean`. Its sheaf, the `𝔸¹`-invariance of that sheaf, and the comparison of the
homotopy sheaves of `𝔾ₘ^{∧q}` with those of a local model are the next steps (see the note).
-/

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open TauCeti TauCeti.PointedSSet Simplicial

noncomputable section

namespace AtlasOfSpheres

namespace IsDiscreteSSet

/-- *A smash product of discrete pointed simplicial sets is discrete.* -/
instance tensor (X Y : PointedSSet.{u}) [IsDiscreteSSet X.right] [IsDiscreteSSet Y.right] :
    IsDiscreteSSet (X ⊗ Y).right where
  bijective {a b} f := by
    have hX := IsDiscreteSSet.bijective (X := X.right) f
    have hY := IsDiscreteSSet.bijective (X := Y.right) f
    have pX (x : X.right.obj a) : X.right.map f x = X.point b ↔ x = X.point a :=
      ⟨fun h ↦ hX.1 (h.trans (X.map_point f).symm), fun h ↦ h ▸ X.map_point f⟩
    have pY (y : Y.right.obj a) : Y.right.map f y = Y.point b ↔ y = Y.point a :=
      ⟨fun h ↦ hY.1 (h.trans (Y.map_point f).symm), fun h ↦ h ▸ Y.map_point f⟩
    refine ⟨fun z₁ z₂ h ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨⟨x₁, y₁⟩, rfl⟩ := smashMk_surjective z₁
      obtain ⟨⟨x₂, y₂⟩, rfl⟩ := smashMk_surjective z₂
      dsimp only at h ⊢
      rw [map_smashMk, map_smashMk, smashMk_eq_smashMk_iff] at h
      rw [smashMk_eq_smashMk_iff]
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact .inl ⟨hX.1 h₁, hY.1 h₂⟩
      · exact .inr ⟨h₁.imp (pX _).1 (pY _).1, h₂.imp (pX _).1 (pY _).1⟩
    · obtain ⟨⟨x, y⟩, rfl⟩ := smashMk_surjective z
      obtain ⟨x', rfl⟩ := hX.2 x
      obtain ⟨y', rfl⟩ := hY.2 y
      exact ⟨smashMk x' y', map_smashMk f x' y'⟩

/-- The unit `S⁰` of the smash product is discrete. -/
instance tensorUnit : IsDiscreteSSet (𝟙_ PointedSSet.{u}).right where
  bijective {a b} f := by
    have hp := (𝟙_ PointedSSet.{u}).map_point f
    have ht := map_tensorUnitSimplex.{u} f
    refine ⟨fun s t h ↦ ?_, fun s ↦ ?_⟩
    · rcases eq_point_or_eq_tensorUnitSimplex s with rfl | rfl <;>
        rcases eq_point_or_eq_tensorUnitSimplex t with rfl | rfl
      · rfl
      · exact absurd (hp.symm.trans (h.trans ht)) (tensorUnitSimplex_ne_point b).symm
      · exact absurd (ht.symm.trans (h.trans hp)) (tensorUnitSimplex_ne_point b)
      · rfl
    · rcases eq_point_or_eq_tensorUnitSimplex s with rfl | rfl
      exacts [⟨_, hp⟩, ⟨_, ht⟩]

/-- A pointed type, as a discrete pointed simplicial set, is discrete. -/
instance discretePointed (P : Pointed.{u}) : IsDiscreteSSet (discretePointedSSet.obj P).right where
  bijective _ := by
    change Function.Bijective ((forget Pointed).map (𝟙 P))
    rw [CategoryTheory.Functor.map_id]
    exact Function.bijective_id

end IsDiscreteSSet

variable (S : Scheme.{u})

/-- *The values of `𝔾ₘ^{∧q}` are discrete.* -/
instance isDiscreteSSet_gmSmashPow (q : ℕ) (U : (SmSite S)ᵒᵖ) :
    IsDiscreteSSet ((gmSmashPow S q).obj U).right := by
  induction q with
  | zero => exact IsDiscreteSSet.tensorUnit
  | succ q ih =>
    have : IsDiscreteSSet ((gmSpace S).obj U).right := IsDiscreteSSet.discretePointed _
    exact IsDiscreteSSet.tensor ((gmSmashPow S q).obj U) ((gmSpace S).obj U)

/-- `𝔾ₘ^{∧q}` on the smooth `S`-schemes of finite type. -/
def gmSmashFt (q : ℕ) : MotSpaceFtOn S := (MotSpaceOn.restrictFt S).obj (gmSmashPow S q)

/-- The smash powers of `𝔾ₘ` are discrete simplicial sets on every scheme. -/
instance (q : ℕ) (V : (SmFtSite S)ᵒᵖ) : IsDiscreteSSet ((gmSmashFt S q).obj V).right :=
  isDiscreteSSet_gmSmashPow S q _

/-- *The sphere `S^{q,q}` is `𝔾ₘ^{∧q}`*: smashing with `S⁰` changes nothing. -/
def motSphereFtIsoGmSmash (q : ℕ) : motSphereFt S 0 q ≅ gmSmashFt S q :=
  (MotSpaceOn.restrictFt S).mapIso (λ_ (gmSmashPow S q))

/-! ### Vertices -/

/-- The vertices of a pointed space over `U`. -/
abbrev vertices (X : MotSpaceOn S) (U : (SmSite S)ᵒᵖ) : Type u := (X.obj U).right.obj (op ⦋0⦌)

/-- The base point among the vertices. -/
abbrev basepoint (X : MotSpaceOn S) (U : (SmSite S)ᵒᵖ) : vertices S X U := (X.obj U).point _

/-- The point `1` of `𝔾ₘ` over `U`. -/
abbrev gmOneAt (U : SmSite S) : U ⟶ gmSm S := toSmBase U ≫ gmOne S

/-- *A point of `𝔾ₘ` over `U` as a vertex of `𝔾ₘ`* (the two types are the same by definition). -/
def gmVertex {U : (SmSite S)ᵒᵖ} (x : U.unop ⟶ gmSm S) : vertices S (gmSpace S) U := x

/-- Every vertex of `𝔾ₘ` is given by a map to `𝔾ₘ`. -/
lemma gmVertex_surjective {U : (SmSite S)ᵒᵖ} (y : vertices S (gmSpace S) U) :
    ∃ x, gmVertex S x = y := ⟨y, rfl⟩

/-- Different maps to `𝔾ₘ` give different vertices. -/
lemma gmVertex_injective {U : (SmSite S)ᵒᵖ} : Function.Injective (gmVertex S (U := U)) :=
  fun _ _ h ↦ h

/-- The base point of `𝔾ₘ` is the point `1`. -/
lemma gmVertex_eq_point_iff {U : (SmSite S)ᵒᵖ} (x : U.unop ⟶ gmSm S) :
    gmVertex S x = basepoint S (gmSpace S) U ↔ x = gmOneAt S U.unop := Iff.rfl

/-- Pulling a point of `𝔾ₘ` back. -/
lemma gmVertex_naturality {U V : (SmSite S)ᵒᵖ} (f : U ⟶ V) (x : U.unop ⟶ gmSm S) :
    ((gmSpace S).map f).right.app _ (gmVertex S x) = gmVertex S (f.unop ≫ x) := rfl

/-- *The class of a `q`-tuple of points of `𝔾ₘ`* over `U`, a vertex of `𝔾ₘ^{∧q}`. -/
def gmSmashVertex : ∀ (q : ℕ) {U : (SmSite S)ᵒᵖ}, (Fin q → (U.unop ⟶ gmSm S)) →
    vertices S (gmSmashPow S q) U
  | 0, _, _ => tensorUnitSimplex _
  | q + 1, U, t =>
    smashMk (X := (gmSmashPow S q).obj U) (Y := (gmSpace S).obj U)
      (gmSmashVertex q (Fin.init t)) (gmVertex S (t (Fin.last q)))

variable {S}

/-- The vertex of a smash power given by `q + 1` maps, from the first `q` of them and the last. -/
@[simp]
lemma gmSmashVertex_succ {q : ℕ} {U : (SmSite S)ᵒᵖ} (t : Fin (q + 1) → (U.unop ⟶ gmSm S)) :
    gmSmashVertex S (q + 1) t =
      smashMk (X := (gmSmashPow S q).obj U) (Y := (gmSpace S).obj U)
        (gmSmashVertex S q (Fin.init t)) (gmVertex S (t (Fin.last q))) := rfl

/-- *A class is the base point exactly when some entry is `1`.* -/
theorem gmSmashVertex_eq_point_iff {q : ℕ} {U : (SmSite S)ᵒᵖ}
    (t : Fin q → (U.unop ⟶ gmSm S)) :
    gmSmashVertex S q t = basepoint S (gmSmashPow S q) U ↔ ∃ i, t i = gmOneAt S U.unop := by
  induction q with
  | zero => exact ⟨fun h ↦ absurd h (tensorUnitSimplex_ne_point _), fun ⟨i, _⟩ ↦ i.elim0⟩
  | succ q ih =>
    rw [gmSmashVertex_succ]
    refine (smashMk_eq_point_iff (X := (gmSmashPow S q).obj U) (Y := (gmSpace S).obj U)).trans ?_
    rw [ih, gmVertex_eq_point_iff]
    constructor
    · rintro (⟨i, hi⟩ | h)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last q, h⟩
    · rintro ⟨i, hi⟩
      refine Fin.lastCases (fun h ↦ .inr h) (fun j h ↦ .inl ⟨j, h⟩) i hi

/-- Every vertex of `𝔾ₘ^{∧q}` is the class of a tuple, or the base point (for `q = 0` the base point
of `S⁰` is no class). -/
theorem gmSmashVertex_or_point {q : ℕ} {U : (SmSite S)ᵒᵖ} (v : vertices S (gmSmashPow S q) U) :
    v = basepoint S (gmSmashPow S q) U ∨ ∃ t, v = gmSmashVertex S q t := by
  induction q with
  | zero =>
    rcases eq_point_or_eq_tensorUnitSimplex v with h | h
    exacts [.inl h, .inr ⟨Fin.elim0, h⟩]
  | succ q ih =>
    obtain ⟨⟨x, y⟩, rfl⟩ := smashMk_surjective v
    obtain ⟨y, rfl⟩ := gmVertex_surjective S y
    rcases ih x with h | ⟨t, rfl⟩
    · exact .inl (h ▸ smashMk_point_left _)
    · refine .inr ⟨Fin.snoc (α := fun _ ↦ U.unop ⟶ gmSm S) t y, ?_⟩
      rw [gmSmashVertex_succ, Fin.init_snoc, Fin.snoc_last]

/-- *Two tuples without an entry `1` have the same class only if they are equal.* -/
theorem gmSmashVertex_injective {q : ℕ} {U : (SmSite S)ᵒᵖ} {t t' : Fin q → (U.unop ⟶ gmSm S)}
    (h₁ : ∀ i, t i ≠ gmOneAt S U.unop) (h : gmSmashVertex S q t = gmSmashVertex S q t') :
    t = t' := by
  induction q with
  | zero => exact funext fun i ↦ i.elim0
  | succ q ih =>
    rw [gmSmashVertex_succ, gmSmashVertex_succ] at h
    replace h := (smashMk_eq_smashMk_iff (X := (gmSmashPow S q).obj U)
      (Y := (gmSpace S).obj U)).1 h
    rcases h with ⟨h, hl⟩ | ⟨h, -⟩
    · have : Fin.init t = Fin.init t' := ih (fun i ↦ h₁ i.castSucc) h
      rw [← Fin.snoc_init_self t, ← Fin.snoc_init_self t', this, gmVertex_injective S hl]
    · exfalso
      rcases h with h | h
      · obtain ⟨i, hi⟩ := (gmSmashVertex_eq_point_iff _).1 h
        exact h₁ i.castSucc hi
      · exact h₁ (Fin.last q) ((gmVertex_eq_point_iff S _).1 h)

/-- *Pulling back along `V ⟶ U` acts on the entries.* -/
theorem gmSmashVertex_naturality {q : ℕ} {U V : (SmSite S)ᵒᵖ} (f : U ⟶ V)
    (t : Fin q → (U.unop ⟶ gmSm S)) :
    ((gmSmashPow S q).map f).right.app _ (gmSmashVertex S q t) =
      gmSmashVertex S q (fun i ↦ f.unop ≫ t i) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [gmSmashVertex_succ, gmSmashVertex_succ]
    exact (tensorHom_app_smashMk _ _ _ _).trans (congrArg₂ _ (ih _) rfl)

end AtlasOfSpheres

end
