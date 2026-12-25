import AtlasOfSpheres.Theory.KTheory.QuillenK
import AtlasOfSpheres.Theory.KTheory.FreeBaseChange
import AtlasOfSpheres.Theory.KTheory.GrothendieckWittHigher

/-!
# The Nisnevich sheaves of Quillen K-theory

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three. The sheaves `𝐊^Q_n` of the atlases of
motivic spaces and split groups (SPEC §13.54).

* `freeK R n = K_{n+1}(R)`, by free modules: Quillen's group `K_{n+1}` of the exact category of
  based free `R`-modules of finite rank with split exact sequences (`BasedFree`, `QuillenK`), a functor of
  the commutative ring `R` (`freeKFunctor`), because base change of based free modules is strictly
  functorial. For `n + 1 ≥ 1` the free modules have the K-groups of the projective ones (they are
  cofinal); over a local ring they are the same modules.
* `quillenKSheaf S n`, for `n ≥ 1`: the Nisnevich sheaf on the smooth `S`-schemes associated to
  `U ↦ K_n(Γ(U, 𝒪_U))`. Every scheme is locally affine and the sheaf depends only on the stalks, so
  it is also the sheaf associated to `U ↦ K_n(U)`.

## What is not proved

* The two comparisons just named (cofinality; the K-theory of schemes instead of rings).
* That `𝐊^Q_1` is `𝔾ₘ`, `𝐊^Q_2` is `𝐊^M_2`; `𝔸¹`-invariance, contractions, representability.

## Reference

* D. Quillen, *Higher algebraic K-theory: I*, §2 (the definition behind `QuillenK`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TauCeti

namespace AtlasOfSpheres

noncomputable section

/-- The based free modules have a zero object, the one of rank zero. -/
instance (R : Type u) [CommRing R] : HasZeroObject (BasedFree R) :=
  ⟨BasedFree.zero R, BasedFree.isZero_zero⟩

/-- The split exact structure on the based free modules. -/
abbrev freeExact (R : Type u) [CommRing R] : ExactStructure (BasedFree R) :=
  ExactStructure.split (BasedFree R)

/-- **`K_{n+1}(R)`**, by based free modules. -/
abbrev freeK (R : Type u) [CommRing R] (n : ℕ) : Type u :=
  QuillenK (freeExact R) (n + 1)

/-- Base change preserves split exact sequences. -/
lemma baseChange_isConflationExact {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A) :
    (freeExact R).IsConflationExact (freeExact A) (BasedFree.baseChange f) :=
  ExactStructure.isConflationExact_split _

/-- `K_{n+1}(R) → K_{n+1}(A)` along a ring homomorphism. -/
def freeKMap {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A) (n : ℕ) :
    freeK R n →+ freeK A n :=
  QuillenK.map (baseChange_isConflationExact f) (n + 1)

/-- Base change along the identity is the identity. -/
def baseChangeIdNatIso (R : Type u) [CommRing R] :
    BasedFree.baseChange (RingHom.id R) ≅ 𝟭 (BasedFree R) :=
  NatIso.ofComponents (fun a ↦ Iso.refl a) fun f ↦
    ((Category.comp_id _).trans (baseChange_id_map f)).trans (Category.id_comp _).symm

/-- Base change along a composite is the composite. -/
def baseChangeCompNatIso {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] (f : R →+* A)
    (g : A →+* B) : BasedFree.baseChange (g.comp f) ≅
      BasedFree.baseChange f ⋙ BasedFree.baseChange g :=
  NatIso.ofComponents (fun a ↦ Iso.refl (C := BasedFree B) a) fun _ ↦
    (Category.comp_id _).trans (Category.id_comp _).symm

/-- **`R ↦ K_{n+1}(R)`** as a functor on commutative rings. -/
def freeKFunctor (n : ℕ) : CommRingCat.{u} ⥤ AddCommGrpCat.{u} where
  obj R := AddCommGrpCat.of (freeK R n)
  map f := AddCommGrpCat.ofHom (freeKMap f.hom n)
  map_id R := congrArg AddCommGrpCat.ofHom <|
    (QuillenK.map_congr (baseChange_isConflationExact (RingHom.id R))
      ExactStructure.IsConflationExact.id (baseChangeIdNatIso R) (n + 1)).trans
      (QuillenK.map_id _ _)
  map_comp f g := congrArg AddCommGrpCat.ofHom <|
    (QuillenK.map_congr (baseChange_isConflationExact (g.hom.comp f.hom))
      ((baseChange_isConflationExact f.hom).comp (baseChange_isConflationExact g.hom))
      (baseChangeCompNatIso f.hom g.hom) (n + 1)).trans (QuillenK.map_comp _ _ _)

/-- **`𝐊^Q_n` for `n ≥ 1`**: the Nisnevich sheaf on the smooth `S`-schemes associated to
`U ↦ K_n(Γ(U, 𝒪_U))`. (For `n = 0` this formula gives `K_1`; the atlas's `KQSheaf` treats `n ≤ 0`
by itself.) -/
def quillenKSheaf (S : Scheme.{u}) (n : ℕ) : AbSheafOn S :=
  (presheafToSheaf (smNisnevichTopology S) AddCommGrpCat.{u}).obj
    ((SmSite.toScheme S).op ⋙ Scheme.Γ ⋙ freeKFunctor (n - 1))

end

end AtlasOfSpheres
