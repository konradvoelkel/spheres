import AtlasOfSpheres.Theory.KTheory.QuillenK
import TauCeti.Algebra.Category.ModuleCat.CartanMap.ExtendScalars
import Mathlib.Algebra.Category.Ring.Basic

/-!
# Quillen's K-groups of a ring

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`KRing R n` is `K_n(R)`: `QuillenK` (`QuillenK.lean`) of TauCeti's exact category of finitely
generated projective `R`-modules, for every ring `R`. `KRing.map f n` is the map of a ring
homomorphism, by extension of scalars `P ↦ S ⊗_R P`, which is an exact functor in TauCeti.

For commutative rings, `KRing.map_id` and `KRing.map_comp` hold: extension of scalars is only a
pseudofunctor (`S ⊗_R P` along a composite is isomorphic, not equal, to the iterated one), and
`QuillenK.map_congr` turns its isomorphisms into equalities of maps. `KRing.functor n` is
`K_{n+1}` as a functor from the commutative rings to the abelian groups.

Not here: the identity law for noncommutative rings (the isomorphism `R ⊗_R P ≅ P` is taken from
Mathlib's `ModuleCat.extendScalarsId`, which is for commutative rings); that `K_0(R)` is the
Grothendieck group of projective modules (`QuillenK.ZeroIsGrothendieckGroup`); the comparison with
the plus construction `π_n(BGL(R)^+)`; any value, such as `K_1` of a field.
-/

open CategoryTheory TauCeti

namespace AtlasOfSpheres

universe u

section Ring

variable (R : Type u) [Ring R]

/-- **Quillen's K-groups of a ring**: `K_n(R) = K_n` of the exact category of finitely generated
projective `R`-modules. -/
def KRing (n : ℕ) : Type (u + 1) :=
  QuillenK (finiteProjectiveModulesExactStructure R) n

noncomputable instance (n : ℕ) : AddGroup (KRing R n) :=
  inferInstanceAs (AddGroup (QuillenK (finiteProjectiveModulesExactStructure R) n))

noncomputable instance (n : ℕ) : AddCommGroup (KRing R (n + 1)) :=
  inferInstanceAs (AddCommGroup (QuillenK (finiteProjectiveModulesExactStructure R) (n + 1)))

variable {R} {S : Type u} [Ring S]

/-- The map `K_n(R) → K_n(S)` of a ring homomorphism, by extension of scalars `P ↦ S ⊗_R P`. -/
noncomputable def KRing.map (f : R →+* S) (n : ℕ) : KRing R n →+ KRing S n :=
  QuillenK.map f.isConflationExact_finiteProjectiveModulesExtendScalars n

end Ring

section CommRing

/-- Extension of scalars along the identity of a commutative ring is the identity functor. -/
noncomputable def finiteProjectiveModulesExtendScalarsIdIso (R : Type u) [CommRing R] :
    (RingHom.id R).finiteProjectiveModulesExtendScalars ≅
      𝟭 (finiteProjectiveModules R).FullSubcategory :=
  ((finiteProjectiveModules R).fullyFaithfulι.whiskeringRight _).preimageIso
    ((RingHom.id R).finiteProjectiveModulesExtendScalarsCompιIso ≪≫
      Functor.isoWhiskerLeft _
        (BalancedExtension.extendScalarsIso.{u, u, u} (RingHom.id R) ≪≫
          ModuleCat.extendScalarsId R) ≪≫
      Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm)

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- The identity of a commutative ring induces the identity. -/
theorem KRing.map_id (R : Type u) [CommRing R] (n : ℕ) :
    KRing.map (RingHom.id R) n = AddMonoidHom.id _ :=
  (QuillenK.map_congr _ ExactStructure.IsConflationExact.id
    (finiteProjectiveModulesExtendScalarsIdIso R) n).trans (QuillenK.map_id _ n)

/-- A composite of homomorphisms of commutative rings induces the composite. -/
theorem KRing.map_comp (f : R →+* S) (g : S →+* T) (n : ℕ) :
    KRing.map (g.comp f) n = (KRing.map g n).comp (KRing.map f n) :=
  (QuillenK.map_congr
    (f.isConflationExact_finiteProjectiveModulesExtendScalars.comp
      g.isConflationExact_finiteProjectiveModulesExtendScalars)
    (g.comp f).isConflationExact_finiteProjectiveModulesExtendScalars
    (RingHom.finiteProjectiveModulesExtendScalarsCompIso f g (g.comp f) (RingHom.id T)
        (RingHom.id_comp _).symm ≪≫
      Functor.isoWhiskerLeft _ (finiteProjectiveModulesExtendScalarsIdIso T) ≪≫
      Functor.rightUnitor _) n).symm.trans
    (QuillenK.map_comp _ _ n)

/-- `K_{n+1}` as a functor from the commutative rings to the abelian groups. -/
noncomputable def KRing.functor (n : ℕ) : CommRingCat.{u} ⥤ AddCommGrpCat.{u + 1} where
  obj R := AddCommGrpCat.of (KRing R (n + 1))
  map f := AddCommGrpCat.ofHom (KRing.map f.hom (n + 1))
  map_id R := by
    ext x
    exact DFunLike.congr_fun (KRing.map_id R (n + 1)) x
  map_comp f g := by
    ext x
    exact DFunLike.congr_fun (KRing.map_comp f.hom g.hom (n + 1)) x

end CommRing

end AtlasOfSpheres
