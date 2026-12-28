import AtlasOfSpheres.Theory.Equivariant.EquivariantGroupsMaps
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# The stable groups `SU` and `Sp` with an involution

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three. For the atlas maps `stab_c2su` and
`stab_c2sp`.

The block embedding `A ↦ diag(1, A)` commutes with the involutions of `SU(n)` and of `Sp(n)`
(`suBlock_involution`, `spBlock_involution`), so it induces maps on the equivariant homotopy sets.
The homotopy set of the stable group is their colimit, as for the groups without involution
(`ClassicalStableGroups.lean`). It is a colimit of sets, because `π^{C₂}_{a,b}` is only a pointed
set for `a = b`; so the maps into it are functions. For `a - b ≥ 1` there is the colimit of groups
too, for statements about the group.

## Main definitions

* `C2StageSystem`: groups `G n` with involutions and maps `G n → G (n + 1)` that respect them.
* `C2StageSystem.StablePi a b`: the colimit of `π^{C₂}_{a,b}(G n)`, with `C2StageSystem.toStable`.
* `C2StageSystem.StableGroup a b`: the colimit of the groups for `a - b ≥ 1`, with
  `C2StageSystem.toStableGroup`.
* `C2SUStablePi`, `C2SpStablePi`, `stabC2SU`, `stabC2Sp`: these for `SU` and `Sp`.

## Main results

* `C2StageSystem.toStable_step`, `toStableGroup_step`: the maps into the colimits commute with the
  steps.
* `C2StageSystem.exists_toStable`, `exists_toStableGroup`: every element of the colimits comes from
  a stage.
* `C2StageSystem.toStable_eq_iff`: two elements of a stage agree in the colimit exactly if they
  agree at a later stage.

## What is and is not proved

Not proved: that the colimit is the homotopy set of the union of the groups, which holds because
the spheres are compact; the stable range, which the atlas states; and that the group is the set
`StablePi` with a multiplication, which holds because the forgetful functor preserves the colimit.

## Generality

The colimit is for any sequence of topological groups with involutions.

## References

None read for this file.
-/

open CategoryTheory MulAction

noncomputable section

namespace AtlasOfSpheres

/-! ### Maps of groups with involution -/

namespace GroupInvolution

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  (θ : GroupInvolution G) (η : GroupInvolution H)

/-- A map that exchanges the involutions, as a map of `C₂`-spaces. -/
def spaceMap (f : C(G, H)) : C(θ.Space, η.Space) := f

/-- A map that exchanges the involutions is equivariant. -/
lemma spaceMap_smul (f : C(G, H)) (hf : ∀ g, f (θ.toHom g) = η.toHom (f g)) (u : C₂)
    (g : θ.Space) : θ.spaceMap η f (u • g) = u • θ.spaceMap η f g := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul, one_smul]
  · rw [θ.neg_one_smul_eq, η.neg_one_smul_eq]; exact hf g

/-- The map `π^{C₂}_{a,b}(G) → π^{C₂}_{a,b}(H)` of a continuous map with `f 1 = 1` that exchanges
the involutions. -/
def piMapGroup (f : C(G, H)) (h₁ : f 1 = 1) (hf : ∀ g, f (θ.toHom g) = η.toHom (f g)) (a b : ℕ) :
    θ.C2GroupPi a b → η.C2GroupPi a b :=
  HomotopyGroup.map
    (BasedEquivariantMaps.postcomp (θ.spaceMap η f) h₁ (θ.spaceMap_smul η f hf))
    (BasedEquivariantMaps.postcomp_const (θ.spaceMap η f) h₁ _ θ.one_mem_fixedPoints
      η.one_mem_fixedPoints)

end GroupInvolution

/-! ### The colimit -/

/-- A sequence of topological groups with involutions, and continuous maps `G n → G (n + 1)` that
take `1` to `1` and respect the involutions. -/
structure C2StageSystem where
  /-- The groups. -/
  G : ℕ → Type
  /-- They are groups. -/
  [group : ∀ n, Group (G n)]
  /-- They have a topology. -/
  [top : ∀ n, TopologicalSpace (G n)]
  /-- The involutions. -/
  θ : ∀ n, GroupInvolution (G n)
  /-- The maps. -/
  B : ∀ n, C(G n, G (n + 1))
  /-- They take `1` to `1`. -/
  map_one : ∀ n, B n 1 = 1
  /-- They respect the involutions. -/
  map_involution : ∀ n g, B n ((θ n).toHom g) = (θ (n + 1)).toHom (B n g)

namespace C2StageSystem

attribute [instance] C2StageSystem.group C2StageSystem.top

variable (S : C2StageSystem) (a b : ℕ)

/-- The map `π^{C₂}_{a,b}(G n) → π^{C₂}_{a,b}(G (n + 1))`. -/
def step (n : ℕ) : (S.θ n).C2GroupPi a b → (S.θ (n + 1)).C2GroupPi a b :=
  (S.θ n).piMapGroup (S.θ (n + 1)) (S.B n) (S.map_one n) (S.map_involution n) a b

/-- The sequence `π^{C₂}_{a,b}(G 0) → π^{C₂}_{a,b}(G 1) → ⋯`. -/
def sequence : ℕ ⥤ Type :=
  Functor.ofSequence (X := fun n ↦ (S.θ n).C2GroupPi a b) fun n ↦ ↾(S.step a b n)

/-- The homotopy set `π^{C₂}_{a,b}` of the stable group: the colimit of those of the `G n`. -/
def StablePi : Type := Limits.colimit (S.sequence a b)

/-- The map `π^{C₂}_{a,b}(G n) → π^{C₂}_{a,b}(G ∞)`. -/
def toStable (n : ℕ) : (S.θ n).C2GroupPi a b → S.StablePi a b :=
  Limits.colimit.ι (S.sequence a b) n

/-- The maps into the colimit commute with the steps. -/
lemma toStable_step (n : ℕ) (x : (S.θ n).C2GroupPi a b) :
    S.toStable a b (n + 1) (S.step a b n x) = S.toStable a b n x := by
  have h := ConcreteCategory.congr_hom
    (Limits.colimit.w (S.sequence a b) (homOfLE (Nat.le_succ n))) x
  have e : (S.sequence a b).map (homOfLE (Nat.le_succ n)) = ↾(S.step a b n) :=
    Functor.ofSequence_map_homOfLE_succ _ n
  rw [e] at h
  exact h

/-- Every element of the colimit comes from a stage. -/
lemma exists_toStable (y : S.StablePi a b) : ∃ n x, S.toStable a b n x = y :=
  Limits.Types.jointly_surjective' y

/-- Two elements of a stage agree in the colimit exactly if they agree at a later stage. -/
lemma toStable_eq_iff (n : ℕ) (x y : (S.θ n).C2GroupPi a b) :
    S.toStable a b n x = S.toStable a b n y ↔
      ∃ (m : ℕ) (h : n ≤ m), (S.sequence a b).map (homOfLE h) x =
        (S.sequence a b).map (homOfLE h) y := by
  refine (Limits.Types.FilteredColimit.isColimit_eq_iff' (F := S.sequence a b)
    (Limits.colimit.isColimit _) (i := n) x y).trans ?_
  exact ⟨fun ⟨m, f, h⟩ ↦ ⟨m, leOfHom f, h⟩, fun ⟨m, h, e⟩ ↦ ⟨m, homOfLE h, e⟩⟩

/-! For `a - b ≥ 1` the steps are homomorphisms, and the colimit is one of groups. -/

section Group

variable [NeZero (a - b)]

/-- The map `π^{C₂}_{a,b}(G n) → π^{C₂}_{a,b}(G (n + 1))` as a homomorphism, for `a - b ≥ 1`. -/
def stepHom (n : ℕ) : (S.θ n).C2GroupPi a b →* (S.θ (n + 1)).C2GroupPi a b :=
  HomotopyGroup.mapHom _
    (BasedEquivariantMaps.postcomp_const ((S.θ n).spaceMap (S.θ (n + 1)) (S.B n)) (S.map_one n)
      ((S.θ n).spaceMap_smul (S.θ (n + 1)) (S.B n) (S.map_involution n))
      (S.θ n).one_mem_fixedPoints (S.θ (n + 1)).one_mem_fixedPoints)

/-- The homomorphism is the map `step`. -/
lemma stepHom_apply (n : ℕ) (x : (S.θ n).C2GroupPi a b) : S.stepHom a b n x = S.step a b n x := rfl

/-- The sequence of groups `π^{C₂}_{a,b}(G 0) → π^{C₂}_{a,b}(G 1) → ⋯`. -/
def groupSequence : ℕ ⥤ GrpCat.{0} :=
  Functor.ofSequence (X := fun n ↦ GrpCat.of ((S.θ n).C2GroupPi a b)) fun n ↦
    GrpCat.ofHom (S.stepHom a b n)

/-- The group `π^{C₂}_{a,b}` of the stable group, for `a - b ≥ 1`: the colimit in groups. -/
def StableGroup : Type := ↑(GrpCat.FilteredColimits.colimit.{0, 0} (S.groupSequence a b))

/-- $`S.StableGroup a b` is a group, as a colimit of groups. -/
instance : Group (S.StableGroup a b) :=
  inferInstanceAs (Group ↑(GrpCat.FilteredColimits.colimit.{0, 0} (S.groupSequence a b)))

/-- The homomorphism `π^{C₂}_{a,b}(G n) → π^{C₂}_{a,b}(G ∞)`. -/
def toStableGroup (n : ℕ) : (S.θ n).C2GroupPi a b →* S.StableGroup a b :=
  ((GrpCat.FilteredColimits.colimitCocone.{0, 0} (S.groupSequence a b)).ι.app n).hom

/-- Every element of the stable group comes from a stage. -/
lemma exists_toStableGroup (y : S.StableGroup a b) : ∃ n x, S.toStableGroup a b n x = y :=
  Limits.Concrete.isColimit_exists_rep _
    (GrpCat.FilteredColimits.colimitCoconeIsColimit.{0, 0} (S.groupSequence a b)) y

/-- The homomorphisms into the stable group commute with the steps. -/
lemma toStableGroup_step (n : ℕ) (x : (S.θ n).C2GroupPi a b) :
    S.toStableGroup a b (n + 1) (S.step a b n x) = S.toStableGroup a b n x := by
  have h := ConcreteCategory.congr_hom ((GrpCat.FilteredColimits.colimitCocone.{0, 0}
    (S.groupSequence a b)).w (homOfLE (Nat.le_succ n))) x
  have e : (S.groupSequence a b).map (homOfLE (Nat.le_succ n)) = GrpCat.ofHom (S.stepHom a b n) :=
    Functor.ofSequence_map_homOfLE_succ _ n
  rw [e] at h
  exact h

end Group

end C2StageSystem

/-! ### `SU` and `Sp` -/

/-- The block embedding of `SU(n)` commutes with complex conjugation. -/
lemma suBlock_involution (n : ℕ) (A : SU n) :
    suBlock n ((suInvolution n).toHom A) = (suInvolution (n + 1)).toHom (suBlock n A) := by
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  change Matrix.cornerBlockSucc 1 (A.val.map (starRingEnd ℂ)) i j =
    starRingEnd ℂ (Matrix.cornerBlockSucc 1 A.val i j)
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp

/-- The block embedding of `Sp(n)` commutes with conjugation by `i`. -/
lemma spBlock_involution (n : ℕ) (A : CompactSp n) :
    spBlock n ((spInvolution n).toHom A) = (spInvolution (n + 1)).toHom (spBlock n A) := by
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  change Matrix.cornerBlockSucc 1 (A.val.map quaternionInvolution) i j =
    quaternionInvolution ((unitaryBlock _ n A).val i j)
  rw [coe_unitaryBlock_apply]
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp

/-- The groups `SU(n)` with complex conjugation and the block embeddings. -/
def suC2System : C2StageSystem where
  G := SU
  θ := suInvolution
  B := suBlock
  map_one := suBlock_one
  map_involution := suBlock_involution

/-- The groups `Sp(n)` with conjugation by `i` and the block embeddings. -/
def spC2System : C2StageSystem where
  G := CompactSp
  θ := spInvolution
  B := spBlock
  map_one := spBlock_one
  map_involution := spBlock_involution

/-- `π^{C₂}_{a,b}(SU)`, the stable group with complex conjugation. -/
abbrev C2SUStablePi (a b : ℕ) : Type := suC2System.StablePi a b

/-- `π^{C₂}_{a,b}(Sp)`, the stable group with conjugation by `i`. -/
abbrev C2SpStablePi (a b : ℕ) : Type := spC2System.StablePi a b

/-- `π^{C₂}_{a,b}(SU(n)) → π^{C₂}_{a,b}(SU)`, the atlas map `stab_c2su`. -/
def stabC2SU (n a b : ℕ) : C2SUPi n a b → C2SUStablePi a b := suC2System.toStable a b n

/-- `π^{C₂}_{a,b}(Sp(n)) → π^{C₂}_{a,b}(Sp)`, the atlas map `stab_c2sp`. -/
def stabC2Sp (n a b : ℕ) : C2SpPi n a b → C2SpStablePi a b := spC2System.toStable a b n

end AtlasOfSpheres
