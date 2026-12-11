import AtlasOfSpheres.MotivicStable
import AtlasOfSpheres.MotivicNaturality

/-!
# The stabilization `π_{a,b}(S^{p,q}) ⟶ π_{a-p,b-q}(𝟙)` of the motivic homotopy sheaves

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The sequence behind `StablePi` (`MotivicStable.lean`) runs through the spheres `S^{2n,n}` only. A
sphere `S^{p,q}` off that diagonal reaches it by suspending with `S¹` alone or with `𝔾ₘ` alone,
so this file takes the `ℙ¹`-suspension map apart:

* `MotSpaceFtOn.circleSuspension σ n w : π_{n+1+w,w}(E) ⟶ π_{n+2+w,w}(E')` for `σ : S¹ ∧ E ⟶ E'`:
  the map that an extension `R E ⟶ Ω R E'` of the adjoint of `σ` induces
  (`MotSpaceFtOn.circleSuspensionLift`), followed by `π_{n+1}(Ω W) ≅ π_{n+2}(W)`
  (`MotSpaceFtOn.loopsPiMap`).
* `MotSpaceFtOn.gmSuspension σ n w : π_{n+1+w,w}(E) ⟶ π_{n+1+(w+1),w+1}(E')` for
  `σ : E ∧ 𝔾ₘ ⟶ E'`: the map that an extension `R E ⟶ hofib (R E'(𝔾ₘ × -) ⟶ R E')` of the adjoint
  of `σ` induces (`MotSpaceFtOn.gmSuspensionLift`), followed by
  `π_{n+1}(hofib) ≅ ker (π_{n+1} R E'(𝔾ₘ × -) ⟶ π_{n+1} R E')` (`MotSpaceFtOn.gmFiberPiMap`).
* `MotSpaceFtOn.motivicSuspension_eq_circle_comp_gm`: **the `ℙ¹`-suspension map of
  `(φ ▷ 𝔾ₘ) ≫ ψ` is the simplicial suspension of `φ` followed by the `𝔾ₘ`-suspension of `ψ`**
  (two extensions to the fibrant replacement agree on homotopy groups, `MotivicLiftUnique.lean`).
  For the spheres: `MotSpaceFtOn.motivicSuspension_sphereStructureMap`, with the structure maps
  `MotSpaceFtOn.sphereCircleMap : S¹ ∧ S^{d+q,q} ⟶ S^{d+1+q,q}` and
  `MotSpaceFtOn.sphereGmMap : S^{d+q,q} ∧ 𝔾ₘ ⟶ S^{d+q+1,q+1}`, both an associativity of the smash
  product.
* `motivicStabilization S d q n b s w : π_{n+1+b,b}(S^{d+q,q}) ⟶ π_{s,w}(𝟙)` for
  `s - w = n + 1 - d` and `w = b - q`: **the stabilization**. It suspends `M - d` times by `S¹`,
  then `M - q` times by `𝔾ₘ`, to the term `π_{s+2M,w+M}(S^{2M,M})` of the sequence of `π_{s,w}`
  (`M = motivicStabIndex`, at least the start of that sequence, `d` and `q`), sheafifies and
  includes the term into the colimit. `motivicStab` of `Core.lean` is its map on the sections
  over `Spec k`, the atlas map `stab_motivic`.

## What is and is not proved

A definition, with the one comparison above. Not formalized: that the stabilization does not
depend on the term it goes through (it is compatible with the maps of the sequence by
`motivicSuspension_sphereStructureMap` only when both suspensions are applied in this order:
that the simplicial and the `𝔾ₘ`-suspension commute is not proved), nor on the order of the
suspension coordinates, a convention that injectivity, surjectivity and bijectivity do not see.
What the unstable sheaves and `StablePi` rest on is inherited (`MotivicHomotopy.lean`,
`MotivicStable.lean`). No statement about the stabilization is proved: the `ℙ¹`-Freudenthal
theorem of Asok–Bachmann–Hopkins is stated in `Maps.lean`, with `sorry`.
-/

universe u
open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AtlasOfSpheres
variable {S : Scheme.{u}}
namespace CatAux
variable {C : Type*} [Category C]

lemma comp_square {A B D E F G : C} (f : A ⟶ B) (g : B ⟶ D) (a : D ⟶ E) (b : E ⟶ F)
    (a' : B ⟶ G) (c : G ⟶ E) (h : g ≫ a = a' ≫ c) :
    (f ≫ g) ≫ a ≫ b = (f ≫ a') ≫ c ≫ b := by
  rw [Category.assoc, Category.assoc, reassoc_of% h]

end CatAux

namespace MotSpaceFtOn
open SPsh PtSSet CatAux

/-! ### The two suspensions, one at a time -/

/-- The map `R E ⟶ Ω R E'` of a map `σ : S¹ ∧ E ⟶ E'`. -/
def circleSuspensionLift {E E' : MotSpaceFtOn S} (σ : circle S ⊗ E ⟶ E') :
    E.fibrantReplacement ⟶ (loops S).obj E'.fibrantReplacement :=
  fibrantReplacementLift E _
    (isMotivicFibrant_mapsFrom _ _ (isMotivicFibrant_fibrantReplacement E'))
    (curryConst _ (σ ≫ E'.toFibrantReplacement))

lemma toFibrantReplacement_circleSuspensionLift {E E' : MotSpaceFtOn S} (σ : circle S ⊗ E ⟶ E') :
    E.toFibrantReplacement ≫ circleSuspensionLift σ =
      curryConst _ (σ ≫ E'.toFibrantReplacement) :=
  toFibrantReplacement_lift _ _ _ _

/-- The map `R E ⟶ hofib (R E'(𝔾ₘ × -) ⟶ R E')` of a map `σ : E ∧ 𝔾ₘ ⟶ E'`. -/
def gmSuspensionLift {E E' : MotSpaceFtOn S} (σ : E ⊗ gm S ⟶ E') :
    E.fibrantReplacement ⟶ gmHomotopyFiber E'.fibrantReplacement :=
  fibrantReplacementLift E _
    (isMotivicFibrant_gmHomotopyFiber _ (isMotivicFibrant_fibrantReplacement E'))
    (gmHomotopyFiberLift (gmAdjoint (σ ≫ E'.toFibrantReplacement)) (gmAdjoint_gmRestrict _))

lemma toFibrantReplacement_gmSuspensionLift {E E' : MotSpaceFtOn S} (σ : E ⊗ gm S ⟶ E') :
    E.toFibrantReplacement ≫ gmSuspensionLift σ =
      gmHomotopyFiberLift (gmAdjoint (σ ≫ E'.toFibrantReplacement)) (gmAdjoint_gmRestrict _) :=
  toFibrantReplacement_lift _ _ _ _

/-- The simplicial suspension map `π_{n+1+w, w}(E) ⟶ π_{n+2+w, w}(E')` of a map
`σ : S¹ ∧ E ⟶ E'`, on the presheaves of groups. -/
def circleSuspension {E E' : MotSpaceFtOn S} (σ : circle S ⊗ E ⟶ E') (n w : ℕ) :
    motivicPiPresheaf E n w ⟶ motivicPiPresheaf E' (n + 1) w :=
  eqToHom (motivicPiPresheaf_eq E n w) ≫
    gmLoopsIterMap w (piGrpMap (circleSuspensionLift σ) n ≫ loopsPiMap E'.fibrantReplacement n) ≫
      eqToHom (motivicPiPresheaf_eq E' (n + 1) w).symm

/-- The `𝔾ₘ`-suspension map `π_{n+1+w, w}(E) ⟶ π_{n+1+(w+1), w+1}(E')` of a map
`σ : E ∧ 𝔾ₘ ⟶ E'`, on the presheaves of groups. -/
def gmSuspension {E E' : MotSpaceFtOn S} (σ : E ⊗ gm S ⟶ E') (n w : ℕ) :
    motivicPiPresheaf E n w ⟶ motivicPiPresheaf E' n (w + 1) :=
  eqToHom (motivicPiPresheaf_eq E n w) ≫
    gmLoopsIterMap w (piGrpMap (gmSuspensionLift σ) n ≫ gmFiberPiMap E'.fibrantReplacement n) ≫
      eqToHom (motivicPiPresheaf_eq E' n (w + 1)).symm

/-- The two extensions `R E ⟶ Ω^{2,1} R E'` of the adjoint of `(φ ▷ 𝔾ₘ) ≫ ψ`. -/
lemma toFibrantReplacement_circle_gm_lift {E E'' E' : MotSpaceFtOn S} (φ : circle S ⊗ E ⟶ E'')
    (ψ : E'' ⊗ gm S ⟶ E') :
    E.toFibrantReplacement ≫ circleSuspensionLift φ ≫ (loops S).map (gmSuspensionLift ψ) =
      E.toFibrantReplacement ≫ suspensionLift (φ ▷ gm S ≫ ψ) := by
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (loops S).map (gmSuspensionLift ψ))
      (toFibrantReplacement_circleSuspensionLift φ))).trans ?_
  refine ((curryConst_comp _ _ _).symm.trans (congrArg (curryConst _) ?_)).trans
    (toFibrantReplacement_suspensionLift _).symm
  refine (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·)
    (toFibrantReplacement_gmSuspensionLift ψ)).trans ?_)
  refine (comp_gmHomotopyFiberLift φ _ _).trans ?_
  refine (gmHomotopyFiberLift_congr ((whiskerRight_comp_gmAdjoint φ _).symm.trans
    (congrArg gmAdjoint (Category.assoc _ _ _).symm)) _)

/-- **The `ℙ¹`-suspension map is the simplicial suspension followed by the `𝔾ₘ`-suspension.** -/
theorem motivicSuspension_eq_circle_comp_gm {E E'' E' : MotSpaceFtOn S} (φ : circle S ⊗ E ⟶ E'')
    (ψ : E'' ⊗ gm S ⟶ E') (n w : ℕ) :
    motivicSuspension (φ ▷ gm S ≫ ψ) n w = circleSuspension φ n w ≫ gmSuspension ψ (n + 1) w := by
  have h1 : piGrpMap (suspensionLift (φ ▷ gm S ≫ ψ)) n =
      piGrpMap (circleSuspensionLift φ) n ≫ piGrpMap ((loops S).map (gmSuspensionLift ψ)) n :=
    (piGrpMap_eq_of_toFibrantReplacement_comp_eq _ _
      (toFibrantReplacement_circle_gm_lift φ ψ).symm n).trans (piGrpMap_comp _ _ n)
  have h2 : suspensionPiMap (φ ▷ gm S ≫ ψ) n =
      (piGrpMap (circleSuspensionLift φ) n ≫ loopsPiMap E''.fibrantReplacement n) ≫
        (piGrpMap (gmSuspensionLift ψ) (n + 1) ≫ gmFiberPiMap E'.fibrantReplacement (n + 1)) :=
    (congrArg (· ≫ loopsP1PiMap E'.fibrantReplacement n) h1).trans
      (comp_square _ _ _ _ _ _ (loopsPiMap_natural (gmSuspensionLift ψ) n))
  exact ((congrArg (fun m ↦ eqToHom (motivicPiPresheaf_eq E n w) ≫ gmLoopsIterMap w m ≫
      eqToHom (motivicPiPresheaf_eq E' (n + 1) (w + 1)).symm) h2).trans
    (eqToHom_conj_comp (motivicPiPresheaf_eq E n w) (motivicPiPresheaf_eq E'' (n + 1) w)
      (motivicPiPresheaf_eq E' (n + 1) (w + 1)) (gmLoopsIterMap_comp w _ _).symm).symm)


/-! ### The suspensions of the spheres -/

variable (S) in
/-- `S¹ ∧ S^{d+q,q} ⟶ S^{d+1+q,q}`: the associativity `S¹ ∧ (S^d ∧ 𝔾ₘ^{∧q}) ≅ (S¹ ∧ S^d) ∧ 𝔾ₘ^{∧q}`. -/
def sphereCircleMap (d q : ℕ) : circle S ⊗ motSphereFt S d q ⟶ motSphereFt S (d + 1) q where
  app V := (α_ PtSSet.circle (PtSSet.sphere d)
    ((gmSmashPow S q).obj ((SmFtSite.toSm S).op.obj V))).inv
  naturality V W f := by
    change (𝟙 PtSSet.circle ⊗ₘ (𝟙 (PtSSet.sphere d) ⊗ₘ
        (gmSmashPow S q).map ((SmFtSite.toSm S).op.map f))) ≫ _ = _ ≫
      (𝟙 (PtSSet.circle ⊗ PtSSet.sphere d) ⊗ₘ (gmSmashPow S q).map ((SmFtSite.toSm S).op.map f))
    monoidal

variable (S) in
/-- `S^{d+q,q} ∧ 𝔾ₘ ⟶ S^{d+q+1,q+1}`: the associativity
`(S^d ∧ 𝔾ₘ^{∧q}) ∧ 𝔾ₘ ≅ S^d ∧ (𝔾ₘ^{∧q} ∧ 𝔾ₘ)`. -/
def sphereGmMap (d q : ℕ) : motSphereFt S d q ⊗ gm S ⟶ motSphereFt S d (q + 1) where
  app V := (α_ (PtSSet.sphere d) ((gmSmashPow S q).obj ((SmFtSite.toSm S).op.obj V))
    ((gmSpace S).obj ((SmFtSite.toSm S).op.obj V))).hom
  naturality V W f := by
    change ((𝟙 (PtSSet.sphere d) ⊗ₘ (gmSmashPow S q).map ((SmFtSite.toSm S).op.map f)) ⊗ₘ
        (gmSpace S).map ((SmFtSite.toSm S).op.map f)) ≫ _ = _ ≫
      (𝟙 (PtSSet.sphere d) ⊗ₘ ((gmSmashPow S q).map ((SmFtSite.toSm S).op.map f) ⊗ₘ
        (gmSpace S).map ((SmFtSite.toSm S).op.map f)))
    monoidal

/-- The structure map of the sphere spectrum is the simplicial one followed by the `𝔾ₘ`-one. -/
lemma sphereStructureMap_eq (d q : ℕ) :
    sphereStructureMap S d q = sphereCircleMap S d q ▷ gm S ≫ sphereGmMap S (d + 1) q :=
  NatTrans.ext (funext fun _ ↦ rfl)

/-- **The maps of the sequence behind `StablePi` are the simplicial suspension followed by the
`𝔾ₘ`-suspension.** -/
theorem motivicSuspension_sphereStructureMap (d q n w : ℕ) :
    motivicSuspension (sphereStructureMap S d q) n w =
      circleSuspension (sphereCircleMap S d q) n w ≫
        gmSuspension (sphereGmMap S (d + 1) q) (n + 1) w :=
  (congrArg (fun σ ↦ motivicSuspension σ n w) (sphereStructureMap_eq d q)).trans
    (motivicSuspension_eq_circle_comp_gm _ _ n w)

variable (S) in
/-- The `k`-fold simplicial suspension `π_{n+1+w,w}(S^{d+q,q}) ⟶ π_{n+k+1+w,w}(S^{d+k+q,q})`. -/
def sphereCircleSuspensionIter (d q n w : ℕ) : ∀ k : ℕ,
    motivicPiPresheaf (motSphereFt S d q) n w ⟶
      motivicPiPresheaf (motSphereFt S (d + k) q) (n + k) w
  | 0 => 𝟙 _
  | k + 1 => sphereCircleSuspensionIter d q n w k ≫
      circleSuspension (sphereCircleMap S (d + k) q) (n + k) w

variable (S) in
/-- The `l`-fold `𝔾ₘ`-suspension `π_{n+1+w,w}(S^{d+q,q}) ⟶ π_{n+1+w+l,w+l}(S^{d+q+l,q+l})`. -/
def sphereGmSuspensionIter (d q n w : ℕ) : ∀ l : ℕ,
    motivicPiPresheaf (motSphereFt S d q) n w ⟶
      motivicPiPresheaf (motSphereFt S d (q + l)) n (w + l)
  | 0 => 𝟙 _
  | l + 1 => sphereGmSuspensionIter d q n w l ≫
      gmSuspension (sphereGmMap S d (q + l)) n (w + l)

end MotSpaceFtOn

open MotSpaceFtOn

/-! ### The stabilization -/

/-- The sphere `S^{2M,M}` that the stabilization of `π_{*,*}(S^{d+q,q})` to `π_{s,w}` goes
through: `M` is at least the start of the sequence of `π_{s,w}`, `d` and `q`. -/
def motivicStabIndex (d q : ℕ) (s w : ℤ) : ℕ := max (stablePiStart s w) (max d q)

theorem motivicStab_indices (d q n b : ℕ) (s w : ℤ) (hs : (n : ℤ) + 1 - d = s - w)
    (hw : (b : ℤ) - q = w) :
    let M := motivicStabIndex d q s w
    d + (M - d) = stablePiStart s w + (M - stablePiStart s w) ∧
      q + (M - q) = stablePiStart s w + (M - stablePiStart s w) ∧
      n + (M - d) = stablePiDegree s w + (M - stablePiStart s w) ∧
      b + (M - q) = stablePiWeight s w + (M - stablePiStart s w) := by
  have h1 := stablePiWeight_eq s w
  have h2 := stablePiDegree_eq s w
  simp only [motivicStabIndex]
  omega

variable (S) in
/-- **The stabilization on the presheaves of groups**: `π_{n+1+b,b}(S^{d+q,q})` to the term
`π_{s+2M,w+M}(S^{2M,M})` of the sequence of `π_{s,w}`, for `s - w = n + 1 - d` and `w = b - q`:
`M - d` simplicial suspensions, then `M - q` suspensions by `𝔾ₘ` (`M = motivicStabIndex`). -/
def motivicStabPresheaf (d q n b : ℕ) (s w : ℤ) (hs : (n : ℤ) + 1 - d = s - w)
    (hw : (b : ℤ) - q = w) :
    motivicPiPresheaf (motSphereFt S d q) n b ⟶
      (stablePiSequence S (stablePiStart s w) (stablePiDegree s w) (stablePiWeight s w)).obj
        (motivicStabIndex d q s w - stablePiStart s w) :=
  sphereCircleSuspensionIter S d q n b (motivicStabIndex d q s w - d) ≫
    sphereGmSuspensionIter S (d + (motivicStabIndex d q s w - d)) q
      (n + (motivicStabIndex d q s w - d)) b (motivicStabIndex d q s w - q) ≫
    eqToHom (by
      obtain ⟨h1, h2, h3, h4⟩ := motivicStab_indices d q n b s w hs hw
      change motivicPiPresheaf (motSphereFt S _ _) _ _ = motivicPiPresheaf (motSphereFt S _ _) _ _
      rw [h1, h2, h3, h4])

variable (S) in
/-- **The stabilization** `π_{a,b}(S^{p,q}) ⟶ π_{s,w}(𝟙)` of the motivic homotopy sheaves, for
`d = p - q`, `n = a - b - 1`, `s - w = n + 1 - d` and `w = b - q`: the suspensions of
`motivicStabPresheaf`, sheafified, followed by the inclusion into the colimit. -/
def motivicStabilization (d q n b : ℕ) (s w : ℤ) (hs : (n : ℤ) + 1 - d = s - w)
    (hw : (b : ℤ) - q = w) : motivicPiAb (motSphereFt S d q) n b ⟶ motivicStablePi S s w :=
  (abSheafifyFunctor S).map (motivicStabPresheaf S d q n b s w hs hw) ≫
    colimit.ι (stablePiSequence S (stablePiStart s w) (stablePiDegree s w) (stablePiWeight s w) ⋙
      abSheafifyFunctor S) (motivicStabIndex d q s w - stablePiStart s w)

variable (S) in
/-- The stabilization on the sections over the base `S`. -/
def motivicStabilizationSections (d q n b : ℕ) (s w : ℤ) (hs : (n : ℤ) + 1 - d = s - w)
    (hw : (b : ℤ) - q = w) :
    (motivicPiAb (motSphereFt S d q) n b).obj.obj (op (smBase S)) →+
      (motivicStablePi S s w).obj.obj (op (smBase S)) :=
  ((motivicStabilization S d q n b s w hs hw).hom.app (op (smBase S))).hom

end AtlasOfSpheres
