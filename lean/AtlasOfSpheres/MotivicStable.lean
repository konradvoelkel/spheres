import AtlasOfSpheres.MotivicSuspensionMap
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# The stable motivic homotopy sheaves of the sphere, `π_{s,w}(𝟙)`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The homotopy sheaf `π_{s,w}(𝟙)` of the motivic sphere spectrum over a scheme `S`, for all integers
`s`, `w` (`motivicStablePi S s w`), as the colimit of the unstable sheaves of the spheres along
the `ℙ¹`-suspension,

`π_{s,w}(𝟙) = colim_n π_{s+2n, w+n}(S^{2n,n})`,

taken in the Nisnevich sheaves of abelian groups on `Sm/S` (`AbSheafOn S`):

* `MotSpaceFtOn.sphereStructureMap S d q : (S¹ ∧ S^{d+q,q}) ∧ 𝔾ₘ ⟶ S^{d+q+2,q+1}`: the
  associativity of the smash product, `(S¹ ∧ (S^d ∧ 𝔾ₘ^{∧q})) ∧ 𝔾ₘ ≅ (S¹ ∧ S^d) ∧ (𝔾ₘ^{∧q} ∧ 𝔾ₘ)`,
  for the spheres `motSphereFt S d q = S^d_s ∧ 𝔾ₘ^{∧q}` on smash powers of the circle
  (`MotivicSpace.lean`; `S^{2n,n} = motSphereFt S n n`, and `motSphere_eq`).
* `stablePiSequence S N m w`: the sequence of presheaves of groups
  `π_{a,b}(S^{2N,N}) ⟶ π_{a+2,b+1}(S^{2N+2,N+1}) ⟶ ⋯` with `a = m + 1 + w`, `b = w`, along the
  suspension maps of the structure maps (`MotSpaceFtOn.motivicSuspension`,
  `MotivicSuspensionMap.lean`).
* The start `N = max(-w, w - s + 2, 0)` (`stablePiStart`) makes the weight `w + N` nonnegative and
  the simplicial degree `s - w + N` at least `2`, so every term is a group that is abelian by
  Eckmann–Hilton (`stablePiWeight_eq`, `stablePiDegree_eq`, `one_le_stablePiDegree`); dropping
  finitely many terms does not change a colimit.
* `abSheafifyFunctor S`: abelianization and Nisnevich sheafification, as a functor
  (`abSheafify` of `MotivicHomotopy.lean` on objects), applied to the sequence; the colimit of the
  sheaves `motivicPiAb (S^{2n,n}) ⋯` is `motivicStablePi S s w`, with the inclusions
  `motivicStablePi.ι`.

`StablePi k s w` of `Core.lean` is the case `S = Spec k`.

## What is and is not proved

Everything the unstable sheaves rest on (`MotivicHomotopy.lean`: the model structure of the
literature, the `𝔾ₘ`-loops of homotopy sheaves as kernels, Eckmann–Hilton) is inherited. The
suspension map on homotopy groups uses a chosen extension `R E ⟶ Ω^{2,1} R E'` to the fibrant
replacement (`MotSpaceFtOn.suspensionLift`), and does not depend on the choice
(`MotSpaceFtOn.motivicSuspension_eq_of_lift`, `MotivicLiftUnique.lean`). The two maps
`π_{n+1}(Map_*(S¹, K)) ⟶ π_{n+2}(K)` and `π_n(hofib) ⟶ ker (π_n Z(𝔾ₘ × -) ⟶ π_n Z)` of
`MotivicLoopsPi.lean` are isomorphisms, so each map of the sequence is the map of `π_{a,b}` that
`R E ⟶ Ω^{2,1} R E'` induces, followed by an isomorphism `π_{a,b}(Ω^{2,1} Z) ≅ π_{a+2,b+1}(Z)`
(`MotSpaceFtOn.motivicSuspension_eq_comp_loopsP1PiIso`): the suspension map
`[S^{a,b}, X] ⟶ [S^{a,b} ∧ S¹ ∧ 𝔾ₘ, X ∧ S¹ ∧ 𝔾ₘ]` of the literature in its adjoint form
(`ℙ¹ ≃ S¹ ∧ 𝔾ₘ` is not used). In addition, not formalized here:

* That the colimit is `[Σ^{s,w} 𝟙, 𝟙]` in the stable motivic homotopy category `SH(S)`, which for
  the sheaves needs compactness of the spheres. Spectra, their homotopy sheaves, the sphere
  spectrum and `SH(S)` (the localization at the `π_{*,*}`-isomorphisms) are in
  `MotivicSpectrum.lean`, where `motivicStablePi` is `π_{s,w}` of the sphere spectrum by
  definition (`motivicStablePi_eq_stablePi_sphere`, `MotSpectrumOn.SH.stablePi_sphere`).
* That the colimit does not depend on the start.

## References

* F. Morel, *𝔸¹-algebraic topology over a field*, LNM 2052 (2012), §6.
* F. Morel, V. Voevodsky, *𝔸¹-homotopy theory of schemes*, Publ. Math. IHÉS 90 (1999).
* J. F. Jardine, *Motivic symmetric spectra*, Doc. Math. 5 (2000).
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

variable (S) in
/-- `abSheafify`, as a functor: the Nisnevich sheaf of abelian groups on `Sm/S` of the
abelianization of a presheaf of groups on the smooth schemes of finite type. -/
def abSheafifyFunctor : ((SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) ⥤ AbSheafOn S :=
  (Functor.whiskeringLeft _ _ _).obj (AffSmSite.toSmFt S).op ⋙
    (Functor.whiskeringRight _ _ _).obj (GrpCat.abelianize ⋙ CommGrpCat.toAddCommGrp) ⋙
    presheafToSheaf (AffSmSite.nisnevichTopology S) AddCommGrpCat.{u} ⋙
    ((AffSmSite.toSm S).sheafPushforwardContinuous AddCommGrpCat.{u}
      (AffSmSite.nisnevichTopology S) (smNisnevichTopology S)).inv

lemma abSheafifyFunctor_obj (P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) :
    (abSheafifyFunctor S).obj P = abSheafify P := rfl

namespace MotSpaceFtOn

variable (S) in
/-- The structure map `(S¹ ∧ S^{d+q,q}) ∧ 𝔾ₘ ⟶ S^{d+q+2,q+1}`: the associativity of the smash
product, `(S¹ ∧ (S^d ∧ 𝔾ₘ^{∧q})) ∧ 𝔾ₘ ≅ (S¹ ∧ S^d) ∧ (𝔾ₘ^{∧q} ∧ 𝔾ₘ)`. -/
def sphereStructureMap (d q : ℕ) :
    (circle S ⊗ motSphereFt S d q) ⊗ gm S ⟶ motSphereFt S (d + 1) (q + 1) where
  app V := (α_ PtSSet.circle (PtSSet.sphere d)
      ((gmSmashPow S q).obj ((SmFtSite.toSm S).op.obj V))).inv ▷
        (gmSpace S).obj ((SmFtSite.toSm S).op.obj V) ≫
    (α_ (PtSSet.circle ⊗ PtSSet.sphere d) ((gmSmashPow S q).obj ((SmFtSite.toSm S).op.obj V))
      ((gmSpace S).obj ((SmFtSite.toSm S).op.obj V))).hom
  naturality V W f := by
    change ((𝟙 PtSSet.circle ⊗ₘ (𝟙 (PtSSet.sphere d) ⊗ₘ
        (gmSmashPow S q).map ((SmFtSite.toSm S).op.map f))) ⊗ₘ
          (gmSpace S).map ((SmFtSite.toSm S).op.map f)) ≫ _ = _ ≫
      (𝟙 (PtSSet.circle ⊗ PtSSet.sphere d) ⊗ₘ ((gmSmashPow S q).map ((SmFtSite.toSm S).op.map f) ⊗ₘ
          (gmSpace S).map ((SmFtSite.toSm S).op.map f)))
    monoidal

end MotSpaceFtOn

open MotSpaceFtOn

variable (S) in
/-- The sequence of presheaves of groups
`π_{a,b}(S^{2N,N}) ⟶ π_{a+2,b+1}(S^{2N+2,N+1}) ⟶ ⋯` for `a = m + 1 + w`, `b = w`. -/
def stablePiSequence (N m w : ℕ) : ℕ ⥤ (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u} :=
  Functor.ofSequence
    (X := fun n ↦ motivicPiPresheaf (motSphereFt S (N + n) (N + n)) (m + n) (w + n))
    fun n ↦ motivicSuspension (sphereStructureMap S (N + n) (N + n)) (m + n) (w + n)

/-- The start `N` of the stabilizing sequence for `π_{s,w}`: the first sphere is `S^{2N,N}`, with
`w + N ≥ 0` and `s - w + N ≥ 2`. -/
def stablePiStart (s w : ℤ) : ℕ := (max (-w) (w - s + 2)).toNat

/-- The simplicial degree at the start, minus one: `s - w + N - 1`. -/
def stablePiDegree (s w : ℤ) : ℕ := (s - w + stablePiStart s w - 1).toNat

/-- The weight at the start: `w + N`. -/
def stablePiWeight (s w : ℤ) : ℕ := (w + stablePiStart s w).toNat

/-- The weight of the terms: `w + N`. -/
lemma stablePiWeight_eq (s w : ℤ) : (stablePiWeight s w : ℤ) = w + stablePiStart s w := by
  unfold stablePiWeight stablePiStart; omega

/-- The first index of the terms: `(m + 1) + (w + N) = s + 2N`. -/
lemma stablePiDegree_eq (s w : ℤ) :
    (stablePiDegree s w : ℤ) + 1 + stablePiWeight s w = s + 2 * stablePiStart s w := by
  unfold stablePiDegree stablePiWeight stablePiStart; omega

/-- The terms are `π_{m+1}` with `m ≥ 1`: abelian groups. -/
lemma one_le_stablePiDegree (s w : ℤ) : 1 ≤ stablePiDegree s w := by
  unfold stablePiDegree stablePiStart; omega

variable (S) in
/-- **The stable motivic homotopy sheaf of the sphere** `π_{s,w}(𝟙) = colim_n π_{s+2n,w+n}(S^{2n,n})`
over `S`, for all integers `s`, `w`: the colimit, in the Nisnevich sheaves of abelian groups on
`Sm/S`, of the sheaves `π_{s+2n,w+n}(S^{2n,n})` (`n ≥ N`, `stablePiStart`) along the `ℙ¹`-suspension.
The file's header says what this rests on. -/
def motivicStablePi (s w : ℤ) : AbSheafOn S :=
  colimit (stablePiSequence S (stablePiStart s w) (stablePiDegree s w) (stablePiWeight s w) ⋙
    abSheafifyFunctor S)

variable (S) in
/-- The inclusion of the `n`-th term, `π_{s+2(N+n),w+N+n}(S^{2(N+n),N+n}) ⟶ π_{s,w}(𝟙)`. -/
def motivicStablePi.ι (s w : ℤ) (n : ℕ) :
    motivicPiAb (motSphereFt S (stablePiStart s w + n) (stablePiStart s w + n))
      (stablePiDegree s w + n) (stablePiWeight s w + n) ⟶ motivicStablePi S s w :=
  colimit.ι (stablePiSequence S (stablePiStart s w) (stablePiDegree s w) (stablePiWeight s w) ⋙
    abSheafifyFunctor S) n

end AtlasOfSpheres
