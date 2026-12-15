import AtlasOfSpheres.KanPiComm
import AtlasOfSpheres.MotivicNaturality
import AtlasOfSpheres.MotivicStable

/-!
# Multiplication by `η`, and the homotopy sheaves of the `η`-periodic sphere

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The homotopy sheaf `π_m(𝟙[η⁻¹])` of the motivic sphere spectrum over a scheme `S` with the Hopf map
`η` inverted, for every integer `m` (`etaPeriodicPi S m`), as a colimit of unstable sheaves of
spheres,

`π_m(𝟙[η⁻¹]) = colim_j π_{m+j,j}(𝟙)`, along `η : π_{m+j,j}(𝟙) ⟶ π_{m+j+1,j+1}(𝟙)`.

* `SmFtSite.gmMul`: the multiplication `𝔾ₘ × (𝔾ₘ × V) ⟶ 𝔾ₘ × V` of TauCeti's group scheme
  `𝔾_{m,S}`, natural in `V`, with both unit laws (`gmUnit_gmMul`, `gmProd_gmUnit_gmMul`).
* `etaMap : P_{-1} ⟶ P_{-2}` for a presheaf `P` of commutative groups, where `P_{-1}` is
  `gmLoops P`: `x ↦ μ^* x - p₁^* x - p₂^* x`, for the multiplication `μ` and the two projections
  `p₁ (a, (b, v)) = (a, v)`, `p₂ (a, (b, v)) = (b, v)`. It lands in the double kernel because `x`
  is trivial along the unit section, and is a homomorphism because `P` is commutative.
* `isCommPresheaf_motivicPiPresheaf`: the presheaves behind `π_{n+1+w, w}(X)` are commutative for
  `n ≥ 1`, by the commutativity of `π_{n+1}` of a Kan complex (`KanPiComm.lean`).
* `MotSpaceFtOn.motivicEta`: `η : π_{a,b}(X) ⟶ π_{a+1,b+1}(X)` for `b ≥ 1` and `a ≥ b + 2`, on the
  presheaves: `etaMap` in the outermost `𝔾ₘ`-coordinate (`etaIter`, `etaIter_eq`). It is natural in
  `X` (`motivicPiPresheafMap_motivicEta`) and **commutes with the suspension map**
  (`motivicSuspension_motivicEta`), which puts its new `𝔾ₘ`-coordinate innermost.
* `etaPeriodicSequence`, `etaPeriodicPi`: the `j`-th term is `π_{m+M+w, w}(S^{2M,M})` with
  `M = N + j` and `w = 2j + 1`; the step is the `ℙ¹`-suspension (`M` and `w` grow by one) followed
  by `η` (`w` grows by one). The start `N = max (2 - m) 0` (`etaPeriodicStart`) makes the simplicial
  degree `m + M` at least `2`. The colimit is taken after `abSheafifyFunctor S`, as for
  `motivicStablePi`.

`EtaPeriodicPi k m` of `Core.lean` is the case `S = Spec k`.

## What is and is not proved

Everything the unstable sheaves and the suspension maps rest on (`MotivicHomotopy.lean`,
`MotivicStable.lean`) is inherited. In addition, not formalized here:

* That `etaMap` is the multiplication by the Hopf map `η : S¹ ∧ 𝔾ₘ ∧ 𝔾ₘ ⟶ S¹ ∧ 𝔾ₘ`. The reason is
  the Hopf construction: the suspension of `𝔾ₘ × 𝔾ₘ` splits, and on the summand `S¹ ∧ 𝔾ₘ ∧ 𝔾ₘ` the
  map is `Σμ - Σp₁ - Σp₂`, up to a sign. A sign does not change the colimit. No map of spaces is
  built here.
* That the colimit is `π_m` of the spectrum `𝟙[η⁻¹]`, the colimit of `𝟙 ⟶ S^{-1,-1} ⟶ ⋯` along `η`
  in `SH(S)`, which needs compactness of the spheres, as for `motivicStablePi`.
* That the colimit of the sequence is the colimit over `j` of `motivicStablePi S (m + j) j`. It is
  the diagonal of the double sequence in the directions suspension and `η`, whose squares
  commute by `motivicSuspension_motivicEta`. The map `η` on `motivicStablePi` itself is not built.
* That the colimit does not depend on the start.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-! ### The multiplication of `𝔾ₘ` -/

section Mul

variable {T T' X Y : Scheme.{u}} (fX : X ⟶ S) (fY : Y ⟶ S)

/-- The product of two `T`-points of `𝔾ₘ` over `S`, for the group scheme structure of
`TauCeti.GroupScheme.Gm S`. -/
def gmMulPt (a b : T ⟶ (gmScheme S).left) (h : a ≫ (gmScheme S).hom = b ≫ (gmScheme S).hom) :
    T ⟶ (gmScheme S).left :=
  pullback.lift a b h ≫ (MonObj.mul (X := gmScheme S)).left

lemma gmMulPt_eq (a b : T ⟶ (gmScheme S).left)
    (h : a ≫ (gmScheme S).hom = b ≫ (gmScheme S).hom) :
    gmMulPt a b h = (CartesianMonoidalCategory.lift
      (Over.homMk a : Over.mk (a ≫ (gmScheme S).hom) ⟶ gmScheme S) (Over.homMk b h.symm) ≫
        MonObj.mul).left := rfl

@[reassoc (attr := simp)]
lemma gmMulPt_hom (a b : T ⟶ (gmScheme S).left)
    (h : a ≫ (gmScheme S).hom = b ≫ (gmScheme S).hom) :
    gmMulPt a b h ≫ (gmScheme S).hom = a ≫ (gmScheme S).hom :=
  (congrArg (· ≫ (gmScheme S).hom) (gmMulPt_eq a b h)).trans (Over.w _)

lemma comp_gmMulPt (g : T' ⟶ T) (a b : T ⟶ (gmScheme S).left)
    (h : a ≫ (gmScheme S).hom = b ≫ (gmScheme S).hom) :
    g ≫ gmMulPt a b h = gmMulPt (g ≫ a) (g ≫ b) (by simp [h]) := by
  unfold gmMulPt
  rw [← Category.assoc]
  congr 1
  apply pullback.hom_ext <;> simp

/-- `1 · b = b`. -/
lemma gmMulPt_one_left (f : T ⟶ S) (b : T ⟶ (gmScheme S).left)
    (h : (f ≫ gmE S) ≫ (gmScheme S).hom = b ≫ (gmScheme S).hom) :
    gmMulPt (f ≫ gmE S) b h = b := by
  have hf : f = b ≫ (gmScheme S).hom := by simpa using h
  subst hf
  exact congrArg CommaMorphism.left (MonObj.lift_comp_one_left
    (Over.homMk (b ≫ (gmScheme S).hom) : Over.mk (b ≫ (gmScheme S).hom) ⟶ 𝟙_ (Over S))
    (Over.homMk b : Over.mk (b ≫ (gmScheme S).hom) ⟶ gmScheme S))

/-- `a · 1 = a`. -/
lemma gmMulPt_one_right (f : T ⟶ S) (a : T ⟶ (gmScheme S).left)
    (h : a ≫ (gmScheme S).hom = (f ≫ gmE S) ≫ (gmScheme S).hom) :
    gmMulPt a (f ≫ gmE S) h = a := by
  have hf : f = a ≫ (gmScheme S).hom := by simpa using h.symm
  subst hf
  exact congrArg CommaMorphism.left (MonObj.lift_comp_one_right
    (Over.homMk a : Over.mk (a ≫ (gmScheme S).hom) ⟶ gmScheme S)
    (Over.homMk (a ≫ (gmScheme S).hom) : Over.mk (a ≫ (gmScheme S).hom) ⟶ 𝟙_ (Over S)))

/-- `𝔾ₘ × (𝔾ₘ × X) ⟶ 𝔾ₘ × X`, `(a, (b, v)) ↦ (a b, v)`. -/
def gmMulMap : pullback (gmScheme S).hom (pullback.snd (gmScheme S).hom fX ≫ fX) ⟶
    pullback (gmScheme S).hom fX :=
  pullback.lift
    (gmMulPt (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
      (by rw [pullback.condition, Category.assoc, pullback.condition]))
    (pullback.snd _ _ ≫ pullback.snd _ _)
    (by rw [gmMulPt_hom, pullback.condition, Category.assoc])

@[reassoc (attr := simp)]
lemma gmMulMap_snd : gmMulMap fX ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pullback.snd _ _ := by
  simp [gmMulMap]

@[reassoc]
lemma gmMulMap_fst : gmMulMap fX ≫ pullback.fst _ _ =
    gmMulPt (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
      (by rw [pullback.condition, Category.assoc, pullback.condition]) := by
  simp [gmMulMap]

lemma gmMulMap_naturality (g : X ⟶ Y) (w : g ≫ fY = fX) :
    gmMap (pullback.snd (gmScheme S).hom fX ≫ fX) (pullback.snd (gmScheme S).hom fY ≫ fY)
      (gmMap fX fY g w) (by rw [gmMap_snd_assoc, w]) ≫ gmMulMap fY =
        gmMulMap fX ≫ gmMap fX fY g w := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, gmMap_fst, gmMulMap_fst, gmMulMap_fst, comp_gmMulPt]
    congr 1 <;> simp
  · simp

/-- `1 · b = b` for `gmMulMap`: the unit section of the outer factor. -/
lemma gmSec_gmMulMap :
    gmSec (pullback.snd (gmScheme S).hom fX ≫ fX) ≫ gmMulMap fX = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, gmMulMap_fst, comp_gmMulPt, Category.id_comp]
    simp only [gmSec_fst, gmSec_snd_assoc]
    exact gmMulPt_one_left _ _ _
  · simp

/-- `a · 1 = a` for `gmMulMap`: the unit section of the inner factor. -/
lemma gmMap_gmSec_gmMulMap :
    gmMap fX (pullback.snd (gmScheme S).hom fX ≫ fX) (gmSec fX) (gmSec_snd_assoc _ _) ≫
      gmMulMap fX = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, gmMulMap_fst, comp_gmMulPt, Category.id_comp]
    simp only [gmMap_fst, gmMap_snd_assoc, gmSec_fst]
    simp only [← Category.assoc]
    exact gmMulPt_one_right _ _ _
  · simp

end Mul

variable (S) in
/-- The multiplication `𝔾ₘ × (𝔾ₘ × V) ⟶ 𝔾ₘ × V`, `(a, (b, v)) ↦ (a b, v)`, natural in `V`. -/
def SmFtSite.gmMul : SmFtSite.gmProd S ⋙ SmFtSite.gmProd S ⟶ SmFtSite.gmProd S where
  app V := SmFtSite.homMk (gmMulMap V.str) (gmMulMap_snd_assoc _ _)
  naturality V W f := SmFtSite.hom_ext
    (gmMulMap_naturality V.str W.str f.hom.left (MorphismProperty.Over.w f.hom))

lemma SmFtSite.gmUnit_gmMul (V : SmFtSite S) :
    (SmFtSite.gmUnit S).app ((SmFtSite.gmProd S).obj V) ≫ (SmFtSite.gmMul S).app V = 𝟙 _ :=
  SmFtSite.hom_ext (gmSec_gmMulMap V.str)

lemma SmFtSite.gmProd_gmUnit_gmMul (V : SmFtSite S) :
    (SmFtSite.gmProd S).map ((SmFtSite.gmUnit S).app V) ≫ (SmFtSite.gmMul S).app V = 𝟙 _ :=
  SmFtSite.hom_ext (gmMap_gmSec_gmMulMap V.str)

/-! ### Presheaves of commutative groups -/

/-- The values of a presheaf of groups are commutative. -/
def IsCommPresheaf (P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) : Prop :=
  ∀ (V : (SmFtSite S)ᵒᵖ) (a b : P.obj V), a * b = b * a

lemma IsCommPresheaf.gmLoops {P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}} (hP : IsCommPresheaf P) :
    IsCommPresheaf (gmLoops P) :=
  fun _ a b ↦ Subtype.ext (hP _ a.1 b.1)

lemma IsCommPresheaf.gmLoops_iterate : ∀ (w : ℕ) {P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}}
    (_ : IsCommPresheaf P), IsCommPresheaf (AtlasOfSpheres.gmLoops^[w] P)
  | 0, _, h => h
  | w + 1, _, h => IsCommPresheaf.gmLoops_iterate w h.gmLoops

/-- `π_{n+1}` of an objectwise Kan simplicial presheaf is commutative for `n ≥ 1`. -/
lemma isCommPresheaf_piGrp (Y : SPsh S) [∀ V, SSet.KanComplex (Y.obj V)] (y : Y.BasePoint) {n : ℕ}
    (hn : 1 ≤ n) : IsCommPresheaf (SPsh.piGrp Y y n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact fun V a b ↦ KanPiComm.mul_comm (X := Y.obj V) (x := y.pt V) a b

/-- The presheaf behind `π_{n+1+w, w}(X)` is commutative for `n ≥ 1`. -/
theorem isCommPresheaf_motivicPiPresheaf (X : MotSpaceFtOn S) {n : ℕ} (hn : 1 ≤ n) (w : ℕ) :
    IsCommPresheaf (motivicPiPresheaf X n w) :=
  IsCommPresheaf.gmLoops_iterate w (isCommPresheaf_piGrp _ _ hn)

/-! ### Multiplication by `η` on the `𝔾ₘ`-loops -/

section Eta

variable (P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u})

/-- The restriction of a presheaf of groups along a map of the site. -/
def res {U V : SmFtSite S} (f : U ⟶ V) : P.obj (op V) →* P.obj (op U) := (P.map f.op).hom

lemma res_res {U V W : SmFtSite S} (f : U ⟶ V) (g : V ⟶ W) {h : U ⟶ W} (e : f ≫ g = h)
    (x : P.obj (op W)) : res P f (res P g x) = res P h x := by
  subst e
  exact (congrArg (fun t ↦ t.hom x) (P.map_comp g.op f.op)).symm

lemma res_id {V : SmFtSite S} (x : P.obj (op V)) : res P (𝟙 V) x = x :=
  congrArg (fun t ↦ t.hom x) (P.map_id (op V))

/-- `𝔾ₘ × V`. -/
abbrev gmX (V : SmFtSite S) : SmFtSite S := (SmFtSite.gmProd S).obj V

/-- The multiplication `𝔾ₘ × (𝔾ₘ × V) ⟶ 𝔾ₘ × V`, `(a, (b, v)) ↦ (a b, v)`. -/
def gmμ (V : SmFtSite S) : gmX (gmX V) ⟶ gmX V := (SmFtSite.gmMul S).app V

/-- The projection `𝔾ₘ × (𝔾ₘ × V) ⟶ 𝔾ₘ × V`, `(a, (b, v)) ↦ (a, v)`. -/
def gmPr₁ (V : SmFtSite S) : gmX (gmX V) ⟶ gmX V :=
  (SmFtSite.gmProd S).map ((SmFtSite.gmProj S).app V)

/-- The projection `𝔾ₘ × (𝔾ₘ × V) ⟶ 𝔾ₘ × V`, `(a, (b, v)) ↦ (b, v)`. -/
def gmPr₂ (V : SmFtSite S) : gmX (gmX V) ⟶ gmX V := (SmFtSite.gmProj S).app (gmX V)

/-- The element `μ^* x · (p₁^* x)⁻¹ · (p₂^* x)⁻¹` of `P(𝔾ₘ × (𝔾ₘ × V))`, for `x` in `P(𝔾ₘ × V)`:
`μ (a, (b, v)) = (a b, v)`, `p₁ (a, (b, v)) = (a, v)`, `p₂ (a, (b, v)) = (b, v)`. -/
def etaElt (V : SmFtSite S) (x : P.obj (op (gmX V))) : P.obj (op (gmX (gmX V))) :=
  res P (gmμ V) x * (res P (gmPr₁ V) x)⁻¹ * (res P (gmPr₂ V) x)⁻¹

/-- The pullback of `etaElt` along a map `g` to `𝔾ₘ × (𝔾ₘ × V)`. -/
lemma res_etaElt {U V : SmFtSite S} (g : U ⟶ gmX (gmX V)) {gμ g₁ g₂ : U ⟶ gmX V}
    (hμ : g ≫ gmμ V = gμ) (h₁ : g ≫ gmPr₁ V = g₁) (h₂ : g ≫ gmPr₂ V = g₂) (x : P.obj (op (gmX V))) :
    res P g (etaElt P V x) = res P gμ x * (res P g₁ x)⁻¹ * (res P g₂ x)⁻¹ := by
  unfold etaElt
  rw [map_mul, map_mul, map_inv, map_inv, res_res P _ _ hμ, res_res P _ _ h₁, res_res P _ _ h₂]

variable {P}

/-- An element that restricts to `1` along the unit section does so along `𝔾ₘ × V ⟶ V ⟶ 𝔾ₘ × V`. -/
lemma res_gmProj_gmUnit {V : SmFtSite S} {x : P.obj (op (gmX V))}
    (hx : res P ((SmFtSite.gmUnit S).app V) x = 1) :
    res P ((SmFtSite.gmProj S).app V ≫ (SmFtSite.gmUnit S).app V) x = 1 :=
  (res_res P ((SmFtSite.gmProj S).app V) ((SmFtSite.gmUnit S).app V) rfl x).symm.trans
    ((congrArg (res P ((SmFtSite.gmProj S).app V)) hx).trans (map_one _))

/-- `etaElt` is `1` where the first coordinate is `1`. -/
lemma res_gmUnit_etaElt {V : SmFtSite S} {x : P.obj (op (gmX V))}
    (hx : res P ((SmFtSite.gmUnit S).app V) x = 1) :
    res P (V := gmX (gmX V)) (U := gmX V) ((SmFtSite.gmUnit S).app (gmX V)) (etaElt P V x) = 1 := by
  refine (res_etaElt P (U := gmX V) _ (gμ := 𝟙 _)
    (g₁ := (SmFtSite.gmProj S).app V ≫ (SmFtSite.gmUnit S).app V) (g₂ := 𝟙 _)
    (SmFtSite.gmUnit_gmMul V) ((SmFtSite.gmUnit S).naturality ((SmFtSite.gmProj S).app V)).symm
    (SmFtSite.gmUnit_gmProj _) x).trans ?_
  rw [res_gmProj_gmUnit hx, inv_one, mul_one, mul_inv_cancel]

/-- `etaElt` is `1` where the second coordinate is `1`. -/
lemma res_gmProd_gmUnit_etaElt {V : SmFtSite S} {x : P.obj (op (gmX V))}
    (hx : res P ((SmFtSite.gmUnit S).app V) x = 1) :
    res P (V := gmX (gmX V)) (U := gmX V) ((SmFtSite.gmProd S).map ((SmFtSite.gmUnit S).app V))
      (etaElt P V x) = 1 := by
  refine (res_etaElt P (U := gmX V) _ (gμ := 𝟙 _) (g₁ := 𝟙 _)
    (g₂ := (SmFtSite.gmProj S).app V ≫ (SmFtSite.gmUnit S).app V)
    (SmFtSite.gmProd_gmUnit_gmMul V)
    (((SmFtSite.gmProd S).map_comp _ _).symm.trans
      ((congrArg (SmFtSite.gmProd S).map (SmFtSite.gmUnit_gmProj V)).trans
        ((SmFtSite.gmProd S).map_id V)))
    ((SmFtSite.gmProj S).naturality ((SmFtSite.gmUnit S).app V)) x).trans ?_
  rw [res_gmProj_gmUnit hx, inv_one, mul_one, mul_inv_cancel]

lemma mul_etaAux {A : Type*} [Group A] (hA : ∀ a b : A, a * b = b * a) (a a' b b' c c' : A) :
    a * a' * (b * b')⁻¹ * (c * c')⁻¹ = a * b⁻¹ * c⁻¹ * (a' * b'⁻¹ * c'⁻¹) := by
  let : CommGroup A := { (inferInstance : Group A) with mul_comm := hA }
  rw [mul_inv, mul_inv, mul_mul_mul_comm a a', mul_mul_mul_comm]

/-- `etaElt` is multiplicative where the group is commutative. -/
lemma etaElt_mul (hP : IsCommPresheaf P) (V : SmFtSite S) (x y : P.obj (op (gmX V))) :
    etaElt P V (x * y) = etaElt P V x * etaElt P V y := by
  unfold etaElt
  rw [map_mul, map_mul, map_mul]
  exact mul_etaAux (hP _) _ _ _ _ _ _

lemma etaElt_natural {V W : SmFtSite S} (f : W ⟶ V) (x : P.obj (op (gmX V))) :
    res P ((SmFtSite.gmProd S).map ((SmFtSite.gmProd S).map f)) (etaElt P V x) =
      etaElt P W (res P ((SmFtSite.gmProd S).map f) x) := by
  refine (res_etaElt P _ (gμ := gmμ W ≫ (SmFtSite.gmProd S).map f)
    (g₁ := gmPr₁ W ≫ (SmFtSite.gmProd S).map f) (g₂ := gmPr₂ W ≫ (SmFtSite.gmProd S).map f)
    ((SmFtSite.gmMul S).naturality f)
    (((SmFtSite.gmProd S).map_comp _ _).symm.trans
      ((congrArg (SmFtSite.gmProd S).map ((SmFtSite.gmProj S).naturality f)).trans
        ((SmFtSite.gmProd S).map_comp _ _)))
    ((SmFtSite.gmProj S).naturality ((SmFtSite.gmProd S).map f)) x).trans ?_
  unfold etaElt
  rw [res_res P _ _ rfl, res_res P _ _ rfl, res_res P _ _ rfl]

/-- **Multiplication by `η` on the `𝔾ₘ`-loops** of a presheaf of commutative groups,
`P_{-1} ⟶ P_{-2}`, `x ↦ μ^* x - p₁^* x - p₂^* x` (written multiplicatively). -/
def etaMap (hP : IsCommPresheaf P) : gmLoops P ⟶ gmLoops (gmLoops P) where
  app V := GrpCat.ofHom (MonoidHom.mk'
    (fun x ↦ ⟨⟨etaElt P V.unop x.1,
        MonoidHom.mem_ker.2 (res_gmUnit_etaElt (MonoidHom.mem_ker.1 x.2))⟩,
      MonoidHom.mem_ker.2 (Subtype.ext (res_gmProd_gmUnit_etaElt (MonoidHom.mem_ker.1 x.2)))⟩)
    fun x y ↦ Subtype.ext (Subtype.ext (etaElt_mul hP V.unop x.1 y.1)))
  naturality V W f := by
    ext x
    exact Subtype.ext (Subtype.ext (etaElt_natural f.unop x.1).symm)

lemma etaMap_apply_val (hP : IsCommPresheaf P) (V : (SmFtSite S)ᵒᵖ) (x : (gmLoops P).obj V) :
    (((etaMap hP).app V).hom x).1.1 = etaElt P V.unop x.1 := rfl

/-- `η` is natural in the presheaf. -/
theorem etaMap_natural {Q : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}} (hP : IsCommPresheaf P)
    (hQ : IsCommPresheaf Q) (φ : P ⟶ Q) :
    gmLoopsMap φ ≫ etaMap hQ = etaMap hP ≫ gmLoopsMap (gmLoopsMap φ) := by
  ext V x
  refine Subtype.ext (Subtype.ext ?_)
  have h {U W : SmFtSite S} (f : U ⟶ W) (y : P.obj (op W)) :
      res Q f ((φ.app (op W)).hom y) = (φ.app (op U)).hom (res P f y) :=
    (congrArg (fun t ↦ t.hom y) (φ.naturality f.op)).symm
  change etaElt Q V.unop ((φ.app _).hom x.1) = (φ.app _).hom (etaElt P V.unop x.1)
  unfold etaElt
  rw [h, h, h, map_mul, map_mul, map_inv, map_inv]

end Eta

/-- `η` on the iterated `𝔾ₘ`-loops, `P_{-(w+1)} ⟶ P_{-(w+2)}`, in the outermost coordinate
(`etaIter_eq`). -/
def etaIter : ∀ (w : ℕ) {P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}} (_ : IsCommPresheaf P),
    gmLoops^[w + 1] P ⟶ gmLoops^[w + 2] P
  | 0, _, hP => etaMap hP
  | w + 1, _, hP => etaIter w hP.gmLoops

/-- `etaIter` is `etaMap` of the presheaf `P_{-w}`, under `P_{-(w+1)} = (P_{-w})_{-1}`. -/
theorem etaIter_eq : ∀ (w : ℕ) {P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}} (hP : IsCommPresheaf P),
    etaIter w hP = eqToHom (Function.iterate_succ_apply' gmLoops w P) ≫
      etaMap (hP.gmLoops_iterate w) ≫
        eqToHom ((congrArg gmLoops (Function.iterate_succ_apply' gmLoops w P)).symm.trans
          (Function.iterate_succ_apply' gmLoops (w + 1) P).symm)
  | 0, _, _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
  | w + 1, _, hP => etaIter_eq w hP.gmLoops

/-- `η` on the iterated `𝔾ₘ`-loops is natural in the presheaf. -/
theorem etaIter_natural : ∀ (w : ℕ) {P Q : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}} (hP : IsCommPresheaf P)
    (hQ : IsCommPresheaf Q) (φ : P ⟶ Q),
    gmLoopsIterMap (w + 1) φ ≫ etaIter w hQ = etaIter w hP ≫ gmLoopsIterMap (w + 2) φ
  | 0, _, _, hP, hQ, φ => etaMap_natural hP hQ φ
  | w + 1, _, _, hP, hQ, φ => etaIter_natural w hP.gmLoops hQ.gmLoops (gmLoopsMap φ)

lemma eqToHom_etaIter (w : ℕ) {P Q : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}} (e : P = Q)
    (hP : IsCommPresheaf P) (hQ : IsCommPresheaf Q) (h₁ : gmLoops^[w + 1] P = gmLoops^[w + 1] Q)
    (h₂ : gmLoops^[w + 2] P = gmLoops^[w + 2] Q) :
    eqToHom h₁ ≫ etaIter w hQ = etaIter w hP ≫ eqToHom h₂ := by
  subst e
  exact (Category.id_comp _).trans (Category.comp_id _).symm

namespace MotSpaceFtOn

/-- **Multiplication by `η`**, `π_{a,b}(X) ⟶ π_{a+1,b+1}(X)` for `a = n + 2 + w`, `b = w + 1` and
`n ≥ 1`, on the presheaves of groups. -/
def motivicEta (X : MotSpaceFtOn S) {n : ℕ} (hn : 1 ≤ n) (w : ℕ) :
    motivicPiPresheaf X n (w + 1) ⟶ motivicPiPresheaf X n (w + 2) :=
  etaIter w (isCommPresheaf_piGrp _ _ hn)

/-- `π_{n+1}` of the values of a fibrant pointed space is commutative for `n ≥ 1`. -/
lemma isCommPresheaf_piGrp (Z : MotSpaceFtOn S) [Z.IsFibrant] {n : ℕ} (hn : 1 ≤ n) :
    IsCommPresheaf (piGrp Z n) :=
  AtlasOfSpheres.isCommPresheaf_piGrp _ _ hn

/-- `motivicEta` is `η` on the iterated `𝔾ₘ`-loops of the homotopy groups of the pointed fibrant
replacement. -/
lemma eqToHom_etaIter_eq_motivicEta (X : MotSpaceFtOn S) {n : ℕ} (hn : 1 ≤ n) (w : ℕ) :
    eqToHom (motivicPiPresheaf_eq X n (w + 1)) ≫
        etaIter w (isCommPresheaf_piGrp X.fibrantReplacement hn) =
      motivicEta X hn w ≫ eqToHom (motivicPiPresheaf_eq X n (w + 2)) :=
  eqToHom_etaIter w (motivicPiPresheaf_eq X n 0) _ _ _ _

lemma eqToHom_motivicEta (X : MotSpaceFtOn S) {n : ℕ} (hn : 1 ≤ n) (w : ℕ) :
    eqToHom (motivicPiPresheaf_eq X n (w + 1)).symm ≫ motivicEta X hn w =
      etaIter w (isCommPresheaf_piGrp X.fibrantReplacement hn) ≫
        eqToHom (motivicPiPresheaf_eq X n (w + 2)).symm :=
  eqToHom_etaIter w (motivicPiPresheaf_eq X n 0).symm _ _ _ _

lemma paste_eta {C : Type*} [Category C] {A B D E A' B' D' E' : C} {a : A ⟶ B} {b : B ⟶ D}
    {c : D ⟶ E} {a' : A' ⟶ B'} {b' : B' ⟶ D'} {c' : D' ⟶ E'} {f : A ⟶ A'} {g : B ⟶ B'}
    {h : D ⟶ D'} {i : E ⟶ E'} (h₁ : a ≫ g = f ≫ a') (h₂ : b ≫ h = g ≫ b') (h₃ : c ≫ i = h ≫ c') :
    (a ≫ b ≫ c) ≫ i = f ≫ a' ≫ b' ≫ c' := by
  rw [Category.assoc, Category.assoc, h₃, reassoc_of% h₂, reassoc_of% h₁]

/-- **`η` commutes with the suspension**: `π_{a,b}(E) ⟶ π_{a+2,b+1}(E')` followed by `η` is `η`
followed by the suspension map. The suspension map puts the new `𝔾ₘ`-coordinate innermost, `η`
doubles the outermost one, so this is the naturality of `η` (`etaIter_natural`). -/
theorem motivicSuspension_motivicEta {E E' : MotSpaceFtOn S} (σ : (circle S ⊗ E) ⊗ gm S ⟶ E')
    {n : ℕ} (hn : 1 ≤ n) (w : ℕ) :
    motivicSuspension σ n (w + 1) ≫ motivicEta E' (Nat.le_succ_of_le hn) (w + 1) =
      motivicEta E hn w ≫ motivicSuspension σ n (w + 2) :=
  paste_eta (eqToHom_etaIter_eq_motivicEta E hn w)
    (etaIter_natural w (isCommPresheaf_piGrp E.fibrantReplacement hn)
      (isCommPresheaf_piGrp E'.fibrantReplacement (Nat.le_succ_of_le hn)).gmLoops
      (suspensionPiMap σ n))
    (eqToHom_motivicEta E' (Nat.le_succ_of_le hn) (w + 1))

/-- `η` is natural in the pointed space. -/
theorem motivicPiPresheafMap_motivicEta {X Y : MotSpaceFtOn S} (f : X ⟶ Y) {n : ℕ} (hn : 1 ≤ n)
    (w : ℕ) :
    motivicPiPresheafMap f n (w + 1) ≫ motivicEta Y hn w =
      motivicEta X hn w ≫ motivicPiPresheafMap f n (w + 2) :=
  paste_eta (eqToHom_etaIter_eq_motivicEta X hn w)
    (etaIter_natural w (isCommPresheaf_piGrp X.fibrantReplacement hn)
      (isCommPresheaf_piGrp Y.fibrantReplacement hn) (piGrpMap (fibrantReplacementMap f) n))
    (eqToHom_motivicEta Y hn w)

end MotSpaceFtOn

/-! ### The homotopy sheaves of the `η`-periodic sphere -/

open MotSpaceFtOn

variable (S) in
/-- The sequence of presheaves of groups
`π_{a,b}(S^{2N,N}) ⟶ π_{a+3,b+2}(S^{2N+2,N+1}) ⟶ ⋯` for `a = n + 2`, `b = 1`, each step the
`ℙ¹`-suspension followed by `η`. -/
def etaPeriodicSequence (N n : ℕ) (hn : 1 ≤ n) : ℕ ⥤ (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u} :=
  Functor.ofSequence
    (X := fun j ↦ motivicPiPresheaf (motSphereFt S (N + j) (N + j)) (n + j) (2 * j + 1))
    fun j ↦ motivicSuspension (sphereStructureMap S (N + j) (N + j)) (n + j) (2 * j + 1) ≫
      motivicEta (motSphereFt S (N + (j + 1)) (N + (j + 1)))
        (Nat.le_succ_of_le (Nat.le_add_right_of_le hn)) (2 * j + 1)

/-- The start `N` of the sequence for `π_m(𝟙[η⁻¹])`: the first sphere is `S^{2N,N}`, with
`m + N ≥ 2`. -/
def etaPeriodicStart (m : ℤ) : ℕ := (2 - m).toNat

/-- The simplicial degree at the start, minus one: `m + N - 1`. -/
def etaPeriodicDegree (m : ℤ) : ℕ := (m + etaPeriodicStart m - 1).toNat

/-- The simplicial degree of the `j`-th term minus the one of the sphere `S^{2M,M}`, `M = N + j`, is
the Milnor–Witt stem `m`. -/
lemma etaPeriodicDegree_eq (m : ℤ) (j : ℕ) :
    ((etaPeriodicDegree m + j + 1 : ℕ) : ℤ) - (etaPeriodicStart m + j : ℕ) = m := by
  unfold etaPeriodicDegree etaPeriodicStart; omega

/-- The terms are `π_{n+1}` with `n ≥ 1`: abelian groups. -/
lemma one_le_etaPeriodicDegree (m : ℤ) : 1 ≤ etaPeriodicDegree m := by
  unfold etaPeriodicDegree etaPeriodicStart; omega

variable (S) in
/-- **The homotopy sheaf `π_m(𝟙[η⁻¹])` of the `η`-periodic motivic sphere** over `S`, for every
integer `m`: the colimit, in the Nisnevich sheaves of abelian groups on `Sm/S`, of the sheaves
`π_{m+M+1+2j, 1+2j}(S^{2M,M})`, `M = N + j` (`etaPeriodicStart`), along the `ℙ¹`-suspension followed
by `η`. The file's header says what this rests on. -/
def etaPeriodicPi (m : ℤ) : AbSheafOn S :=
  colimit (etaPeriodicSequence S (etaPeriodicStart m) (etaPeriodicDegree m)
    (one_le_etaPeriodicDegree m) ⋙ abSheafifyFunctor S)

variable (S) in
/-- The inclusion of the `j`-th term into `π_m(𝟙[η⁻¹])`. -/
def etaPeriodicPi.ι (m : ℤ) (j : ℕ) :
    motivicPiAb (motSphereFt S (etaPeriodicStart m + j) (etaPeriodicStart m + j))
      (etaPeriodicDegree m + j) (2 * j + 1) ⟶ etaPeriodicPi S m :=
  colimit.ι (etaPeriodicSequence S (etaPeriodicStart m) (etaPeriodicDegree m)
    (one_le_etaPeriodicDegree m) ⋙ abSheafifyFunctor S) j

end AtlasOfSpheres
