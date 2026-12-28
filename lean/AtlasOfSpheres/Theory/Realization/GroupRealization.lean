import AtlasOfSpheres.Theory.Realization.RealizationMaps
import AtlasOfSpheres.Theory.KTheory.AsokFaselSheaves
import TauCeti.Topology.Algebra.PointTopology.Scheme.SectionValue

/-!
# Complex realization of group-valued functors on homotopy groups

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`RealizationMaps.lean` realizes the motivic spheres. This file does the same for the pointed
motivic space `U ↦ G(𝒪(U))` of a functor `G` from commutative rings to groups (`grpSpace`), for
example `SLₙ`. A section `g ∈ G(𝒪(U))` has at each complex point `x` of `U` a value
`g(x) ∈ G(ℂ)`, and `x ↦ g(x)` is the map that `g` induces on complex points.

## Main definitions

* `pointValue x`: the value of the global functions of a scheme at a complex point, a ring
  homomorphism `𝒪(U) → ℂ`.
* `GroupTarget G K`: a natural matrix representation of `G`, and a map `r : G(ℂ) → K` with
  `r 1 = 1` that is continuous in the entries of the matrices. The groups of the atlas have a
  closed embedding in matrices as `ρ`, or a covering of one, and as `r` the retraction onto the
  maximal compact subgroup (`CompactRetraction.lean`, `SpinRetraction.lean`, `G2Retraction.lean`).
* `GroupTarget.toSpace`: the map of motivic spaces `G ⟶ Map(T(-), K)`, which takes a section `g`
  over `U` to the map `x ↦ r (g(x))` on the complex points of `U`.
* `complexPiAt`: the homomorphism `π_{n+1+w,w}(X)(ℂ) → π_{n+1+w}(K)` that a map of pointed motivic
  spaces `X ⟶ Map(T(-), K)` induces, for any pointed space `K`.
* `GroupTarget.realization`: the homomorphism `π_{a,b}(G)(ℂ) → π_a(K)` for `a ≥ b + 1`, on the
  sections of the sheaf of groups; `GroupTarget.realizationAb`: the same for `a ≥ b + 2`, on the
  sheaf of abelian groups.

## The identifications

They are those of `RealizationMaps.lean`, and by the same terms: `complexPiHom_eq_complexPiAt` says
that the realization of the motivic spheres is `complexPiAt` for the map
`S^{d+q,q} ⟶ Map(T(-), S^{d+qσ})`, followed by the homeomorphism `S^{d+qσ} ≅ S^{d+q}`.

## What is and is not proved

`continuous_groupValue`: the map on complex points is continuous. Not formalized: the realization as
a functor on the homotopy category, and that these homomorphisms are the ones it induces; a
comparison of `realization` with `realizationAb`, which are defined from the same homomorphism on
the presheaf.

## Generality

`GroupTarget` and `complexPiAt` are for the complex points of complex schemes. `cubeValAt` is for
any pointed space with a self-map.

## References

None read for this file: the construction is ours.
-/

open CategoryTheory Opposite TauCeti TauCeti.SchemePointTopology AlgebraicGeometry
open scoped unitInterval Topology

noncomputable section

namespace AtlasOfSpheres

open EqSpace RepSphere

/-! ### The value of a function at a complex point -/

section Value

variable {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)}

/-- The value of the global functions of a scheme over `ℂ` at a complex point. -/
def pointValue (x : Points (R := ℂ) f) : Γ(X, ⊤) ⟶ CommRingCat.of ℂ :=
  x.val.appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom

/-- It is TauCeti's value of a section at a point. -/
lemma pointValue_apply (x : Points (R := ℂ) f) (s : Γ(X, ⊤)) :
    (pointValue x).hom s = x.val.sectionValue s :=
  (Scheme.Hom.sectionValue_top x.val s).symm

/-- The value of a function is continuous on the complex points. -/
lemma continuous_pointValue (s : Γ(X, ⊤)) :
    Continuous fun x : Points (R := ℂ) f ↦ (pointValue x).hom s := by
  exact (continuous_iff_continuousAt.2 fun x ↦ continuousAt_sectionValue s trivial).congr
    fun x ↦ (pointValue_apply x s).symm

/-- The value of the pullback of a function is the value at the image of the point. -/
lemma pointValue_map {Y : Scheme.{0}} {f' : Y ⟶ Spec (.of ℂ)} (g : Y ⟶ X) (hg : g ≫ f = f')
    (x : Points (R := ℂ) f') : g.appTop ≫ pointValue x = pointValue (map g hg x) := by
  unfold pointValue
  rw [map_val, Scheme.Hom.comp_appTop, Category.assoc]

/-- The self-map of the complex points of a complex scheme is the identity. -/
lemma conjPt_refl (x : Points (R := ℂ) f) : conjPt (.refl ℂ ℂ) x = x :=
  Subtype.ext ((congrArg (· ≫ x.val) (Spec.map_id _)).trans (Category.id_comp _))

end Value

/-! ### Groups with a map to a space -/

/-- *A map from the complex points of a group-valued functor to a pointed space `K`*: a
representation of the functor by matrices, natural in the ring, and a map `r : G(ℂ) → K` that is
continuous for the topology of the matrix entries and takes `1` to the base point. -/
structure GroupTarget (G : CommRingCat.{0} ⥤ GrpCat.{0}) (K : Type) [TopologicalSpace K]
    (x₀ : K) where
  /-- The rows and columns of the matrices. -/
  ι : Type
  /-- The matrix of an element. -/
  ρ (R : CommRingCat.{0}) : G.obj R → Matrix ι ι R
  ρ_map {R R' : CommRingCat.{0}} (f : R ⟶ R') (g : G.obj R) :
    ρ R' ((G.map f).hom g) = (ρ R g).map f.hom
  /-- The map on the complex points. -/
  r : G.obj (.of ℂ) → K
  r_one : r 1 = x₀
  continuous_r : Continuous[.induced (ρ (.of ℂ)) inferInstance, inferInstance] r

namespace GroupTarget

variable {G : CommRingCat.{0} ⥤ GrpCat.{0}} {K : Type} [TopologicalSpace K] {x₀ : K}
  (T : GroupTarget G K x₀)

/-- *The map on complex points of a section of `G`* is continuous after `r`: the entries of the
matrix of `g` are functions on `X`, and their values are continuous. -/
lemma continuous_groupValue {X : Scheme.{0}} {f : X ⟶ Spec (.of ℂ)} (g : G.obj Γ(X, ⊤)) :
    Continuous fun x : Points (R := ℂ) f ↦ T.r ((G.map (pointValue x)).hom g) := by
  let _ : TopologicalSpace (G.obj (.of ℂ)) := .induced (T.ρ (.of ℂ)) inferInstance
  refine T.continuous_r.comp (continuous_induced_rng.2 (continuous_matrix fun i j ↦ ?_))
  have h : ∀ x : Points (R := ℂ) f, T.ρ (.of ℂ) ((G.map (pointValue x)).hom g) i j =
      (pointValue x).hom (T.ρ _ g i j) := fun x ↦ by rw [T.ρ_map]; rfl
  simp only [Function.comp_def, h]
  exact continuous_pointValue _

variable (K x₀) in
/-- A pointed space with the identity as its self-map. -/
abbrev space : EqSpace.{0} := ⟨TopCat.of K, .id _, x₀, rfl⟩

/-- *The map of motivic spaces `G ⟶ Map(T(-), K)`*: a section `g` over `U` goes to the map
`x ↦ r (g(x))` on the complex points of `U`. -/
def toSpace : grpSpace (Spec (.of ℂ)) G ⟶ complexRealization.space (space K x₀) where
  app U := Under.homMk
    { app n := ↾fun g ↦ ((complexRealization.maps (space K x₀) U.unop).toSSetObjEquiv n).symm
        (ContinuousMap.const _ ⟨⟨fun x ↦ T.r ((G.map (pointValue x.2)).hom g),
          (T.continuous_groupValue g).comp continuous_snd⟩, fun _ x ↦ by
            exact congrArg (fun y ↦ T.r ((G.map (pointValue y)).hom g)) (conjPt_refl x.2)⟩)
      naturality _ _ _ := by ext; rfl }
    (by
      ext n a
      apply ((complexRealization.maps (space K x₀) U.unop).toSSetObjEquiv _).injective
      ext w x
      exact (congrArg T.r (map_one (G.map (pointValue x.2)).hom)).trans T.r_one)
  naturality U V f := by
    ext n g
    apply ((complexRealization.maps (space K x₀) V.unop).toSSetObjEquiv _).injective
    ext w x
    refine congrArg T.r ?_
    refine (ConcreteCategory.congr_hom (G.map_comp _ _) g).symm.trans ?_
    exact congrArg (fun φ ↦ (G.map φ).hom g)
      (pointValue_map f.unop.hom.left (MorphismProperty.Over.w f.unop.hom) x.2)

end GroupTarget

/-! ### The maps on homotopy groups -/

section Homotopy

/-- *A class of the homotopy groups of the `w`-fold loops of a pointed space `K` as a class of the
homotopy groups of `K`*, for an order `cb` of the coordinates of the cube: the class of `γ` goes to
the class of `(t, s) ↦ γ t s`. For the representation spheres this is `cubeVal`, up to the
identification of `S^{d+qσ}` with `S^{d+q}` (`cubeVal_eq_cubeValAt`). -/
def cubeValAt (ε : Bool) (K : EqSpace.{0}) {n w i : ℕ} (cb : Fin (n + 1) ⊕ Fin w ≃ Fin (i + 1)) :
    HomotopyGroup (Fin (n + 1)) (EqSpace.loopsIter ε w K).Fix (EqSpace.loopsIter ε w K).fixPt →*
      HomotopyGroup (Fin (i + 1)) K.X K.pt :=
  (HomotopyGroup.congrMulEquiv cb).toMonoidHom.comp
    (extProdHom ((EqSpace.sphereEval ε w K).comp ⟨fun x ↦ (x.fst, x.snd.val), by fun_prop⟩)
      (fun p ↦ EqSpace.sphereEval_pt_left ε w K p.val) (m₀ := (EqSpace.loopsIter ε w K).fixPt)
      (fun y ↦ EqSpace.sphereEval_pt_right ε w K y) (repCube w) (repCube_boundary w))

/-- For the representation spheres, `cubeVal` is `cubeValAt` followed by the homeomorphism
`S^{d+qσ} ≅ S^{d+q}`. -/
lemma cubeVal_eq_cubeValAt (ε c : Bool) {d q n w i k : ℕ} (cb : Fin (n + 1) ⊕ Fin w ≃ Fin (i + 1))
    (β : Fin q ⊕ Fin d ≃ Fin k) :
    cubeVal ε c cb β = (HomotopyGroup.homeomorphMulEquivOfEq (repToSphere β)
      (repToSphere_pt β)).toMonoidHom.comp (cubeValAt ε (EqSpace.rep c d q) cb) := rfl

/-- *The homomorphism `π_{n+1+w,w}(X)(ℂ) → π_{n+1+w}(K)`* on the homotopy presheaves that a map of
pointed motivic spaces `X ⟶ Map(T(-), K)` over `ℂ` induces: the class of a map
`S^{n+1+w,w} → X` goes to the class of the map `I^{n+1} × I^w → K` that it induces on complex
points. -/
def complexPiAt {X : MotSpaceFtOn (Spec (.of ℂ))} {K : EqSpace.{0}}
    (f : X ⟶ complexRealization.space K) (n w : ℕ) {i : ℕ} (hi : n + 1 + w = i + 1) :
    (motivicPiPresheaf X n w).obj (op (ftBase (.of ℂ))) →* HomotopyGroup (Fin (i + 1)) K.X K.pt :=
  (cubeValAt false K (blockIndex hi)).comp
    ((complexRealization.piGrpToFix _ (basePt (.refl ℂ ℂ)) (basePt_fixed _) n).comp
      ((Realization.piMap complexGmLoop f n w).app (op (ftBase (.of ℂ)))).hom)

/-- *The realization of the motivic spheres is `complexPiAt`* for the map
`S^{d+q,q} ⟶ Map(T(-), S^{d+qσ})`, followed by the homeomorphism `S^{d+qσ} ≅ S^{d+q}`. -/
theorem complexPiHom_eq_complexPiAt (d q n w : ℕ) {i k : ℕ} (hi : n + 1 + w = i + 1)
    (hk : q + d = k) :
    complexPiHom d q n w hi hk = (HomotopyGroup.homeomorphMulEquivOfEq
      (repToSphere (blockIndex hk)) (repToSphere_pt _)).toMonoidHom.comp
        (complexPiAt (Realization.sphereMap complexGmSphere d q) n w hi) := rfl

/-- *Complex realization of a group-valued functor* `π_{a,b}(G)(ℂ) ⟶ π_a(K)` for `a ≥ b + 1`, on
the sections over `ℂ` of the sheaf of groups: the map on complex points, followed by
`r : G(ℂ) → K`. -/
def GroupTarget.realization {G : CommRingCat.{0} ⥤ GrpCat.{0}} {K : Type} [TopologicalSpace K]
    {x₀ : K} (T : GroupTarget G K x₀) (a b : ℕ) (hb : b + 1 ≤ a) [NeZero a] :
    (baseSections (.of ℂ) AddGrpCat.{0}).obj
      (motivicPiGrp (grpSpace (Spec (.of ℂ)) G) (a - b - 1) b) →+
        Additive (HomotopyGroup (Fin a) K x₀) :=
  grpSectionsHom (.of ℂ) _
    ((HomotopyGroup.castMulEquiv (show a - 1 + 1 = a by omega)).toMonoidHom.comp
      (complexPiAt T.toSpace (a - b - 1) b (i := a - 1) (by omega)))

/-- *The realization of a group-valued functor* `π_{a,b}(G)(ℂ) → π_a(K)` for `a ≥ b + 2`, on the
sections of the sheaf of abelian groups. -/
def GroupTarget.realizationAb {G : CommRingCat.{0} ⥤ GrpCat.{0}} {K : Type} [TopologicalSpace K]
    {x₀ : K} (T : GroupTarget G K x₀) (a b : ℕ) (hb : b + 2 ≤ a) [NeZero a] :
    (baseSections (.of ℂ) AddCommGrpCat.{0}).obj
      (motivicPiAb (grpSpace (Spec (.of ℂ)) G) (a - b - 1) b) →+
        Additive (HomotopyGroup (Fin a) K x₀) :=
  abSectionsHom (.of ℂ) _
    (fun x y ↦ have : Nontrivial (Fin a) := Fin.nontrivial_iff_two_le.2 (by omega); mul_comm x y)
    ((HomotopyGroup.castMulEquiv (show a - 1 + 1 = a by omega)).toMonoidHom.comp
      (complexPiAt T.toSpace (a - b - 1) b (i := a - 1) (by omega)))

/-- *Complex realization* `π_{a,b}(S^{p,q})(ℂ) ⟶ π_a(S^p)` for `a ≥ b + 1`, on the sections of the
sheaf of groups; `complexUnstable` is the same map for `a ≥ b + 2`, on the sheaf of abelian
groups. -/
def complexUnstableGrp (p q a b : ℕ) (hq : q ≤ p) (hb : b + 1 ≤ a) [NeZero a] :
    (baseSections (.of ℂ) AddGrpCat.{0}).obj
      (motivicPiGrp (motSphereFt (Spec (.of ℂ)) (p - q) q) (a - b - 1) b) →+
        Additive (SpherePi p a) :=
  grpSectionsHom (.of ℂ) _
    ((spherePiCast (i := a - 1 + 1) rfl (by omega)).comp
      (complexPiHom (p - q) q (a - b - 1) b (i := a - 1) (by omega) (by omega)))

end Homotopy

end AtlasOfSpheres
