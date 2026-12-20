import AtlasOfSpheres.Theory.Realization.ComplexPoints
import AtlasOfSpheres.Theory.Realization.EquivariantDescent
import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# The points functor is a realization functor

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`K` is a locally compact complete normed field with a compatible structure of a normed real algebra
(`ℝ` or `ℂ`), an algebra over the ring `k`, and `c` a continuous `k`-linear involution of `K` that
is linear over the reals (`Conj k K`), for example complex conjugation for `k = ℝ`, `K = ℂ`, or the
identity. Then `U ↦ U(K)`, with the involution that `c` induces, is a `Realization`
(`pointsRealization`). With `Realization.isMotivicFibrant_mapPresheaf` this is the motivic fibrancy
of `U ↦ Sing Map(U(ℂ), L)`, of `U ↦ Sing Map(U(ℝ), L)` for real `U`, and of the equivariant
`U ↦ Sing Map_{C₂}(U(ℂ), L)` for real `U`.

## Main definitions

* `Conj k K`: a continuous involution of `K`, linear over `k` and over the reals.
* `pointsRealization c`: the realization `U ↦ U(K)` with the involution induced by `c`;
  `complexRealization`, `realRealization`, `c2Realization` its three instances.

## Main results

* `isEqHomotopyEquiv_square`: the double mapping cylinder of the points of a distinguished square is
  equivariantly homotopy equivalent to the points of `X`.
* The projection `𝔸¹(K) × U(K) ⟶ U(K)` is an equivariant homotopy equivalence (the contraction
  `a1Contraction`).

## Generality

Any commutative ring `k` and any locally compact, complete, second countable normed field `K` over
`k` that is a normed real algebra, with any involution `c` of that kind.

## References

None read for this file: the realization axioms are checked directly from the point-set topology
of `ComplexPoints.lean` and `NisnevichHomotopy.lean`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Topology unitInterval
open TauCeti.SchemePointTopology
open scoped TauCeti.PointTopology TauCeti.SchemePointTopology


noncomputable section

namespace AtlasOfSpheres

/-- A continuous involution of a real algebra `K`, linear over `k` and over the reals. -/
structure Conj (k K : Type u) [CommRing k] [NontriviallyNormedField K] [Algebra k K]
    [NormedAlgebra ℝ K] where
  /-- The involution. -/
  c : K →ₐ[k] K
  continuous_c : Continuous c
  c_c (x : K) : c (c x) = x
  c_smul (t : ℝ) (x : K) : c (t • x) = t • c x

/-- The identity. -/
def Conj.refl (k K : Type u) [CommRing k] [NontriviallyNormedField K] [Algebra k K]
    [NormedAlgebra ℝ K] : Conj k K :=
  ⟨AlgHom.id k K, continuous_id, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

variable {k K : Type u} [CommRing k] [NontriviallyNormedField K] [Algebra k K]
  [NormedAlgebra ℝ K] (c : Conj k K)
  {X Y : Scheme.{u}} {fX : X ⟶ Spec (.of k)} {fY : Y ⟶ Spec (.of k)}

/-- The involution of the points. -/
def conjPt (x : Points (R := K) fX) : Points (R := K) fX :=
  ⟨Spec.map (CommRingCat.ofHom c.c.toRingHom) ≫ x.val, by
    rw [Category.assoc, x.property]
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact c.c.commutes a⟩

/-- The involution of the points is an involution. -/
lemma conjPt_conjPt (x : Points (R := K) fX) : conjPt c (conjPt c x) = x := by
  refine Subtype.ext ((Category.assoc _ _ _).symm.trans ?_)
  rw [← Spec.map_comp]
  have : CommRingCat.ofHom c.c.toRingHom ≫ CommRingCat.ofHom c.c.toRingHom = 𝟙 _ := by
    ext a
    exact c.c_c a
  rw [this, Spec.map_id, Category.id_comp]

/-- The maps of points commute with the involution. -/
lemma map_conjPt (g : X ⟶ Y) (hg : g ≫ fY = fX) (x : Points (R := K) fX) :
    map g hg (conjPt c x) = conjPt c (map g hg x) :=
  Subtype.ext (Category.assoc _ _ _)

/-- The involution of the point of a chart given by `x : A → K` is the point given by `c ∘ x`. -/
lemma conjPt_chartPoint (A : CommAlgCat.{u} k) (i : Spec (.of A) ⟶ X)
    (hi : i ≫ fX = Spec.algebraMap k A) (x : A →ₐ[k] K) :
    conjPt c (chartPoint fX A i hi x) = chartPoint fX A i hi (c.c.comp x) := by
  refine Subtype.ext ((Category.assoc _ _ _).symm.trans ?_)
  rw [← Spec.map_comp]
  rfl

/-- The involution of the points is continuous. -/
lemma continuous_conjPt : Continuous (conjPt c : Points (R := K) fX → _) := by
  refine (TauCeti.SchemePointTopology.continuous_iff fX _).2 fun A i hi _ ↦ ?_
  have : conjPt c ∘ chartPoint fX A i hi = chartPoint fX A i hi ∘ fun x ↦ c.c.comp x :=
    funext (conjPt_chartPoint c A i hi)
  rw [this]
  exact (continuous_chartPoint fX A i hi).comp
    (TauCeti.PointTopology.continuous_map_codomain c.c c.continuous_c)

/-- The involution of the points, as a continuous map. -/
def conjC (fX : X ⟶ Spec (.of k)) : C(Points (R := K) fX, Points (R := K) fX) :=
  ⟨conjPt c, continuous_conjPt c⟩

/-! ### The affine line -/

/-- The structure morphism of the affine line. -/
abbrev a1Hom (k : Type u) [CommRing k] : 𝔸(PUnit.{u + 1}; Spec (.of k)) ⟶ Spec (.of k) :=
  𝔸(PUnit.{u + 1}; Spec (.of k)) ↘ Spec (.of k)

/-- The coordinate ring of the affine line. -/
abbrev a1Alg (k : Type u) [CommRing k] : CommAlgCat.{u} k :=
  CommAlgCat.of k (MvPolynomial PUnit.{u + 1} k)

/-- The affine line is the spectrum of the polynomial ring. -/
abbrev a1Inv (k : Type u) [CommRing k] :
    Spec (.of (a1Alg k)) ⟶ 𝔸(PUnit.{u + 1}; Spec (.of k)) :=
  (AffineSpace.SpecIso PUnit.{u + 1} (.of k)).inv

/-- The chart of the affine line lies over the base. -/
lemma a1Inv_hom : a1Inv k ≫ a1Hom k = Spec.algebraMap k (a1Alg k) :=
  AffineSpace.SpecIso_inv_over _

omit [NormedAlgebra ℝ K] in
/-- Every point of the affine line comes from the chart of the polynomial ring. -/
lemma a1_surjective : Function.Surjective (chartPoint (R := K) (a1Hom k) (a1Alg k) (a1Inv k)
    a1Inv_hom) := fun x ↦ by
  have h : x ∈ Set.range (chartPoint (R := K) (a1Hom k) (a1Alg k) (a1Inv k) a1Inv_hom) :=
    (mem_range_chartPoint_iff (a1Hom k) (a1Alg k) (a1Inv k) a1Inv_hom x).2 fun y _ ↦
      (a1Inv k).surjective y
  exact h

/-- The points of the affine line are `K`. -/
def a1Homeo : (PUnit.{u + 1} → K) ≃ₜ Points (R := K) (a1Hom k) :=
  (TauCeti.PointTopology.mvPolynomialHomeomorph k K PUnit.{u + 1}).symm.trans
    ((isOpenEmbedding_chartPoint (R := K) (a1Hom k) (a1Alg k) (a1Inv k)
      a1Inv_hom).toIsEmbedding.toHomeomorphOfSurjective a1_surjective)

omit [NormedAlgebra ℝ K] in
/-- The point of the affine line with coordinate `v` is the point of the chart given by `v`. -/
lemma a1Homeo_apply (v : PUnit.{u + 1} → K) : a1Homeo (k := k) v =
    chartPoint (a1Hom k) (a1Alg k) (a1Inv k) a1Inv_hom
      ((TauCeti.PointTopology.mvPolynomialHomeomorph k K PUnit.{u + 1}).symm v) := rfl

/-- The involution acts on the points of the affine line coordinatewise. -/
lemma conjPt_a1Homeo (v : PUnit.{u + 1} → K) :
    conjPt c (a1Homeo (k := k) v) = a1Homeo (k := k) (fun i ↦ c.c (v i)) := by
  rw [a1Homeo_apply, conjPt_chartPoint, a1Homeo_apply]
  congr 1
  rw [Homeomorph.eq_symm_apply]
  funext i
  simp

/-- A space that contracts equivariantly to a fixed point can be projected away. -/
theorem isEqHomotopyEquiv_of_contraction {H : Type*} {A B L : Type u} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace L] {α : H → C(A, A)} {β : H → C(B, B)}
    {l : H → C(L, L)} (e : B ≃ₜ L × A) (φ : C(B, A)) (hφ : ∀ b, φ b = (e b).2)
    (he : ∀ h b, e (β h b) = (l h (e b).1, α h (e b).2)) (x₀ : L) (hx₀ : ∀ h, l h x₀ = x₀)
    (F : C(I × L, L)) (hF : ∀ t h x, F (t, l h x) = l h (F (t, x))) (hF₀ : ∀ x, F (0, x) = x₀)
    (hF₁ : ∀ x, F (1, x) = x) : IsEqHomotopyEquiv α β φ := by
  refine ⟨fun h b ↦ by rw [hφ, hφ, he],
    ⟨fun a ↦ e.symm (x₀, a), by fun_prop⟩,
    ⟨fun q ↦ e.symm (F (q.1, (e q.2).1), (e q.2).2), by fun_prop⟩,
    ⟨Prod.snd, continuous_snd⟩, fun h a ↦ ?_, fun t h b ↦ ?_, fun b ↦ ?_, fun b ↦ ?_,
    fun _ _ _ ↦ rfl, fun a ↦ ?_, fun _ ↦ rfl⟩
  · change e.symm (x₀, α h a) = β h (e.symm (x₀, a))
    rw [Homeomorph.symm_apply_eq, he, e.apply_symm_apply, hx₀]
  · change e.symm (F (t, (e (β h b)).1), (e (β h b)).2) =
      β h (e.symm (F (t, (e b).1), (e b).2))
    rw [Homeomorph.symm_apply_eq, he, he, e.apply_symm_apply, hF]
  · change e.symm (F (0, (e b).1), (e b).2) = e.symm (x₀, φ b)
    rw [hF₀, hφ]
  · change e.symm (F (1, (e b).1), (e b).2) = b
    rw [hF₁]
    exact e.symm_apply_apply b
  · change a = φ (e.symm (x₀, a))
    rw [hφ, e.apply_symm_apply]

/-- The contraction of the points of the affine line. -/
def a1Contraction : C(I × Points (R := K) (a1Hom k), Points (R := K) (a1Hom k)) :=
  ⟨fun q ↦ a1Homeo ((q.1 : ℝ) • a1Homeo.symm q.2), by fun_prop⟩

/-- The projection `𝔸¹(K) × U(K) ⟶ U(K)` is an equivariant homotopy equivalence. -/
theorem isEqHomotopyEquiv_affineLine (fX : X ⟶ Spec (.of k)) :
    IsEqHomotopyEquiv (fun _ : Unit ↦ conjC c fX)
      (fun _ ↦ conjC c ((𝔸(PUnit.{u + 1}; X) ↘ X) ≫ fX))
      ⟨map (𝔸(PUnit.{u + 1}; X) ↘ X) rfl, continuous_map _ _⟩ := by
  have hP := AffineSpace.isPullback_map (n := PUnit.{u + 1}) fX
  have hw := hP.w
  refine isEqHomotopyEquiv_of_contraction (l := fun _ ↦ conjC c (a1Hom k))
    (pointsProdHomeomorphOfIsPullback (R := K) hP hw) _ (fun _ ↦ rfl)
    (fun _ b ↦ Prod.ext (map_conjPt c _ hw b) (map_conjPt c _ rfl b)) (a1Homeo 0) (fun _ ↦ ?_)
    a1Contraction (fun t _ x ↦ ?_) (fun x ↦ ?_) fun x ↦ ?_
  · refine (conjPt_a1Homeo c 0).trans (congrArg _ (funext fun _ ↦ ?_))
    exact map_zero c.c
  · obtain ⟨v, rfl⟩ := a1Homeo.surjective x
    change a1Homeo ((t : ℝ) • a1Homeo.symm (conjPt c (a1Homeo v))) =
      conjPt c (a1Homeo ((t : ℝ) • a1Homeo.symm (a1Homeo v)))
    rw [conjPt_a1Homeo, conjPt_a1Homeo, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
    exact congrArg _ (funext fun _ ↦ (c.c_smul t _).symm)
  · change a1Homeo (((0 : I) : ℝ) • a1Homeo.symm x) = a1Homeo 0
    rw [Set.Icc.coe_zero, zero_smul]
  · change a1Homeo (((1 : I) : ℝ) • a1Homeo.symm x) = x
    rw [Set.Icc.coe_one, one_smul, Homeomorph.apply_symm_apply]

/-! ### The distinguished squares -/

section Square

open TauCeti.AlgebraicGeometry.Scheme

variable (Q : ElementaryDistinguishedSquare X) (fX)

/-- The points of `U` in those of `X`. -/
abbrev sqU : Set (Points (R := K) fX) := Set.range (map (R := K) Q.j (fX := Q.j ≫ fX) rfl)

/-- `V(K) ⟶ X(K)`. -/
abbrev sqP : Points (R := K) (Q.p ≫ fX) → Points (R := K) fX := map Q.p rfl

/-- The involution of the square of points. -/
def sqInvolution : DoubleCyl.Involution (sqU (K := K) fX Q) (sqP fX Q) where
  onX := conjC c fX
  onV := conjC c (Q.p ≫ fX)
  onX_onX := conjPt_conjPt c
  onV_onV := conjPt_conjPt c
  p_onV := map_conjPt c Q.p rfl
  mem := by
    rintro _ ⟨u, rfl⟩
    exact ⟨conjPt c u, map_conjPt c Q.j rfl u⟩

omit [NormedAlgebra ℝ K] in
/-- The points of `W = U ×_X V` in those of `V` are the points over `U`. -/
lemma range_sqW : Set.range (map (R := K) (pullback.snd Q.j Q.p)
      (fX := pullback.snd Q.j Q.p ≫ Q.p ≫ fX) rfl) = {v | sqP (K := K) fX Q v ∈ sqU fX Q} := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨map (pullback.fst Q.j Q.p) (pullback.condition_assoc fX) w, Subtype.ext ?_⟩
    simp [pullback.condition]
  · rintro ⟨u, hu⟩
    have h : u.val ≫ Q.j = v.val ≫ Q.p := congrArg Subtype.val hu
    exact ⟨⟨pullback.lift u.val v.val h, by rw [pullback.lift_snd_assoc, v.property]⟩,
      Subtype.ext (pullback.lift_snd _ _ _)⟩

/-- The points of `W` are the points of `V` over `U`. -/
def sqWHomeo : Points (R := K) (pullback.snd Q.j Q.p ≫ Q.p ≫ fX) ≃ₜ
    {v // sqP (K := K) fX Q v ∈ sqU fX Q} :=
  (isOpenEmbedding_of_isOpenImmersion (R := K) (pullback.snd Q.j Q.p)
    rfl).toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr (range_sqW fX Q))

/-- The points of `U`. -/
def sqUHomeo : Points (R := K) (Q.j ≫ fX) ≃ₜ sqU (K := K) fX Q :=
  (isOpenEmbedding_of_isOpenImmersion (R := K) Q.j rfl).toIsEmbedding.toHomeomorph

/-- The double mapping cylinder of the points of a square. -/
def sqModel : EqCylinderModel (fun _ : Unit ↦ conjC (K := K) c (Q.j ≫ fX))
    (fun _ ↦ conjC c (Q.p ≫ fX)) (fun _ ↦ conjC c (pullback.snd Q.j Q.p ≫ Q.p ≫ fX))
    (fun _ ↦ (sqInvolution c fX Q).act)
    (⟨map (pullback.fst Q.j Q.p) (pullback.condition_assoc fX), continuous_map _ _⟩ :
      C(Points (R := K) (pullback.snd Q.j Q.p ≫ Q.p ≫ fX), Points (R := K) (Q.j ≫ fX)))
    (⟨map (pullback.snd Q.j Q.p) rfl, continuous_map _ _⟩ :
      C(_, Points (R := K) (Q.p ≫ fX))) where
  toCylinderModel := DoubleCyl.model (sqUHomeo fX Q) (sqWHomeo fX Q)
    (fun w ↦ Subtype.ext ((Category.assoc _ _ _).trans
      ((congrArg (w.val ≫ ·) pullback.condition.symm).trans (Category.assoc _ _ _).symm)))
    fun _ ↦ rfl
  left_act _ u := congrArg DoubleCyl.left (Subtype.ext (map_conjPt c Q.j rfl u))
  cyl_act _ w t :=
    congrArg (DoubleCyl.cyl · t) (Subtype.ext (map_conjPt c (pullback.snd Q.j Q.p) rfl w))
  right_act _ _ := rfl

/-- **The double mapping cylinder of the points of a distinguished square is equivariantly homotopy
equivalent to the points of `X`**, by `DoubleCyl.exists_homotopyEquiv` applied to the square of
points, whose involution is the conjugation. -/
theorem isEqHomotopyEquiv_square [CompleteSpace K] [LocallyCompactSpace K]
    [SecondCountableTopology K] [CompactSpace X] [X.IsSeparated] [LocallyOfFiniteType fX]
    [Q.V.IsSeparated] :
    IsEqHomotopyEquiv (fun _ : Unit ↦ conjC c fX) (fun _ ↦ (sqInvolution c fX Q).act)
      ⟨DoubleCyl.proj, DoubleCyl.continuous_proj (continuous_map (R := K) Q.p rfl)⟩ := by
  have : SecondCountableTopology (Points (R := K) fX) := secondCountableTopology_points
  have : T2Space (Points (R := K) fX) := t2Space_of_isSeparated _
  have : T2Space (Points (R := K) (Q.p ≫ fX)) := t2Space_of_isSeparated _
  have : LocallyCompactSpace (Points (R := K) fX) := locallyCompactSpace_of_locallyOfFiniteType _
  have : SigmaCompactSpace (Points (R := K) fX) :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  exact DoubleCyl.isEqHomotopyEquiv
    (isOpenEmbedding_of_isOpenImmersion (R := K) Q.j rfl).isOpen_range
    (isLocalHomeomorph_map_of_etale Q.p rfl)
    (fun x hx ↦ existsUnique_lift_of_distinguishedSquare Q x hx) (sqInvolution c fX Q)

end Square

/-! ### The realization -/

/-- The points functor on the motivic site. -/
def pointsT (k K : Type u) [CommRing k] [NontriviallyNormedField K] [Algebra k K] :
    SmFtSite (Spec (.of k)) ⥤ TopCat.{u} where
  obj U := TopCat.of (Points (R := K) U.obj.hom)
  map f := TopCat.ofHom ⟨map f.hom.left (MorphismProperty.Over.w f.hom), continuous_map _ _⟩
  map_id _ := TopCat.ext fun x ↦ map_id x
  map_comp f g := TopCat.ext fun x ↦ (map_map f.hom.left g.hom.left
    (MorphismProperty.Over.w f.hom) (MorphismProperty.Over.w g.hom) x).symm

/-- **The points functor, with the involution induced from the coefficients, is a realization
functor.** -/
def pointsRealization [CompleteSpace K] [LocallyCompactSpace K] [SecondCountableTopology K] :
    Realization (Spec (.of k)) Unit where
  T := pointsT k K
  act _ :=
    { app U := TopCat.ofHom (conjC c U.obj.hom)
      naturality U V f := TopCat.ext fun x ↦
        (map_conjPt c f.hom.left (MorphismProperty.Over.w f.hom) x).symm }
  locallyCompactSpace U :=
    have : Smooth U.obj.hom := U.obj.prop
    locallyCompactSpace_of_locallyOfFiniteType U.obj.hom
  isEmpty := ⟨fun x ↦ isEmptyElim (α := (∅ : Scheme.{u})) (x.val (IsLocalRing.closedPoint K))⟩
  affineLine U := isEqHomotopyEquiv_affineLine c U.obj.hom
  Q D := TopCat.of (DoubleCyl (sqU (K := K) D.X.obj.hom D.Q) (sqP D.X.obj.hom D.Q))
  actQ D _ := (sqInvolution c D.X.obj.hom D.Q).act
  model D := sqModel c D.X.obj.hom D.Q
  proj D := ⟨DoubleCyl.proj, DoubleCyl.continuous_proj (continuous_map _ _)⟩
  proj_left D u := rfl
  proj_cyl D w t := Subtype.ext (Category.assoc _ _ _)
  proj_right D v := rfl
  square D :=
    have : Smooth D.X.obj.hom := D.X.obj.prop
    isEqHomotopyEquiv_square (X := D.X.obj.left) c D.X.obj.hom D.Q
  Gm := TopCat.of (Points (R := K) (gmScheme (Spec (.of k))).hom)
  locallyCompactSpace_Gm := by
    have : Smooth (gmScheme (Spec (.of k))).hom := inferInstance
    exact locallyCompactSpace_of_locallyOfFiniteType _
  actGm _ := conjC c _
  gmEquiv U := pointsProdHomeomorphOfIsPullback (R := K)
    (IsPullback.of_hasPullback (gmScheme (Spec (.of k))).hom U.str) pullback.condition
  gmEquiv_natural {U V} f x := by
    have w := MorphismProperty.Over.w f.hom
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact (Category.assoc _ _ _).trans
        (congrArg (x.val ≫ ·) (gmMap_fst U.str V.str f.hom.left w))
    · exact (Category.assoc _ _ _).trans
        ((congrArg (x.val ≫ ·) (gmMap_snd U.str V.str f.hom.left w)).trans
          (Category.assoc _ _ _).symm)
  gmEquiv_proj _ _ := rfl
  gmEquiv_act U _ x := Prod.ext (map_conjPt c (pullback.fst (gmScheme (Spec (.of k))).hom U.str)
    pullback.condition x) (map_conjPt c (pullback.snd (gmScheme (Spec (.of k))).hom U.str) rfl x)

/-! ### Complex conjugation -/

/-- Complex conjugation, an involution of `ℂ` over `ℝ`. -/
def Conj.complex : Conj ℝ ℂ where
  c := Complex.conjAe.toAlgHom
  continuous_c := Complex.continuous_conj
  c_c := Complex.conj_conj
  c_smul t x := by simp [Complex.real_smul]

/-- **The complex points of complex schemes are a realization functor.** -/
abbrev complexRealization : Realization (Spec (.of ℂ)) Unit := pointsRealization (.refl ℂ ℂ)

/-- **The real points of real schemes are a realization functor.** -/
abbrev realRealization : Realization (Spec (.of ℝ)) Unit := pointsRealization (.refl ℝ ℝ)

/-- **The complex points of real schemes with complex conjugation are a realization functor.** -/
abbrev c2Realization : Realization (Spec (.of ℝ)) Unit := pointsRealization .complex

end AtlasOfSpheres

end
