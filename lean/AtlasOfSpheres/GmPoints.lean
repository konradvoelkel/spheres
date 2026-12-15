import AtlasOfSpheres.PointsRealization
import AtlasOfSpheres.RealizationLoops
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The points of `𝔾ₘ` over a field are its units

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.SchemePointTopology Topology

open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

section Eval

variable {k K : Type u} [CommRing k] [CommRing K] [Algebra k K]
  {X Y : Scheme.{u}} {fX : X ⟶ Spec (.of k)} {fY : Y ⟶ Spec (.of k)}

/-- The value of a global function at a point. -/
def evalPt (a : Γ(X, ⊤)) (x : Points (R := K) fX) : K :=
  (Scheme.ΓSpecIso (.of K)).hom (x.val.appTop a)

lemma evalPt_map (g : X ⟶ Y) (hg : g ≫ fY = fX) (a : Γ(Y, ⊤)) (x : Points (R := K) fX) :
    evalPt a (map g hg x) = evalPt (g.appTop a) x := by
  simp [evalPt]

lemma evalPt_chartPoint (A : CommAlgCat.{u} k) (i : Spec (.of A) ⟶ X)
    (hi : i ≫ fX = Spec.algebraMap k A) (a : Γ(X, ⊤)) (x : A →ₐ[k] K) :
    evalPt a (chartPoint fX A i hi x) = x ((Scheme.ΓSpecIso (.of A)).hom (i.appTop a)) := by
  have h := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom x.toRingHom)) (i.appTop a)
  refine Eq.trans ?_ h
  simp only [evalPt, chartPoint_val, Scheme.Hom.comp_appTop]
  rfl

variable [TopologicalSpace K]

lemma continuous_evalPt (a : Γ(X, ⊤)) : Continuous (evalPt (K := K) (fX := fX) a) := by
  refine (continuous_iff _ _).2 fun A i hi _ ↦ ?_
  have h : evalPt a ∘ chartPoint fX A i hi =
      fun x : A →ₐ[k] K ↦ x ((Scheme.ΓSpecIso (.of A)).hom (i.appTop a)) :=
    funext (evalPt_chartPoint A i hi a)
  rw [h]
  exact PointTopology.continuous_eval _

end Eval

section Gm

variable {k K : Type u} [CommRing k] [CommRing K] [Algebra k K]

variable (k K) in
/-- The points of `𝔾ₘ`. -/
abbrev GmPts : Type u := Points (R := K) (gmScheme (Spec (.of k))).hom

/-- The `K`-valued units attached to the points of `𝔾ₘ` with values in an affine scheme. -/
def gmAffine (A : Type u) [CommRing A] [Algebra k A] :
    (Over.mk (Spec.algebraMap k A) ⟶ gmScheme (Spec (.of k))) ≃* Aˣ :=
  (GroupScheme.Gm.pointsMulEquiv (Over.mk (Spec.algebraMap k A))).trans
    (Units.mapEquiv (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv.toMulEquiv)

variable (k) in
/-- The coordinate function of `𝔾ₘ`. -/
def gmFun : Γ((gmScheme (Spec (.of k))).left, ⊤)ˣ :=
  GroupScheme.Gm.pointsMulEquiv (gmScheme (Spec (.of k))) (𝟙 _)

/-- The coordinate of a point of `𝔾ₘ`. -/
def gmCoord : GmPts k K ≃ Kˣ :=
  Equiv.trans ⟨fun x ↦ Over.homMk x.val x.property, fun y ↦ ⟨y.left, Over.w y⟩, fun _ ↦ rfl,
    fun _ ↦ rfl⟩ (gmAffine (k := k) K).toEquiv

lemma gmAffine_apply (A : Type u) [CommRing A] [Algebra k A]
    (x : Over.mk (Spec.algebraMap k A) ⟶ gmScheme (Spec (.of k))) :
    (gmAffine A x : A) = (Scheme.ΓSpecIso (.of A)).hom (x.left.appTop (gmFun k).val) := by
  have h := GroupScheme.Gm.pointsMulEquiv_naturality x (𝟙 _)
  rw [Category.comp_id] at h
  exact congrArg (fun v : Γ(Spec (.of A), ⊤)ˣ ↦ (Scheme.ΓSpecIso (.of A)).hom v.val) h

lemma gmCoord_apply (x : GmPts k K) : (gmCoord x : K) = evalPt (gmFun k).val x :=
  gmAffine_apply K _

variable (k) in
/-- The chart of `𝔾ₘ` by Laurent polynomials. -/
def gmChart : Over.mk (Spec.algebraMap k (LaurentPolynomial k)) ⟶ gmScheme (Spec (.of k)) :=
  (gmAffine (LaurentPolynomial k)).symm
    ⟨.T 1, .T (-1), by rw [← LaurentPolynomial.T_add]; simp, by
      rw [← LaurentPolynomial.T_add]; simp⟩

/-- The homomorphism from Laurent polynomials given by a unit. -/
def laurentHom (z : Kˣ) : LaurentPolynomial k →ₐ[k] K :=
  AddMonoidAlgebra.lift k K ℤ ((Units.coeHom K).comp (zpowersHom Kˣ z))

lemma laurentHom_T (z : Kˣ) (n : ℤ) : laurentHom (k := k) z (.T n) = ((z ^ n : Kˣ) : K) := by
  rw [laurentHom, LaurentPolynomial.T, AddMonoidAlgebra.lift_single, one_smul]
  rfl

lemma gmCoord_symm (z : Kˣ) : gmCoord.symm z =
    chartPoint (gmScheme (Spec (.of k))).hom (CommAlgCat.of k (LaurentPolynomial k))
      (gmChart k).left (Over.w (gmChart k)) (laurentHom z) := by
  rw [Equiv.symm_apply_eq]
  ext
  rw [gmCoord_apply, evalPt_chartPoint]
  have h := gmAffine_apply (LaurentPolynomial k) (gmChart k)
  rw [gmChart, MulEquiv.apply_symm_apply] at h
  refine Eq.trans ?_ (congrArg (laurentHom z) h)
  rw [laurentHom_T, zpow_one]

/-- The point `1`. -/
lemma gmCoord_symm_one : (gmCoord (k := k) (K := K)).symm 1 =
    ⟨Spec.algebraMap k K ≫ gmE _, (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) gmE_hom).trans (Category.comp_id _))⟩ := by
  rw [Equiv.symm_apply_eq]
  symm
  have h : (Over.homMk (Spec.algebraMap k K ≫ gmE _) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) gmE_hom).trans (Category.comp_id _))) :
      Over.mk (Spec.algebraMap k K) ⟶ gmScheme (Spec (.of k))) = 1 := by
    rw [Hom.one_def]
    ext
    rfl
  exact (congrArg (gmAffine K) h).trans (map_one _)

section Topology

variable [TopologicalSpace K]

lemma continuous_gmCoord_val : Continuous fun x : GmPts k K ↦ (gmCoord x : K) := by
  simp only [gmCoord_apply]
  exact continuous_evalPt _

variable [IsTopologicalRing K]

lemma continuous_laurentHom (a : LaurentPolynomial k) :
    Continuous fun z : Kˣ ↦ laurentHom z a := by
  induction a using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | C_mul_T n c =>
    have h (z : Kˣ) : laurentHom z (LaurentPolynomial.C c * .T n) =
        algebraMap k K c * ((z ^ n : Kˣ) : K) := by
      rw [map_mul, laurentHom_T]
      exact congrArg (· * _) ((laurentHom z).commutes c)
    simp only [h]
    exact continuous_const.mul (Units.continuous_val.comp (continuous_zpow n))

end Topology

end Gm

section Field

variable {k K : Type u} [CommRing k] [NontriviallyNormedField K] [Algebra k K]

open scoped PointTopology

lemma continuous_gmCoord_symm : Continuous (gmCoord (k := k) (K := K)).symm := by
  have h : ⇑(gmCoord (k := k) (K := K)).symm =
      map (gmChart k).left (Over.w (gmChart k)) ∘ affineHomeomorph _ ∘ laurentHom :=
    funext fun z ↦ (gmCoord_symm z).trans (congrFun (chartPoint_eq_map_comp_homEquivAlgHom_symm
      _ (CommAlgCat.of k (LaurentPolynomial k)) (gmChart k).left (Over.w (gmChart k))) _)
  rw [h]
  exact (continuous_map _ _).comp ((Homeomorph.continuous _).comp
    (PointTopology.continuous_iff.2 continuous_laurentHom))

/-- **The points of `𝔾ₘ` are the units, as a topological space.** -/
def gmHomeo : GmPts k K ≃ₜ Kˣ where
  toEquiv := gmCoord
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.2 continuous_gmCoord_val
  continuous_invFun := continuous_gmCoord_symm

variable [NormedAlgebra ℝ K] (c : Conj k K)

/-- The involution of `𝔾ₘ` in the coordinate. -/
lemma gmCoord_conjPt (x : GmPts k K) : (gmCoord (conjPt c x) : K) = c.c (gmCoord x) := by
  rw [gmCoord_apply, gmCoord_apply]
  have h := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom c.c.toRingHom)) (x.val.appTop (gmFun k).val)
  refine Eq.trans ?_ h
  simp only [evalPt, conjPt, Scheme.Hom.comp_appTop]
  rfl

end Field

/-! ### The unit and the loops -/

section Loops

open unitInterval Opposite

variable {k K : Type u} [CommRing k] [NontriviallyNormedField K] [Algebra k K]
  [NormedAlgebra ℝ K] (c : Conj k K)
  [CompleteSpace K] [LocallyCompactSpace K] [SecondCountableTopology K]

/-- The unit section on points. -/
lemma gmEquiv_gmUnit (U : SmFtSite (Spec (.of k))) (x : (pointsRealization c).T.obj U) :
    (pointsRealization c).gmEquiv U ((pointsRealization c).T.map ((SmFtSite.gmUnit _).app U) x) =
      ((gmCoord (k := k) (K := K)).symm 1, x) := by
  refine Prod.ext ?_ ?_
  · refine Eq.trans (Subtype.ext ?_) gmCoord_symm_one.symm
    exact (Category.assoc _ _ _).trans ((congrArg (x.val ≫ ·) (gmSec_fst U.str)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ gmE _) x.property)))
  · exact Subtype.ext ((Category.assoc _ _ _).trans
      ((congrArg (x.val ≫ ·) (gmSec_snd U.str)).trans (Category.comp_id _)))

/-- A loop of units gives a loop of points of `𝔾ₘ`. -/
def gmLoopOfUnits (ε : Bool) (e : C(I, Kˣ)) (h₀ : e 0 = 1) (h₁ : e 1 = 1)
    (h : ∀ t, c.c (e t) = e (flip ε t)) : (pointsRealization c).GmLoop ε where
  one := (gmCoord (k := k) (K := K)).symm 1
  gmEquiv_unit := gmEquiv_gmUnit c
  e := ⟨fun t ↦ gmHomeo.symm (e t), by fun_prop⟩
  e_zero := congrArg gmHomeo.symm h₀
  e_one := congrArg gmHomeo.symm h₁
  act_e t := by
    refine gmCoord.injective (Units.ext ?_)
    refine (gmCoord_conjPt c (gmCoord.symm (e t))).trans ?_
    rw [Equiv.apply_symm_apply, h]
    exact congrArg Units.val (Equiv.apply_symm_apply gmCoord (e (flip ε t))).symm

/-- The loop `t ↦ exp(2πit)` of complex units. -/
def expLoop : C(I, ℂˣ) where
  toFun t := ⟨Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)),
    Complex.exp (-(2 * Real.pi * Complex.I * (t : ℝ))), by rw [← Complex.exp_add]; simp, by
      rw [← Complex.exp_add]; simp⟩
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.2 (by
    change Continuous fun t : I ↦ Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))
    fun_prop)

lemma expLoop_val (t : I) : (expLoop t : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) :=
  rfl

lemma expLoop_zero : expLoop 0 = 1 := Units.ext (by simp [expLoop_val])

lemma expLoop_one : expLoop 1 = 1 := Units.ext (by simp [expLoop_val, Complex.exp_two_pi_mul_I])

/-- The loop in the complex points of `𝔾ₘ` over `ℂ`. -/
def complexGmLoop : complexRealization.GmLoop false :=
  gmLoopOfUnits _ false expLoop expLoop_zero expLoop_one fun _ ↦ rfl

/-- The loop in the complex points of `𝔾ₘ` over `ℝ`; complex conjugation reverses it. -/
def c2GmLoop : c2Realization.GmLoop true :=
  gmLoopOfUnits _ true expLoop expLoop_zero expLoop_one fun t ↦ by
    change (starRingEnd ℂ) (expLoop t : ℂ) = (expLoop (unitInterval.symm t) : ℂ)
    rw [expLoop_val, expLoop_val, ← Complex.exp_conj, unitInterval.coe_symm_eq]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, Complex.ofReal_sub,
      Complex.ofReal_one, mul_sub, mul_one, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div]
    rw [← Complex.exp_neg]
    ring_nf

end Loops

end AtlasOfSpheres

end
