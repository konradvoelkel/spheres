module

public import AtlasOfSpheres.Theory.Classical.Freudenthal
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Sphere.Pontryagin
public import TauCeti.Topology.PathSpace.Moore.Comparison.Basic
public import TauCeti.Algebra.Category.ModuleCat.Injective.Semisimple
public import TauCeti.AlgebraicTopology.Singular.Pontryagin.MooreLoop
public import TauCeti.AlgebraicTopology.Singular.Cubical.Kunneth
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.SelfProduct

/-!
# Cup squares on a topological monoid, evaluated on Pontryagin products

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

For a map $`\rho \colon S^{d+1} \times Y \to X` the cup square of a class $`x` of degree $`d + 1` on
$`X` takes the value $`(1 + (-1)^{d+1}) \langle b \smile c, z \rangle` on
$`\rho_*([S^{d+1}] \times z)`, where $`(b, c)` are the two components of $`\rho^* x`. On a
topological monoid $`G` the Pontryagin product of a class $`z` with a spherical class
$`g_*[S^{d+1}]` is such an image, for $`\rho(s, y) = y \cdot g(s)`. So modulo two a cup square
vanishes on the products with spherical classes, and it is zero when these span the homology. For
the loops on a sphere they do, which is the input of `FirstStem` ($`\pi_4(S^3) \neq 0`) and of
`FreudenthalEven`.

## Main definitions

* `mulBy`: the map $`S \times G \to G`, $`(s, y) \mapsto y \cdot g(s)`.
* `sphericalProducts`: the set of Pontryagin products $`z \cdot g_*[S^{d+1}]` in
  $`H_{2(d+1)}(G; k)`.

## Main results

* `kronecker_singularCup_self`: the value of $`x \smile x` on $`\rho_*([S^{d+1}] \times z)`;
  `kronecker_square` is the case of even degree, `kronecker_singularCup_self_eq_zero` the case
  $`2 = 0`.
* `homologyπ_mulCycles`: the cubical Pontryagin product of cycles is the singular Pontryagin
  product of their classes.
* `pontryaginMul_map_right`: $`z \cdot g_* c = \pm (\mathrm{mulBy}\ g)_*(c \times z)`.
* `singularKronecker_singularCup_self_pontryaginMul`: modulo two a cup square vanishes on a
  Pontryagin product with a spherical class.
* `singularCup_self_eq_zero_of_span_sphericalProducts`: over a field of characteristic two, cup
  squares in degree $`d + 1` are zero if the products with spherical classes span
  $`H_{2(d+1)}(G)`.
* `span_sphericalProducts_mooreLoopSphere` and `singularCup_self_eq_zero`: on the Moore loops of
  $`S^{n+1}` every class of degree $`2n` is such a product, so the squares of classes of degree $`n`
  vanish modulo two.

## Generality

Everything before the section on spheres holds for every map $`S^{d+1} \times Y \to X`,
respectively every topological monoid, every commutative ring of coefficients and every $`d`; the
vanishing of squares needs a field (the Kronecker pairing has to detect cohomology classes). The
degrees are written as TauCeti's product formula for $`S^{d+1} \times Y` has them
(`0 + (d + 1)`, `0 + 0 + (d + 1) + (d + 1)`). The section on spheres is about the Moore loops on
$`S^{n+1}`. The general statements belong in `ForTauCeti/`; they are here because their proofs
unfold three definitions of TauCeti that are not exposed to a module (`TopCat.singularCup`,
`TopCat.singularHomologyCrossBilinear`, `TopCat.singularKronecker`).

## References

No source was read for this file; the argument is the standard computation of a cup product on a
product with a sphere.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology Metric TensorProduct

namespace AtlasOfSpheres.LoopCup

/-- Singular homology with coefficients in `k`, written with the monoidal unit. -/
abbrev Hom' (k : Type) [CommRing k] (q : ℕ) (X : TopCat.{0}) :=
  ((singularHomologyFunctor (ModuleCat.{0} k) q).obj (𝟙_ _)).obj X

section Square

variable (k : Type) [CommRing k] {X Y : TopCat.{0}} {d : ℕ}
  (ρ : TopCat.sphere.{0} (d + 1) ⊗ Y ⟶ X)

/-- *The square on a product with a sphere.* For $`\rho \colon S^{d+1} \times Y \to X` and a class
$`x` of degree $`d + 1` on $`X`, write $`\rho^* x = \mathrm{pr}_2^* b + \mathrm{pr}_1^* \theta
\smile \mathrm{pr}_2^* c` with $`b \in H^{d+1}(Y)` and $`c \in H^0(Y)`. Then
$$`\langle x \smile x, \rho_*([S^{d+1}] \times z) \rangle = (1 + (-1)^{d+1}) \langle b \smile c,
z \rangle`
for every class $`z \in H_{d+1}(Y)`.

Proof: by naturality the left side is $`\langle \rho^* x \smile \rho^* x, [S^{d+1}] \times z
\rangle`, which is the value on $`z` of the second component of $`\rho^* x \smile \rho^* x`. By
TauCeti's product formula (`TopCat.singularCohomologySphereProdSlantEquiv_singularCup`) that
component is $`c \smile b + (-1)^{(d+1)^2} b \smile c`, and $`c \smile b = b \smile c` because $`c`
has degree zero. -/
theorem kronecker_singularCup_self
    (x : X.singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) (0 + (d + 1)))
    (z : Hom' k (0 + 0 + (d + 1)) Y) :
    X.singularKronecker k (0 + 0 + (d + 1) + (d + 1))
        (X.singularCup k (λ_ _).inv (λ_ _).hom (0 + (d + 1)) (0 + (d + 1))
          (0 + 0 + (d + 1) + (d + 1)) (by omega) x x)
        (((singularHomologyFunctor (ModuleCat.{0} k) (0 + 0 + (d + 1) + (d + 1))).obj (𝟙_ _)).map ρ
          (TopCat.singularHomologyCrossBilinear k _ _ (d + 1) (0 + 0 + (d + 1))
            (0 + 0 + (d + 1) + (d + 1)) (by omega) (singularHomologyTopCatSphereGenerator k d) z)) =
      ((1 : ℤ) + (-1) ^ (d + 1)) • Y.singularKronecker k (0 + 0 + (d + 1))
        (Y.singularCup k (λ_ _).inv (λ_ _).hom (0 + (d + 1)) 0 (0 + 0 + (d + 1)) (by omega)
          (TopCat.singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat k)) Y (sphereBasePoint d) 0
            (TopCat.singularCohomologyMap ρ (0 + (d + 1)) x)).1
          (TopCat.singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat k)) Y (sphereBasePoint d) 0
            (TopCat.singularCohomologyMap ρ (0 + (d + 1)) x)).2) z := by
  let x' := TopCat.singularCohomologyMap ρ (0 + (d + 1)) x
  let Φ := TopCat.singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat k)) Y (sphereBasePoint d) 0
  have key := TopCat.singularCohomologySphereProdSlantEquiv_singularCup (k := k) (Y := Y)
    (sphereBasePoint d) 0 0 (Φ x') (Φ x')
  rw [show Φ.symm (Φ x') = x' from Φ.symm_apply_apply x'] at key
  have key₂ := congrArg Prod.snd key
  rw [TopCat.singularCohomologySphereProdSlantEquiv_apply] at key₂
  have n₁ := ConcreteCategory.congr_hom (TopCat.singularKronecker_naturality ρ k
    (0 + 0 + (d + 1) + (d + 1)) (X.singularCup k (λ_ _).inv (λ_ _).hom (0 + (d + 1)) (0 + (d + 1))
      (0 + 0 + (d + 1) + (d + 1)) (by omega) x x))
    (TopCat.singularHomologyCrossBilinear k _ _ (d + 1) (0 + 0 + (d + 1))
      (0 + 0 + (d + 1) + (d + 1)) (by omega) (singularHomologyTopCatSphereGenerator k d) z)
  rw [← TopCat.singularCup_naturality] at n₁
  refine n₁.symm.trans ?_
  have hb := TopCat.singularHomologyCrossBilinear_apply k (TopCat.sphere.{0} (d + 1)) Y (d + 1)
    (0 + 0 + (d + 1)) (0 + 0 + (d + 1) + (d + 1)) (by omega)
    (singularHomologyTopCatSphereGenerator k d) z
  refine (congrArg _ hb).trans ?_
  have e := TopCat.singularKronecker_singularSlant (k := k) (M := 𝟙_ (ModuleCat.{0} k))
    (TopCat.sphere.{0} (d + 1)) Y (λ_ (𝟙_ (ModuleCat.{0} k))).hom (d + 1) (0 + 0 + (d + 1))
    (0 + 0 + (d + 1) + (d + 1)) (by omega) (singularHomologyTopCatSphereGenerator k d)
    ((TopCat.sphere.{0} (d + 1) ⊗ Y).singularCup k (λ_ _).inv (λ_ _).hom (0 + (d + 1))
      (0 + (d + 1)) (0 + 0 + (d + 1) + (d + 1)) (by omega) x' x') z
  refine e.symm.trans ?_
  refine (congrArg (fun w ↦ (Y.singularKronecker (R := 𝟙_ (ModuleCat k)) (M := 𝟙_ (ModuleCat k))
    k (0 + 0 + (d + 1)) w).hom z) key₂).trans ?_
  have hsign : (-1 : ℤ) ^ ((d + 1) * (0 + (d + 1))) = (-1) ^ (d + 1) := by
    rcases Nat.even_or_odd (d + 1) with h | h
    · rw [(h.mul_right _).neg_one_pow, h.neg_one_pow]
    · rw [(h.mul ((Nat.zero_add (d + 1)).symm ▸ h)).neg_one_pow, h.neg_one_pow]
  rw [Y.singularCup_gradedComm_tensorUnit k (μ := (λ_ _).hom) (IsCommMonObj.mul_comm _)
    (show 0 + (d + 1) + 0 = 0 + 0 + (d + 1) by omega) (Φ x').1 (Φ x').2, Nat.mul_zero, pow_zero,
    hsign, ← add_smul, map_zsmul]
  rfl

/-- *The square on a product with a sphere, in even degree.* In the situation of
`kronecker_singularCup_self` with $`d + 1` even, $`\langle x \smile x, \rho_*([S^{d+1}] \times z)
\rangle = 2 \langle b \smile c, z \rangle`. -/
theorem kronecker_square (hd : Even (d + 1))
    (x : X.singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) (0 + (d + 1)))
    (z : Hom' k (0 + 0 + (d + 1)) Y) :
    X.singularKronecker k (0 + 0 + (d + 1) + (d + 1))
        (X.singularCup k (λ_ _).inv (λ_ _).hom (0 + (d + 1)) (0 + (d + 1))
          (0 + 0 + (d + 1) + (d + 1)) (by omega) x x)
        (((singularHomologyFunctor (ModuleCat.{0} k) (0 + 0 + (d + 1) + (d + 1))).obj (𝟙_ _)).map ρ
          (TopCat.singularHomologyCrossBilinear k _ _ (d + 1) (0 + 0 + (d + 1))
            (0 + 0 + (d + 1) + (d + 1)) (by omega) (singularHomologyTopCatSphereGenerator k d) z)) =
      (2 : k) • Y.singularKronecker k (0 + 0 + (d + 1))
        (Y.singularCup k (λ_ _).inv (λ_ _).hom (0 + (d + 1)) 0 (0 + 0 + (d + 1)) (by omega)
          (TopCat.singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat k)) Y (sphereBasePoint d) 0
            (TopCat.singularCohomologyMap ρ (0 + (d + 1)) x)).1
          (TopCat.singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat k)) Y (sphereBasePoint d) 0
            (TopCat.singularCohomologyMap ρ (0 + (d + 1)) x)).2) z := by
  refine (kronecker_singularCup_self k ρ x z).trans ?_
  rw [hd.neg_one_pow, one_add_one_eq_two, ← Int.cast_smul_eq_zsmul k, Int.cast_ofNat]

/-- *Modulo two the square vanishes on a product with a sphere.* In the situation of
`kronecker_singularCup_self`, if $`2 = 0` in $`k` then
$`\langle x \smile x, \rho_*([S^{d+1}] \times z) \rangle = 0`: the factor $`1 + (-1)^{d+1}` is $`2`
or $`0`. -/
theorem kronecker_singularCup_self_eq_zero (h2 : (2 : k) = 0)
    (x : X.singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) (0 + (d + 1)))
    (z : Hom' k (0 + 0 + (d + 1)) Y) :
    X.singularKronecker k (0 + 0 + (d + 1) + (d + 1))
        (X.singularCup k (λ_ _).inv (λ_ _).hom (0 + (d + 1)) (0 + (d + 1))
          (0 + 0 + (d + 1) + (d + 1)) (by omega) x x)
        (((singularHomologyFunctor (ModuleCat.{0} k) (0 + 0 + (d + 1) + (d + 1))).obj (𝟙_ _)).map ρ
          (TopCat.singularHomologyCrossBilinear k _ _ (d + 1) (0 + 0 + (d + 1))
            (0 + 0 + (d + 1) + (d + 1)) (by omega) (singularHomologyTopCatSphereGenerator k d) z)) =
      0 := by
  refine (kronecker_singularCup_self k ρ x z).trans ?_
  rcases neg_one_pow_eq_or ℤ (d + 1) with h | h
  · rw [h, one_add_one_eq_two, ← Int.cast_smul_eq_zsmul k, Int.cast_ofNat, h2, zero_smul]
  · rw [h, add_neg_cancel, zero_smul]

end Square

section Pontryagin

variable (k : Type) [CommRing k] {G : Type} [TopologicalSpace G] [Monoid G] [ContinuousMul G]

/-- In cubical homology, the class of the product of two cycles is the image of their cross
product under the multiplication. -/
theorem homologyπ_mulCycles_cross {p q : ℕ}
    (a : ((normalizedCubicalChainComplex k).obj (TopCat.of G)).cycles p)
    (b : ((normalizedCubicalChainComplex k).obj (TopCat.of G)).cycles q) :
    ((normalizedCubicalChainComplex k).obj (TopCat.of G)).homologyπ (p + q)
        (NormalizedCubicalChain.mulCycles k a b) =
      HomologicalComplex.homologyMap ((normalizedCubicalChainComplex k).map
          (MonObj.mul : TopCat.of G ⊗ TopCat.of G ⟶ TopCat.of G)) (p + q)
        (HomologicalComplex.homologyMap (cubicalCrossProduct k (TopCat.of G) (TopCat.of G)) (p + q)
          (HomologicalComplex.homologyCross ((normalizedCubicalChainComplex k).obj (TopCat.of G))
            ((normalizedCubicalChainComplex k).obj (TopCat.of G)) p q (p + q) rfl
            (((normalizedCubicalChainComplex k).obj (TopCat.of G)).homologyπ p a ⊗ₜ
              ((normalizedCubicalChainComplex k).obj (TopCat.of G)).homologyπ q b))) := by
  let K := (normalizedCubicalChainComplex k).obj (TopCat.of G)
  let m : TopCat.of G ⊗ TopCat.of G ⟶ TopCat.of G := MonObj.mul
  have c₁ := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_tensorHom_homologyCross K K p q (p + q) rfl)
    (a ⊗ₜ b)
  rw [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at c₁
  rw [c₁]
  let c := (HomologicalComplex.cyclesCross K K p q (p + q) rfl).hom (a ⊗ₜ b)
  have c₂ := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (cubicalCrossProduct k (TopCat.of G) (TopCat.of G)) (p + q)) c
  have c₃ := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    ((normalizedCubicalChainComplex k).map m) (p + q))
    (HomologicalComplex.cyclesMap (cubicalCrossProduct k (TopCat.of G) (TopCat.of G)) (p + q) c)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at c₂ c₃
  refine Eq.symm ((congrArg _ c₂).trans (c₃.trans
    (congrArg _ (HomologicalComplex.moduleCat_iCycles_injective _ _ ?_))))
  have c₄ := ConcreteCategory.congr_hom (HomologicalComplex.cyclesCross_iCycles K K p q (p + q) rfl)
    (a ⊗ₜ b)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul] at c₄
  have c₅ := ConcreteCategory.congr_hom (ι_cubicalCrossProduct_f (R := k) (X := TopCat.of G)
    (Y := TopCat.of G) (rfl : p + q = p + q)) (K.iCycles p a ⊗ₜ K.iCycles q b)
  simp only [ModuleCat.hom_comp] at c₅
  refine (HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ _ _ _).trans ?_
  refine (congrArg _ ((HomologicalComplex.moduleCat_iCycles_cyclesMap_apply _ _ _ _).trans
    (((congrArg _ c₄).trans c₅).trans (cubicalCrossProductSummand_apply k _ _ p q (p + q) rfl
      _ _)))).trans ?_
  rw [NormalizedCubicalChain.cast_rfl]
  refine Eq.trans ?_ (NormalizedCubicalChain.iCycles_mulCycles (R := k) a b).symm
  rw [normalizedCubicalChainComplexXEquiv_symm_apply, normalizedCubicalChainComplexXEquiv_apply,
    normalizedCubicalChainComplexXEquiv_apply]
  refine Eq.trans ?_ (NormalizedCubicalChain.mul_def _ _).symm
  rw [normalizedCubicalChainComplex_map_f]
  have hm : TopCat.Hom.hom m = mulMap G :=
    ContinuousMap.ext fun x ↦ (TopCat.of_mul_apply x).trans (mulMap_apply G x).symm
  rw [hm]
  rfl

/-- The cubical Pontryagin product of cycles is the singular Pontryagin product of their classes. -/
theorem homologyπ_mulCycles {p q : ℕ}
    (a : ((normalizedCubicalChainComplex k).obj (TopCat.of G)).cycles p)
    (b : ((normalizedCubicalChainComplex k).obj (TopCat.of G)).cycles q) :
    (singularCubicalHomologyIso k (TopCat.of G) (p + q)).inv
        (((normalizedCubicalChainComplex k).obj (TopCat.of G)).homologyπ (p + q)
          (NormalizedCubicalChain.mulCycles k a b)) =
      TopCat.pontryaginMul k (TopCat.of G) p q (p + q) rfl
        ((singularCubicalHomologyIso k (TopCat.of G) p).inv
          (((normalizedCubicalChainComplex k).obj (TopCat.of G)).homologyπ p a))
        ((singularCubicalHomologyIso k (TopCat.of G) q).inv
          (((normalizedCubicalChainComplex k).obj (TopCat.of G)).homologyπ q b)) := by
  let K := (normalizedCubicalChainComplex k).obj (TopCat.of G)
  let m : TopCat.of G ⊗ TopCat.of G ⟶ TopCat.of G := MonObj.mul
  -- The singular product is the image of the cross product, which is the cubical one.
  have h₁ := TopCat.pontryaginMul_map_map (k := k) (𝟙 (TopCat.of G)) (𝟙 (TopCat.of G)) p q (p + q)
    rfl ((singularCubicalHomologyIso k (TopCat.of G) p).inv (K.homologyπ p a))
      ((singularCubicalHomologyIso k (TopCat.of G) q).inv (K.homologyπ q b))
  simp only [CategoryTheory.Functor.map_id, MonoidalCategory.id_tensorHom_id,
    Category.id_comp] at h₁
  refine Eq.trans ?_ h₁.symm
  have h₂ := singularCubicalHomologyIso_inv_homologyMap_cubicalCrossProduct_homologyCross
    (X := TopCat.of G) (Y := TopCat.of G) k p q (p + q) rfl (K.homologyπ p a) (K.homologyπ q b)
  have h₃ : (singularCubicalHomologyIso k (TopCat.of G) (p + q)).inv
      (HomologicalComplex.homologyMap ((normalizedCubicalChainComplex k).map m) (p + q)
        (HomologicalComplex.homologyMap (cubicalCrossProduct k (TopCat.of G) (TopCat.of G)) (p + q)
          (HomologicalComplex.homologyCross K K p q (p + q) rfl
            (K.homologyπ p a ⊗ₜ K.homologyπ q b)))) =
      ((singularHomologyFunctor (ModuleCat.{0} k) (p + q)).obj (𝟙_ _)).map m
        (TopCat.singularHomologyCrossBilinear k (TopCat.of G) (TopCat.of G) p q (p + q) rfl
          ((singularCubicalHomologyIso k (TopCat.of G) p).inv (K.homologyπ p a))
          ((singularCubicalHomologyIso k (TopCat.of G) q).inv (K.homologyπ q b))) := by
    rw [← h₂]
    have hn := singularCubicalHomologyIso_hom_naturality (k := k) m (p + q)
    rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at hn
    exact (ConcreteCategory.congr_hom hn _).symm
  have hc := congrArg
    (fun w ↦ ((singularHomologyFunctor (ModuleCat.{0} k) (p + q)).obj (𝟙_ _)).map m w)
    (TopCat.singularHomologyCrossBilinear_apply k (TopCat.of G) (TopCat.of G) p q (p + q) rfl
      ((singularCubicalHomologyIso k (TopCat.of G) p).inv (K.homologyπ p a))
      ((singularCubicalHomologyIso k (TopCat.of G) q).inv (K.homologyπ q b)))
  refine Eq.trans ?_ (h₃.trans hc)
  exact congrArg _ (homologyπ_mulCycles_cross k a b)

/-- The map `S × G → G`, `(s, z) ↦ z * g s`, for a map `g : S → G` to a topological monoid. -/
def mulBy {S : TopCat.{0}} (g : S ⟶ TopCat.of G) : S ⊗ TopCat.of G ⟶ TopCat.of G :=
  (β_ _ _).hom ≫ (𝟙 _ ⊗ₘ g) ≫ MonObj.mul

/-- A Pontryagin product with a class pushed forward along `g` is, up to sign, the image of a cross
product under `(s, z) ↦ z * g s`. -/
theorem pontryaginMul_map_right {S : TopCat.{0}} (g : S ⟶ TopCat.of G) {p q n : ℕ}
    (h : q + p = n) (c : Hom' k p S) (z : Hom' k q (TopCat.of G)) :
    TopCat.pontryaginMul k (TopCat.of G) q p n h z
        (((singularHomologyFunctor (ModuleCat.{0} k) p).obj (𝟙_ _)).map g c) =
      ((singularHomologyFunctor (ModuleCat.{0} k) n).obj (𝟙_ _)).map (mulBy g)
        (TopCat.singularHomologyCrossBilinear k S (TopCat.of G) p q n (by omega) c
          (((-1 : ℤ) ^ (p * q)) • z)) := by
  have h₁ := TopCat.pontryaginMul_map_map (k := k) (𝟙 (TopCat.of G)) g q p n h z c
  rw [CategoryTheory.Functor.map_id] at h₁
  refine Eq.trans h₁ ?_
  have h₂ := ConcreteCategory.congr_hom
    (TopCat.singularHomologyCross_comp_map_leftUnitor_comp_map_braiding (C := ModuleCat.{0} k)
      S (TopCat.of G) p q n (by omega)) (c ⊗ₜ z)
  simp only [ModuleCat.hom_zsmul] at h₂
  let ε : ℤ := (-1) ^ (p * q)
  let F := (singularHomologyFunctor (ModuleCat.{0} k) n).obj (𝟙_ (ModuleCat.{0} k))
  let u : F.obj (S ⊗ TopCat.of G) :=
    TopCat.singularHomologyCrossBilinear k S (TopCat.of G) p q n (by omega) c z
  let v : F.obj (TopCat.of G ⊗ S) :=
    TopCat.singularHomologyCrossBilinear k (TopCat.of G) S q p n h z c
  have hε {M : Type} [AddCommGroup M] (x : M) : ε • (ε • x) = x := by
    rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  have hu : u = _ := TopCat.singularHomologyCrossBilinear_apply k S (TopCat.of G) p q n _ c z
  have hv : v = _ := TopCat.singularHomologyCrossBilinear_apply k (TopCat.of G) S q p n h z c
  have h₃ : (F.map (β_ S (TopCat.of G)).hom) u = ε • v := by rw [hu, hv]; exact h₂
  have h₄ : TopCat.singularHomologyCrossBilinear k S (TopCat.of G) p q n (by omega) c (ε • z) =
      ε • u := map_zsmul (TopCat.singularHomologyCrossBilinear k S (TopCat.of G) p q n _ c) ε z
  have h₅ : F.map (mulBy g) (ε • u) = F.map ((𝟙 _ ⊗ₘ g) ≫ MonObj.mul) v := by
    rw [mulBy, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply, map_zsmul, h₃, hε]
  rw [← hv]
  exact (h₅.symm.trans (congrArg (F.map (mulBy g)) h₄.symm))

/-- *A cup square vanishes on a Pontryagin product with a spherical class, modulo two.* For a
topological monoid $`G`, a map $`g \colon S^{d+1} \to G`, a class $`x` of degree $`d + 1` with
coefficients in a ring in which $`2 = 0`, and a homology class $`z` of degree $`d + 1`:
$`\langle x \smile x, z \cdot g_*[S^{d+1}] \rangle = 0`.

Proof: the product is the image of a cross product $`[S^{d+1}] \times z` under
$`(s, y) \mapsto y \cdot g(s)` (`pontryaginMul_map_right`), and there the square takes the value
zero (`kronecker_singularCup_self_eq_zero`). -/
theorem singularKronecker_singularCup_self_pontryaginMul (h2 : (2 : k) = 0) {d : ℕ}
    (g : TopCat.sphere.{0} (d + 1) ⟶ TopCat.of G)
    (x : (TopCat.of G).singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k))
      (0 + (d + 1)))
    (z : Hom' k (0 + 0 + (d + 1)) (TopCat.of G)) :
    (TopCat.of G).singularKronecker k (0 + 0 + (d + 1) + (d + 1))
        ((TopCat.of G).singularCup k (λ_ _).inv (λ_ _).hom (0 + (d + 1)) (0 + (d + 1))
          (0 + 0 + (d + 1) + (d + 1)) (by omega) x x)
        (TopCat.pontryaginMul k (TopCat.of G) (0 + 0 + (d + 1)) (d + 1)
          (0 + 0 + (d + 1) + (d + 1)) rfl z
          (((singularHomologyFunctor (ModuleCat.{0} k) (d + 1)).obj (𝟙_ _)).map g
            (singularHomologyTopCatSphereGenerator k d))) = 0 :=
  (congrArg _ (pontryaginMul_map_right k g rfl _ z)).trans
    (kronecker_singularCup_self_eq_zero k (mulBy g) h2 x _)

/-- The Pontryagin products $`z \cdot g_*[S^{d+1}]` of a class $`z` of degree $`d + 1` with the
image of the fundamental class of $`S^{d+1}` under a map $`g \colon S^{d+1} \to G`: the products
with a spherical class, a subset of $`H_{2(d+1)}(G; k)`. -/
def sphericalProducts (d : ℕ) : Set (Hom' k (0 + 0 + (d + 1) + (d + 1)) (TopCat.of G)) :=
  Set.range fun p : (TopCat.sphere.{0} (d + 1) ⟶ TopCat.of G) ×
      Hom' k (0 + 0 + (d + 1)) (TopCat.of G) ↦
    TopCat.pontryaginMul k (TopCat.of G) (0 + 0 + (d + 1)) (d + 1) (0 + 0 + (d + 1) + (d + 1)) rfl
      p.2 (((singularHomologyFunctor (ModuleCat.{0} k) (d + 1)).obj (𝟙_ _)).map p.1
        (singularHomologyTopCatSphereGenerator k d))

/-- *Cup squares vanish modulo two when the homology is spanned by products with spherical
classes.* Let $`G` be a topological monoid and $`F` a field of characteristic two. If
$`H_{2(d+1)}(G; F)` is spanned by the products $`z \cdot g_*[S^{d+1}]`, then $`x \smile x = 0` for
every class $`x` of degree $`d + 1`.

Proof: over a field a cohomology class is zero when it takes the value zero on every homology class
(TauCeti: the Kronecker pairing), and on each product the square takes the value zero
(`singularKronecker_singularCup_self_pontryaginMul`). -/
theorem singularCup_self_eq_zero_of_span_sphericalProducts (F : Type) [Field F] (h2 : (2 : F) = 0)
    {d : ℕ} (hspan : Submodule.span F (sphericalProducts F (G := G) d) = ⊤)
    (x : (TopCat.of G).singularCohomology (𝟙_ (ModuleCat.{0} F)) F (𝟙_ (ModuleCat.{0} F))
      (0 + (d + 1))) :
    (TopCat.of G).singularCup F (λ_ _).inv (λ_ _).hom (0 + (d + 1)) (0 + (d + 1))
      (0 + 0 + (d + 1) + (d + 1)) (by omega) x x = 0 := by
  have : Injective (𝟙_ (ModuleCat.{0} F)) := ModuleCat.injective_of_isSemisimpleRing F _
  refine ((TopCat.of G).singularKronecker_bijective F _).1 ?_
  rw [map_zero]
  ext w
  have hw : w ∈ Submodule.span F (sphericalProducts F (G := G) d) := hspan ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨g, z⟩, rfl⟩ := hw
    exact (singularKronecker_singularCup_self_pontryaginMul F h2 g x z).trans rfl
  | zero => exact (map_zero _).trans (map_zero _).symm
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul r a _ ha => rw [map_smul, map_smul, ha]

end Pontryagin

section Sphere

open Freudenthal

/-- The base point of `Sⁿ⁺¹` used by TauCeti for its loop space. -/
abbrev pole (n : ℕ) : sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1 :=
  spherePolePoint (ι := Fin (n + 1 + 1)) (n := n + 1) (Fintype.card_fin _)

/-- The Moore loops on `Sⁿ⁺¹`, a topological monoid weakly equivalent to `ΩSⁿ⁺¹`. -/
abbrev MooreLoopSphere (n : ℕ) : Type :=
  MooreLoopSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) (pole n)

/-- The comparison `ΩSⁿ⁺¹ → Ω'Sⁿ⁺¹` of the loops at the base point of the atlas with the Moore
loops at the pole. -/
def loopToMoore (n : ℕ) : C(LoopSphere n, MooreLoopSphere n) :=
  (MooreLoopSpace.homotopyEquivPath (pole n)).symm.toFun.comp
    ((sphereMove (Sphere.pt (n + 1)) (pole n)).toContinuousMap.loopMap (sphereMove_apply _ _))

/-- The comparison $`\Omega S^{n+1} \to \Omega' S^{n+1}` is a weak homotopy equivalence: it is a
homeomorphism of loop spaces (the change of the base point by `sphereMove`) followed by the
homotopy equivalence of the loops with the Moore loops (TauCeti). -/
lemma isWeakHomotopyEquivalence_loopToMoore (n : ℕ) :
    (loopToMoore n).IsWeakHomotopyEquivalence := by
  let e := sphereMove (Sphere.pt (n + 1)) (pole n)
  have he : e (Sphere.pt (n + 1)) = pole n := sphereMove_apply _ _
  have he' : e.symm (pole n) = Sphere.pt (n + 1) := by rw [← he, e.symm_apply_apply]
  let E : LoopSphere n ≃ₜ Path (pole n) (pole n) :=
    { toFun := e.toContinuousMap.loopMap he
      invFun := e.symm.toContinuousMap.loopMap he'
      left_inv := fun γ ↦ Path.ext (funext fun t ↦ (ContinuousMap.loopMap_apply _ _ _ t).trans
        ((congrArg _ (ContinuousMap.loopMap_apply _ _ _ t)).trans (e.symm_apply_apply _)))
      right_inv := fun γ ↦ Path.ext (funext fun t ↦ (ContinuousMap.loopMap_apply _ _ _ t).trans
        ((congrArg _ (ContinuousMap.loopMap_apply _ _ _ t)).trans (e.apply_symm_apply _)))
      continuous_toFun := ContinuousMap.continuous _
      continuous_invFun := ContinuousMap.continuous _ }
  exact (MooreLoopSpace.homotopyEquivPath (pole n)).symm.isWeakHomotopyEquivalence.comp
    E.isWeakHomotopyEquivalence

/-- `σ : Sⁿ → Ω'Sⁿ⁺¹`, with values in the Moore loops. -/
def mooreSuspension (n : ℕ) [NeZero n] : C(Sphere n, MooreLoopSphere n) :=
  (loopToMoore n).comp (suspensionLoop n)

/-- $`\sigma \colon S^n \to \Omega' S^{n+1}` is $`(n + j)`-connected for $`j \leq n - 1`, where
$`n = m + 2`: this is `Freudenthal.isNConnected_suspensionLoop`, carried along the weak homotopy
equivalence `loopToMoore`. -/
lemma isNConnected_mooreSuspension (m : ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    (mooreSuspension (m + 2)).IsNConnected (m + j + 2) :=
  (isWeakHomotopyEquivalence_loopToMoore _).isNConnected_comp_iff.2
    (isNConnected_suspensionLoop m j hj)

/-- `σ` on the model of the sphere in mathlib's `TopCat`. -/
def mooreSuspension' (n : ℕ) [NeZero n] : TopCat.sphere.{0} n ⟶ TopCat.of (MooreLoopSphere n) :=
  TopCat.ofHom ((mooreSuspension n).comp ⟨ULift.down, continuous_uliftDown⟩)

variable (k : Type) [CommRing k]

/-- The fundamental class of `Sⁿ` generates `Hₙ(ΩSⁿ⁺¹)`. -/
theorem exists_eq_map_mooreSuspension' (m : ℕ)
    (y : Hom' k (m + 2) (TopCat.of (MooreLoopSphere (m + 2)))) :
    ∃ r : k, y = ((singularHomologyFunctor (ModuleCat.{0} k) (m + 2)).obj (𝟙_ _)).map
      (mooreSuspension' (m + 2)) (r • singularHomologyTopCatSphereGenerator k (m + 1)) := by
  have h : ((mooreSuspension (m + 2)).comp
      ⟨ULift.down.{0}, continuous_uliftDown⟩).IsNConnected (m + 2) :=
    (Homeomorph.ulift.{0}.isWeakHomotopyEquivalence).isNConnected_comp_iff'.2
      (isNConnected_mooreSuspension m (Nat.zero_le _))
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective _).1 (h.epi_singularHomologyMap k le_rfl) y
  obtain ⟨r, rfl⟩ := exists_eq_smul_singularHomologyTopCatSphereGenerator k (m + 1) c
  exact ⟨r, hc.symm⟩

/-- *The homology of `ΩSⁿ⁺¹` is generated by the class of `Sⁿ`*: every class of degree `q + n` is
the product of a class of degree `q` and the image of the fundamental class of `Sⁿ`. -/
theorem exists_eq_mulBy (m q : ℕ)
    (w : Hom' k (q + (m + 2)) (TopCat.of (MooreLoopSphere (m + 2)))) :
    ∃ z : Hom' k q (TopCat.of (MooreLoopSphere (m + 2))),
      w = ((singularHomologyFunctor (ModuleCat.{0} k) (q + (m + 2))).obj (𝟙_ _)).map
        (mulBy (mooreSuspension' (m + 2)))
        (TopCat.singularHomologyCrossBilinear k _ _ (m + 2) q (q + (m + 2)) (by omega)
          (singularHomologyTopCatSphereGenerator k (m + 1)) z) := by
  let G := TopCat.of (MooreLoopSphere (m + 2))
  let K := (normalizedCubicalChainComplex k).obj G
  let h := Fintype.card_fin (m + 2 + 1 + 1)
  -- Every class is a product with the class `y` of the boundary loops of the top cell.
  obtain ⟨y, z, rfl⟩ : ∃ y z, w = TopCat.pontryaginMul k G q (m + 2) (q + (m + 2)) rfl z y := by
    obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective _).1
      (inferInstance : Epi (K.homologyπ (q + (m + 2))))
      ((singularCubicalHomologyIso k G (q + (m + 2))).hom w)
    obtain ⟨z, hz⟩ := exists_homologyπ_eq_mulCycles_sphereBoundaryLoopCycle h k q (by omega) c
    refine ⟨_, _, Eq.trans ?_ (homologyπ_mulCycles k z (sphereBoundaryLoopCycle h k))⟩
    refine Eq.trans ?_ (congrArg (singularCubicalHomologyIso k G (q + (m + 2))).inv
      (hc.symm.trans hz))
    exact (ConcreteCategory.congr_hom (singularCubicalHomologyIso k G _).hom_inv_id w).symm
  -- The class `y` comes from the sphere.
  obtain ⟨r, rfl⟩ := exists_eq_map_mooreSuspension' k m y
  refine ⟨r • (((-1 : ℤ) ^ ((m + 2) * q)) • z),
    (pontryaginMul_map_right k (mooreSuspension' (m + 2)) rfl _ z).trans (congrArg _ ?_)⟩
  let B := TopCat.singularHomologyCrossBilinear k (TopCat.sphere.{0} (m + 2)) G (m + 2) q
    (q + (m + 2)) (by omega)
  let γ : ((singularChains k).obj (TopCat.sphere.{0} (m + 2))).homology (m + 2) :=
    singularHomologyTopCatSphereGenerator k (m + 1)
  let z' : ((singularChains k).obj G).homology q := ((-1 : ℤ) ^ ((m + 2) * q)) • z
  exact (LinearMap.map_smul₂ B r γ z').trans ((B γ).map_smul r z').symm

/-- *Every class of $`H_{2n}(\Omega' S^{n+1})` is a product with a spherical class*, $`n = m + 2`:
the products $`z \cdot \sigma_*[S^n]` with the class of the bottom sphere are all of
$`H_{2n}(\Omega' S^{n+1}; k)`.

Proof: every class is the image of a cross product $`[S^n] \times z` under
$`(s, y) \mapsto y \cdot \sigma(s)` (`exists_eq_mulBy`), and that image is the Pontryagin product
$`\pm z \cdot \sigma_*[S^n]` (`pontryaginMul_map_right`). -/
theorem span_sphericalProducts_mooreLoopSphere (m : ℕ) :
    Submodule.span k (sphericalProducts k (G := MooreLoopSphere (m + 2)) (m + 1)) = ⊤ := by
  refine top_unique fun w _ ↦ Submodule.subset_span ?_
  obtain ⟨z, rfl⟩ := exists_eq_mulBy k m (0 + 0 + (m + 1 + 1)) w
  let ε : ℤ := (-1) ^ ((m + 1 + 1) * (0 + 0 + (m + 1 + 1)))
  have hε : ε • (ε • z) = z := by
    rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  refine ⟨(mooreSuspension' (m + 2), ε • z), ?_⟩
  exact (pontryaginMul_map_right k (mooreSuspension' (m + 2)) rfl _ (ε • z)).trans
    (congrArg (fun t ↦ ((singularHomologyFunctor (ModuleCat.{0} k) _).obj (𝟙_ _)).map
      (mulBy (mooreSuspension' (m + 2)))
      (TopCat.singularHomologyCrossBilinear k _ _ (m + 2) (0 + 0 + (m + 1 + 1)) _ (by omega)
        (singularHomologyTopCatSphereGenerator k (m + 1)) t)) hε)

/-- *The square of a class of degree $`n` on $`\Omega' S^{n+1}` is zero modulo two*, $`n = m + 2`,
with coefficients in a field of characteristic two.

Proof: every class of $`H_{2n}(\Omega' S^{n+1})` is a product with a spherical class
(`span_sphericalProducts_mooreLoopSphere`), and squares vanish on those
(`singularCup_self_eq_zero_of_span_sphericalProducts`). -/
theorem singularCup_self_eq_zero (F : Type) [Field F] (h2 : (2 : F) = 0) (m : ℕ)
    (x : (TopCat.of (MooreLoopSphere (m + 2))).singularCohomology (𝟙_ (ModuleCat.{0} F)) F
      (𝟙_ (ModuleCat.{0} F)) (0 + (m + 1 + 1))) :
    (TopCat.of (MooreLoopSphere (m + 2))).singularCup F (λ_ _).inv (λ_ _).hom (0 + (m + 1 + 1))
      (0 + (m + 1 + 1)) (0 + 0 + (m + 1 + 1) + (m + 1 + 1)) (by omega) x x = 0 :=
  singularCup_self_eq_zero_of_span_sphericalProducts F h2
    (span_sphericalProducts_mooreLoopSphere F m) x

end Sphere

end AtlasOfSpheres.LoopCup
