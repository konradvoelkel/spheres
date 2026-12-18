import AtlasOfSpheres.Theory.Classical.Freudenthal
import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Sphere.Pontryagin
import TauCeti.Topology.PathSpace.Moore.Comparison.Basic
import TauCeti.Algebra.Category.ModuleCat.Injective.Semisimple
import TauCeti.AlgebraicTopology.Singular.Pontryagin.MooreLoop
import TauCeti.AlgebraicTopology.Singular.Cubical.Kunneth
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
import TauCeti.AlgebraicTopology.Cohomology.Sphere.SelfProduct

/-!
# Squares in the cohomology of the loops on a sphere

The cup square of a class of degree `m + 2` on `ΩS^(m+3)`, evaluated on the products of the
Pontryagin ring: `⟨x ⌣ x, γ · z⟩ = 2 ⟨b ⌣ c, z⟩` (`kronecker_square`), where `γ` is the fundamental
class of the bottom sphere and `b`, `c` are the two components of the pullback of `x` along
`S^(m+2) × ΩS^(m+3) → ΩS^(m+3)`. Over a field of characteristic two every such square is zero
(`singularCup_self_eq_zero`).

## Generality

`kronecker_square` holds for every map `Sᵈ⁺¹ × Y → X` with `d + 1` even and every commutative ring
of coefficients. `homologyπ_mulCycles`, `pontryaginMul_map_right`,
`singularKronecker_singularCup_self_pontryaginMul` (a cup square vanishes on a Pontryagin product
with a spherical class when `2 = 0`) and `singularCup_self_eq_zero_of_span_sphericalProducts` hold
for every topological monoid. The section on spheres is about the Moore loops on `Sⁿ⁺¹`. The
general statements belong in `ForTauCeti/`; they are here because their proofs unfold three
definitions of TauCeti that are not exposed to a module (`TopCat.singularCup`,
`TopCat.singularHomologyCrossBilinear`, `TopCat.singularKronecker`).
-/

noncomputable section

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology Metric TensorProduct

namespace AtlasOfSpheres.LoopCup

/-- Singular homology with coefficients in `k`, written with the monoidal unit. -/
abbrev Hom' (k : Type) [CommRing k] (q : ℕ) (X : TopCat.{0}) :=
  ((singularHomologyFunctor (ModuleCat.{0} k) q).obj (𝟙_ _)).obj X

section Square

variable (k : Type) [CommRing k] {X Y : TopCat.{0}} {d : ℕ}
  (ρ : TopCat.sphere.{0} (d + 1) ⊗ Y ⟶ X)

/-- **The square on a product with a sphere.** For `ρ : Sᵈ⁺¹ × Y → X` and a class `x` of even
degree `d + 1` on `X`, with components `(b, c)` of `ρ^* x`, the square `x ⌣ x` takes the value
`2 ⟨b ⌣ c, z⟩` on the image of the fundamental class times `z`. -/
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
  let x' := TopCat.singularCohomologyMap ρ (0 + (d + 1)) x
  have key := TopCat.singularCohomologySphereProdSlantEquiv_singularCup_self (k := k) Y
    (sphereBasePoint d) (p := 0) ((Nat.zero_add (d + 1)).symm ▸ hd) x'
  have key₂ := congrArg Prod.snd key
  rw [TopCat.singularCohomologySphereProdSlantEquiv_apply] at key₂
  have n₁ := ConcreteCategory.congr_hom (TopCat.singularKronecker_naturality ρ k
    (0 + 0 + (d + 1) + (d + 1)) (X.singularCup k (λ_ _).inv (λ_ _).hom (0 + (d + 1)) (0 + (d + 1))
      (0 + 0 + (d + 1) + (d + 1)) (by omega) x x))
    (TopCat.singularHomologyCrossBilinear k _ _ (d + 1) (0 + 0 + (d + 1))
      (0 + 0 + (d + 1) + (d + 1)) (by omega) (singularHomologyTopCatSphereGenerator k d) z)
  rw [← TopCat.singularCup_naturality] at n₁
  refine n₁.symm.trans ?_
  have e := TopCat.singularKronecker_singularSlant (k := k) (M := 𝟙_ (ModuleCat.{0} k))
    (TopCat.sphere.{0} (d + 1)) Y (λ_ (𝟙_ (ModuleCat.{0} k))).hom (d + 1) (0 + 0 + (d + 1))
    (0 + 0 + (d + 1) + (d + 1)) (by omega) (singularHomologyTopCatSphereGenerator k d)
    ((TopCat.sphere.{0} (d + 1) ⊗ Y).singularCup k (λ_ _).inv (λ_ _).hom (0 + (d + 1))
      (0 + (d + 1)) (0 + 0 + (d + 1) + (d + 1)) (by omega) x' x') z
  refine e.symm.trans ?_
  refine (congrArg (fun w ↦ (Y.singularKronecker (R := 𝟙_ (ModuleCat k)) (M := 𝟙_ (ModuleCat k))
    k (0 + 0 + (d + 1)) w).hom z) key₂).trans ?_
  rw [map_smul]
  rfl

end Square

section Pontryagin

variable (k : Type) [CommRing k] {G : Type} [TopologicalSpace G] [Monoid G] [ContinuousMul G]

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
  refine Eq.trans ?_ h₃
  refine congrArg _ ?_
  -- In cubical homology, the product of cycles is the image of their cross product.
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
  exact (NormalizedCubicalChain.iCycles_mulCycles (R := k) a b).symm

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
  have h₃ : (F.map (β_ S (TopCat.of G)).hom) u = ε • v := h₂
  have h₄ : TopCat.singularHomologyCrossBilinear k S (TopCat.of G) p q n (by omega) c (ε • z) =
      ε • u := map_zsmul (TopCat.singularHomologyCrossBilinear k S (TopCat.of G) p q n _ c) ε z
  have h₅ : F.map (mulBy g) (ε • u) = F.map ((𝟙 _ ⊗ₘ g) ≫ MonObj.mul) v := by
    rw [mulBy, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply, map_zsmul, h₃, hε]
  exact (h₅.symm.trans (congrArg (F.map (mulBy g)) h₄.symm))

/-- **A cup square vanishes on a Pontryagin product with a spherical class, modulo two.** For a
topological monoid `G`, a map `g : Sᵈ⁺¹ → G` with `d + 1` even, a class `x` of degree `d + 1` with
coefficients in a ring in which `2 = 0`, and a homology class `z` of degree `d + 1`:
`⟨x ⌣ x, z · g_*[Sᵈ⁺¹]⟩ = 0`.

Proof: the product is the image of a cross product `[Sᵈ⁺¹] × z` under `(s, z) ↦ z * g s`
(`pontryaginMul_map_right`), and there the square takes a value divisible by two
(`kronecker_square`). -/
theorem singularKronecker_singularCup_self_pontryaginMul (h2 : (2 : k) = 0) {d : ℕ}
    (hd : Even (d + 1)) (g : TopCat.sphere.{0} (d + 1) ⟶ TopCat.of G)
    (x : (TopCat.of G).singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k))
      (0 + (d + 1)))
    (z : Hom' k (0 + 0 + (d + 1)) (TopCat.of G)) :
    (TopCat.of G).singularKronecker k (0 + 0 + (d + 1) + (d + 1))
        ((TopCat.of G).singularCup k (λ_ _).inv (λ_ _).hom (0 + (d + 1)) (0 + (d + 1))
          (0 + 0 + (d + 1) + (d + 1)) (by omega) x x)
        (TopCat.pontryaginMul k (TopCat.of G) (0 + 0 + (d + 1)) (d + 1)
          (0 + 0 + (d + 1) + (d + 1)) rfl z
          (((singularHomologyFunctor (ModuleCat.{0} k) (d + 1)).obj (𝟙_ _)).map g
            (singularHomologyTopCatSphereGenerator k d))) = 0 := by
  refine (congrArg _ (pontryaginMul_map_right k g rfl _ z)).trans ?_
  refine (kronecker_square k (mulBy g) hd x _).trans ?_
  rw [h2, zero_smul]

/-- The Pontryagin products `z · g_*[Sᵈ⁺¹]` of a class `z` of degree `d + 1` with the image of
the fundamental class of `Sᵈ⁺¹` under a map `g : Sᵈ⁺¹ → G`: the products with a spherical
class. -/
def sphericalProducts (d : ℕ) : Set (Hom' k (0 + 0 + (d + 1) + (d + 1)) (TopCat.of G)) :=
  Set.range fun p : (TopCat.sphere.{0} (d + 1) ⟶ TopCat.of G) ×
      Hom' k (0 + 0 + (d + 1)) (TopCat.of G) ↦
    TopCat.pontryaginMul k (TopCat.of G) (0 + 0 + (d + 1)) (d + 1) (0 + 0 + (d + 1) + (d + 1)) rfl
      p.2 (((singularHomologyFunctor (ModuleCat.{0} k) (d + 1)).obj (𝟙_ _)).map p.1
        (singularHomologyTopCatSphereGenerator k d))

/-- **Cup squares vanish modulo two when the homology is spanned by products with spherical
classes.** Let `G` be a topological monoid, `F` a field of characteristic two and `d + 1` even.
If `H_{2(d+1)}(G; F)` is spanned by the products `z · g_*[Sᵈ⁺¹]`, then `x ⌣ x = 0` for every
class `x` of degree `d + 1`.

Proof: over a field a cohomology class is zero when it takes the value zero on every homology
class (TauCeti: the Kronecker pairing), and on each product the square takes the value zero
(`singularKronecker_singularCup_self_pontryaginMul`). -/
theorem singularCup_self_eq_zero_of_span_sphericalProducts (F : Type) [Field F] (h2 : (2 : F) = 0)
    {d : ℕ} (hd : Even (d + 1)) (hspan : Submodule.span F (sphericalProducts F (G := G) d) = ⊤)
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
    exact (singularKronecker_singularCup_self_pontryaginMul F h2 hd g x z).trans rfl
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

/-- The comparison $\Omega S^{n+1} \to \Omega' S^{n+1}$ is a weak homotopy equivalence: it is a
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
      left_inv := fun γ ↦ Path.ext (funext fun t ↦ e.symm_apply_apply _)
      right_inv := fun γ ↦ Path.ext (funext fun t ↦ e.apply_symm_apply _)
      continuous_toFun := ContinuousMap.continuous _
      continuous_invFun := ContinuousMap.continuous _ }
  exact (MooreLoopSpace.homotopyEquivPath (pole n)).symm.isWeakHomotopyEquivalence.comp
    E.isWeakHomotopyEquivalence

/-- `σ : Sⁿ → Ω'Sⁿ⁺¹`, with values in the Moore loops. -/
def mooreSuspension (n : ℕ) [NeZero n] : C(Sphere n, MooreLoopSphere n) :=
  (loopToMoore n).comp (suspensionLoop n)

/-- $\sigma \colon S^n \to \Omega' S^{n+1}$ is $(n + j)$-connected for $j \leq n - 1$, where
$n = m + 2$: this is `Freudenthal.isNConnected_suspensionLoop`, carried along the weak homotopy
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

/-- **The homology of `ΩSⁿ⁺¹` is generated by the class of `Sⁿ`**: every class of degree `q + n` is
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

/-- **The square of a class of degree `n` on `ΩSⁿ⁺¹`**, for `n` even: its value on the product of
the class of `Sⁿ` with a class `z` of degree `n` is twice a value of a class of degree `n`. With
coefficients in a field of characteristic two the square is therefore zero.

Proof: over a field a cohomology class is zero when it takes the value zero on every homology
class (TauCeti: the Kronecker pairing). Every class of $H_{2n}(\Omega' S^{n+1})$ is a product
$\gamma \cdot z$ of the class $\gamma$ of $S^n$ with a class $z$ of degree $n$ (`exists_eq_mulBy`),
and on it $x \smile x$ takes the value $2 \langle b \smile c, z \rangle = 0$
(`kronecker_square`). -/
theorem singularCup_self_eq_zero (F : Type) [Field F] (h2 : (2 : F) = 0) (m : ℕ)
    (hm : Even (m + 2))
    (x : (TopCat.of (MooreLoopSphere (m + 2))).singularCohomology (𝟙_ (ModuleCat.{0} F)) F
      (𝟙_ (ModuleCat.{0} F)) (0 + (m + 1 + 1))) :
    (TopCat.of (MooreLoopSphere (m + 2))).singularCup F (λ_ _).inv (λ_ _).hom (0 + (m + 1 + 1))
      (0 + (m + 1 + 1)) (0 + 0 + (m + 1 + 1) + (m + 1 + 1)) (by omega) x x = 0 := by
  have : Injective (𝟙_ (ModuleCat.{0} F)) := ModuleCat.injective_of_isSemisimpleRing F _
  refine ((TopCat.of (MooreLoopSphere (m + 2))).singularKronecker_bijective F _).1 ?_
  rw [map_zero]
  ext w
  obtain ⟨z, rfl⟩ := exists_eq_mulBy F m (0 + 0 + (m + 1 + 1)) w
  refine (kronecker_square F (mulBy (mooreSuspension' (m + 2))) hm x z).trans ?_
  rw [h2, zero_smul]
  rfl

end Sphere

end AtlasOfSpheres.LoopCup
