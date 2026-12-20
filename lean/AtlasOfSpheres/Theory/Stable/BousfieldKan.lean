import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import AtlasOfSpheres.TauCeti
import TauCeti.AlgebraicTopology.Homotopy.SingularSet

/-!
# The Bousfield–Kan completion of a space, and the `ℓ`-completed spheres

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

Source: A. K. Bousfield, D. M. Kan, *Homotopy Limits, Completions and Localizations*, Lecture Notes
in Mathematics 304 (1972), Chapter I; "space" there means simplicial set.

## Main definitions

* `affineMonad R` (2.1, p. 14, in each simplicial degree): `R X` is the set of the formal
  `R`-linear combinations `∑ rᵢ xᵢ` of elements of `X` with `∑ rᵢ = 1`, with the unit
  `φ x = 1 x` and the multiplication `ψ` that evaluates a combination of combinations.
  `freeAffineMonad R` is the triple `{R, φ, ψ}` on simplicial sets.
* `resolutionTerm`, `coface`, `codegeneracy` (4.1, pp. 20–21): the cosimplicial resolution, with
  `(RX)ᵏ = Rᵏ⁺¹ X`, `dⁱ = Rⁱ φ Rᵏ⁻ⁱ` and `sⁱ = Rⁱ ψ Rᵏ⁻ⁱ`.
* `completion R X` (3.3, p. 19, and 4.2, p. 21): `R_∞ X = Tot RX`, whose `q`-simplices are the
  cosimplicial maps `Δ × Δ[q] ⟶ RX`: the families of maps `Δ[k] × Δ[q] ⟶ Rᵏ⁺¹ X` which commute
  with the cofaces and the codegeneracies. (These generate the maps of the simplex category, so
  the definition does not use the cosimplicial identities, which are not proved here.)
* `toCompletion R X`: the natural map `φ : X ⟶ R_∞ X` (4.2, p. 21).
* `EtalePi ℓ n i`: `πᵢ` of (the realization of) the `𝔽_ℓ`-completion of the singular simplicial set
  of the sphere `Sⁿ`, and `completionHom ℓ n i : πᵢ(Sⁿ) ⟶ EtalePi ℓ n i`, the map that `φ` induces.

The singular simplicial set is taken as the simplicial sphere because the topological `πᵢ(Sⁿ)` maps
to its homotopy groups without a choice; the completion depends only on the homology, so another
simplicial model of `Sⁿ` gives a homotopy equivalent completion (Bousfield–Kan, Ch. I, §1 (i),
p. 11; not formalized).

Not here, and not stated: that `R_∞ X` is a Kan complex (4.2), that `EtalePi ℓ n i` is
`πᵢ(Sⁿ) ⊗ ℤ_ℓ` (Ch. VI, 5.2; the atlas's map rule `bousfield_kan_completion` states it), and that it
is the homotopy group of the étale homotopy type of a motivic sphere.

## Generality

Any commutative ring `R` and any simplicial set `X`, in any universe; the atlas uses `R = 𝔽_ℓ` and
the singular simplicial sets of spheres.

## References

* A. K. Bousfield, D. M. Kan, *Homotopy Limits, Completions and Localizations*, Lecture Notes in
  Mathematics 304 (1972), Ch. I: 2.1 (p. 14), 3.3 (p. 19), 4.1 and 4.2 (pp. 20–21), as cited
  above.
-/

open CategoryTheory MonoidalCategory Opposite

namespace AtlasOfSpheres

universe u

/-- Maps of sets agree when they agree on elements (`ext` also unfolds the elements). -/
theorem types_hom_ext {X Y : Type u} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g :=
  ConcreteCategory.hom_ext f g h

/-! ## Affine combinations -/

section Affine

variable (R : Type u) [CommRing R]

/-- The sum of the coefficients of a formal linear combination. -/
noncomputable def coeffSum (X : Type u) : (X →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun _ ↦ (1 : R)

/-- The formal `R`-linear combinations of elements of `X` with coefficient sum `1`. -/
@[ext]
structure AffineCombination (X : Type u) : Type u where
  /-- The underlying linear combination. -/
  val : X →₀ R
  sum_eq : coeffSum R X val = 1

variable {R}

namespace AffineCombination

variable {X Y Z : Type u}

/-- The map of affine combinations that a map of sets induces. -/
noncomputable def map (g : X → Y) (f : AffineCombination R X) : AffineCombination R Y :=
  ⟨Finsupp.mapDomain g f.val, by
    rw [coeffSum, Finsupp.linearCombination_mapDomain]
    exact f.sum_eq⟩

/-- The combination `1 x`. -/
noncomputable def single (x : X) : AffineCombination R X :=
  ⟨Finsupp.single x 1, by simp [coeffSum]⟩

/-- The evaluation of a combination of combinations. -/
noncomputable def join (f : AffineCombination R (AffineCombination R X)) :
    AffineCombination R X :=
  ⟨Finsupp.linearCombination R val f.val, by
    rw [Finsupp.apply_linearCombination]
    have h : (coeffSum R X ∘ (val : AffineCombination R X → X →₀ R)) = fun _ ↦ 1 :=
      funext fun g ↦ g.sum_eq
    rw [h]
    exact f.sum_eq⟩

/-- The map of affine combinations along the identity is the identity. -/
theorem map_id (f : AffineCombination R X) : map id f = f :=
  AffineCombination.ext Finsupp.mapDomain_id

/-- The map of affine combinations is functorial. -/
theorem map_comp (g : X → Y) (h : Y → Z) (f : AffineCombination R X) :
    map (h ∘ g) f = map h (map g f) :=
  AffineCombination.ext Finsupp.mapDomain_comp

/-- The map of affine combinations sends `1 x` to `1 (g x)`. -/
theorem map_single (g : X → Y) (x : X) : map g (single x : AffineCombination R X) = single (g x) :=
  AffineCombination.ext Finsupp.mapDomain_single

/-- Evaluation of combinations of combinations is natural. -/
theorem join_map (g : X → Y) (f : AffineCombination R (AffineCombination R X)) :
    join (map (map g) f) = map g (join f) := by
  refine AffineCombination.ext ?_
  simp only [join, map]
  rw [Finsupp.linearCombination_mapDomain]
  exact (Finsupp.apply_linearCombination R (Finsupp.lmapDomain R R g) val f.val).symm

/-- Evaluation is associative: the two ways of evaluating a triple combination agree. -/
theorem join_join (f : AffineCombination R (AffineCombination R (AffineCombination R X))) :
    join (map join f) = join (join f) := by
  refine AffineCombination.ext ?_
  simp only [join, map]
  rw [Finsupp.linearCombination_mapDomain]
  exact (Finsupp.apply_linearCombination R (Finsupp.linearCombination R val) val f.val).symm

/-- Evaluating `1 f` gives `f`. -/
theorem join_single (f : AffineCombination R X) : join (single f) = f := by
  refine AffineCombination.ext ?_
  simp only [join, single]
  rw [Finsupp.linearCombination_single, one_smul]

/-- Evaluating the combination of the `1 x` with the coefficients of `f` gives `f`. -/
theorem join_map_single (f : AffineCombination R X) : join (map single f) = f := by
  refine AffineCombination.ext ?_
  simp only [join, map]
  rw [Finsupp.linearCombination_mapDomain]
  rw [Finsupp.linearCombination_apply]
  refine (Finsupp.sum_congr fun x _ ↦ ?_).trans (Finsupp.sum_single f.val)
  exact (Finsupp.smul_single _ _ _).trans (by rw [smul_eq_mul, mul_one])

end AffineCombination

variable (R)

open AffineCombination in
/-- **The triple `{R, φ, ψ}`** of Bousfield and Kan (Ch. I, 2.1, p. 14) in one simplicial degree:
affine combinations, as a monad on sets. -/
noncomputable def affineMonad : CategoryTheory.Monad (Type u) where
  obj X := AffineCombination R X
  map g := ↾(map g)
  map_id _ := types_hom_ext fun f ↦ map_id f
  map_comp g h := types_hom_ext fun f ↦ map_comp g h f
  η := { app := fun _ ↦ ↾single
         naturality := fun _ _ g ↦ types_hom_ext fun x ↦ (map_single g x).symm }
  μ := { app := fun _ ↦ ↾join
         naturality := fun _ _ g ↦ types_hom_ext fun f ↦ join_map g f }
  assoc _ := types_hom_ext fun f ↦ join_join f
  left_unit _ := types_hom_ext fun f ↦ join_single f
  right_unit _ := types_hom_ext fun f ↦ join_map_single f

/-- **The triple `{R, φ, ψ}` on simplicial sets** (Bousfield–Kan, Ch. I, 2.1, p. 14). -/
noncomputable def freeAffineMonad : CategoryTheory.Monad SSet.{u} where
  toFunctor := (Functor.whiskeringRight _ _ _).obj (affineMonad R).toFunctor
  η := { app := fun X ↦ { app := fun n ↦ (affineMonad R).η.app (X.obj n)
                          naturality := fun _ _ θ ↦ (affineMonad R).η.naturality (X.map θ) }
         naturality := fun _ _ f ↦ NatTrans.ext (funext fun n ↦
          (affineMonad R).η.naturality (f.app n)) }
  μ := { app := fun X ↦ { app := fun n ↦ (affineMonad R).μ.app (X.obj n)
                          naturality := fun _ _ θ ↦ (affineMonad R).μ.naturality (X.map θ) }
         naturality := fun _ _ f ↦ NatTrans.ext (funext fun n ↦
          (affineMonad R).μ.naturality (f.app n)) }
  assoc X := NatTrans.ext (funext fun n ↦ (affineMonad R).assoc (X.obj n))
  left_unit X := NatTrans.ext (funext fun n ↦ (affineMonad R).left_unit (X.obj n))
  right_unit X := NatTrans.ext (funext fun n ↦ (affineMonad R).right_unit (X.obj n))

end Affine

/-! ## The cosimplicial resolution of a monad -/

section Resolution

variable {C : Type*} [Category C] (T : CategoryTheory.Monad C) (X : C)

/-- `Tᵏ X`; the cosimplicial resolution has `Tᵏ⁺¹ X` in codimension `k`. -/
def resolutionTerm : ℕ → C
  | 0 => X
  | k + 1 => T.obj (resolutionTerm k)

/-- `Tⁱ φ Tᵏ⁻ⁱ : Tᵏ X ⟶ Tᵏ⁺¹ X`, the coface `dⁱ` from codimension `k - 1` to `k`. -/
def coface : (k : ℕ) → Fin (k + 1) → (resolutionTerm T X k ⟶ resolutionTerm T X (k + 1))
  | 0, _ => T.η.app X
  | k + 1, i => Fin.cases (T.η.app (resolutionTerm T X (k + 1))) (fun i ↦ T.map (coface k i)) i

/-- `Tⁱ ψ Tᵏ⁻ⁱ : Tᵏ⁺² X ⟶ Tᵏ⁺¹ X`, the codegeneracy `sⁱ` from codimension `k + 1` to `k`. -/
def codegeneracy :
    (k : ℕ) → Fin (k + 1) → (resolutionTerm T X (k + 2) ⟶ resolutionTerm T X (k + 1))
  | 0, _ => T.μ.app X
  | k + 1, i => Fin.cases (T.μ.app (resolutionTerm T X (k + 1)))
      (fun i ↦ T.map (codegeneracy k i)) i

/-- The augmentation `X ⟶ Tᵏ X`. -/
def augmentation : (k : ℕ) → (X ⟶ resolutionTerm T X k)
  | 0 => 𝟙 X
  | k + 1 => augmentation k ≫ T.η.app (resolutionTerm T X k)

/-- The unit followed by the multiplication of a monad is the identity, after any map. -/
theorem comp_η_μ {A Y : C} (a : A ⟶ T.obj Y) : (a ≫ T.η.app (T.obj Y)) ≫ T.μ.app Y = a :=
  (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (T.left_unit Y)).trans (Category.comp_id a))

/-- The unit of a monad is natural, after any map. -/
theorem comp_η_map {A Y Z : C} (a : A ⟶ Y) (g : Y ⟶ Z) :
    (a ≫ T.η.app Y) ≫ T.map g = (a ≫ g) ≫ T.η.app Z :=
  (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (T.η.naturality g).symm).trans
    (Category.assoc _ _ _).symm)

/-- The augmentation is compatible with every coface. -/
theorem augmentation_coface : ∀ (k : ℕ) (i : Fin (k + 1)),
    augmentation T X k ≫ coface T X k i = augmentation T X (k + 1)
  | 0, _ => rfl
  | k + 1, i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      exact (comp_η_map T (augmentation T X k) (coface T X k i)).trans
        (congrArg (· ≫ T.η.app _) (augmentation_coface k i))

/-- The augmentation is compatible with every codegeneracy. -/
theorem augmentation_codegeneracy : ∀ (k : ℕ) (i : Fin (k + 1)),
    augmentation T X (k + 2) ≫ codegeneracy T X k i = augmentation T X (k + 1)
  | 0, _ => comp_η_μ T (augmentation T X 1)
  | k + 1, i => by
    induction i using Fin.cases with
    | zero => exact comp_η_μ T (augmentation T X (k + 2))
    | succ i =>
      exact (comp_η_map T (augmentation T X (k + 2)) (codegeneracy T X k i)).trans
        (congrArg (· ≫ T.η.app _) (augmentation_codegeneracy k i))

end Resolution

/-! ## The total space -/

section Tot

open scoped Simplicial

variable (T : CategoryTheory.Monad SSet.{u}) (X : SSet.{u})

/-- A cosimplicial map `Δ × K ⟶ TX`: the simplices of the total space for `K = Δ[q]`. -/
@[ext]
structure CosimplicialMap (K : SSet.{u}) where
  /-- The map in codimension `k`. -/
  f (k : ℕ) : Δ[k] ⊗ K ⟶ resolutionTerm T X (k + 1)
  coface_comm (k : ℕ) (i : Fin (k + 2)) :
    SSet.stdSimplex.δ i ▷ K ≫ f (k + 1) = f k ≫ coface T X (k + 1) i
  codegeneracy_comm (k : ℕ) (i : Fin (k + 1)) :
    SSet.stdSimplex.σ i ▷ K ≫ f k = f (k + 1) ≫ codegeneracy T X k i

/-- Precomposition of a cosimplicial map `Δ × K ⟶ TX` with `K' ⟶ K`. -/
def CosimplicialMap.precomp {K K' : SSet.{u}} (g : K' ⟶ K) (φ : CosimplicialMap T X K) :
    CosimplicialMap T X K' where
  f k := Δ[k] ◁ g ≫ φ.f k
  coface_comm k i := by
    rw [← whisker_exchange_assoc, φ.coface_comm, Category.assoc]
  codegeneracy_comm k i := by
    rw [← whisker_exchange_assoc, φ.codegeneracy_comm, Category.assoc]

/-- **The total space of the cosimplicial resolution** (Bousfield–Kan, Ch. I, 3.3, p. 19): its
`q`-simplices are the cosimplicial maps `Δ × Δ[q] ⟶ TX`. -/
def totalSpace : SSet.{u} where
  obj q := CosimplicialMap T X (SSet.stdSimplex.obj q.unop)
  map θ := ↾(CosimplicialMap.precomp T X (SSet.stdSimplex.map θ.unop))
  map_id q := types_hom_ext fun φ ↦ by
    refine CosimplicialMap.ext (funext fun k ↦ ?_)
    change Δ[k] ◁ SSet.stdSimplex.map (𝟙 _) ≫ φ.f k = φ.f k
    rw [CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  map_comp θ θ' := types_hom_ext fun φ ↦ by
    refine CosimplicialMap.ext (funext fun k ↦ ?_)
    change Δ[k] ◁ SSet.stdSimplex.map (θ'.unop ≫ θ.unop) ≫ φ.f k =
      Δ[k] ◁ SSet.stdSimplex.map θ'.unop ≫ Δ[k] ◁ SSet.stdSimplex.map θ.unop ≫ φ.f k
    rw [CategoryTheory.Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The cosimplicial map `Δ × K ⟶ TX` that a map `K ⟶ X` induces by the augmentation. -/
def CosimplicialMap.ofHom {K : SSet.{u}} (x : K ⟶ X) : CosimplicialMap T X K where
  f k := SemiCartesianMonoidalCategory.snd _ _ ≫ x ≫ augmentation T X (k + 1)
  coface_comm k i := by
    rw [← augmentation_coface T X (k + 1) i]
    simp
  codegeneracy_comm k i := by
    rw [← augmentation_codegeneracy T X k i]
    simp

/-- The natural map `X ⟶ Tot TX` (Bousfield–Kan, Ch. I, 3.5 and 4.2, p. 21). -/
def toTotalSpace : X ⟶ totalSpace T X where
  app q := ↾fun x ↦ CosimplicialMap.ofHom T X (SSet.yonedaEquiv.symm x)
  naturality q q' θ := types_hom_ext fun x ↦ by
    refine CosimplicialMap.ext (funext fun k ↦ ?_)
    change SemiCartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm (X.map θ x) ≫ _ =
      Δ[k] ◁ SSet.stdSimplex.map θ.unop ≫ SemiCartesianMonoidalCategory.snd _ _ ≫
        SSet.yonedaEquiv.symm x ≫ _
    have h : SSet.yonedaEquiv.symm (X.map θ x) =
        SSet.stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm x :=
      SSet.yonedaEquiv_symm_map θ.unop x
    rw [h]
    simp

end Tot

/-- **The Bousfield–Kan `R`-completion `R_∞ X`** of a simplicial set (Ch. I, 4.2, p. 21). -/
noncomputable def completion (R : Type u) [CommRing R] (X : SSet.{u}) : SSet.{u} :=
  totalSpace (freeAffineMonad R) X

/-- The natural map `φ : X ⟶ R_∞ X` (Bousfield–Kan, Ch. I, 4.2, p. 21). -/
noncomputable def toCompletion (R : Type u) [CommRing R] (X : SSet.{u}) : X ⟶ completion R X :=
  toTotalSpace (freeAffineMonad R) X

/-! ## The completed spheres -/

section SingularPi

open SSet TopCat TauCeti.TopCat
open scoped Simplicial

/-- The base point of the realization of a simplicial set that a vertex gives. -/
noncomputable def realizationPoint {K : SSet.{u}} (v : K _⦋0⦌) : toTop.obj K :=
  toSSetObj₀Equiv ((sSetTopAdj.unit.app K).app _ v)

/-- The map of homotopy groups, in positive degrees, that a map `Sing X ⟶ K` of simplicial sets
induces: `π(X) ≅ π(Sing X) ⟶ π(Sing |K|) ≅ π(|K|)`. -/
noncomputable def piOfSingularHom {X : TopCat.{u}} {K : SSet.{u}} (φ : toSSet.obj X ⟶ K) (x : X)
    (m : ℕ) : HomotopyGroup (Fin (m + 1)) X x →*
      HomotopyGroup (Fin (m + 1)) (toTop.obj K)
        (realizationPoint (φ.app _ (toSSetObj₀Equiv.symm x))) :=
  MonoidHom.mk' (fun a ↦ toSSetPiEquivHomotopyGroup _ _ m
    (KanComplex.π.map (φ ≫ sSetTopAdj.unit.app K)
      (toSSetObj₀Equiv.symm_apply_apply ((sSetTopAdj.unit.app K).app _
        (φ.app _ (toSSetObj₀Equiv.symm x)))).symm
      ((toSSetPiEquivHomotopyGroup X x m).symm a))) fun a b ↦ by
    have h : (toSSetPiEquivHomotopyGroup X x m).symm (a * b) =
        (toSSetPiEquivHomotopyGroup X x m).symm b * (toSSetPiEquivHomotopyGroup X x m).symm a := by
      rw [Equiv.symm_apply_eq, toSSetPiEquivHomotopyGroup_mul_reverse, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
    exact (congrArg _ ((congrArg _ h).trans (KanComplex.π.map_mul _ _ _ _))).trans
      (toSSetPiEquivHomotopyGroup_mul_reverse _ _)

end SingularPi

section Spheres

/-- The `𝔽_ℓ`-completion of the singular simplicial set of the sphere `Sⁿ`. -/
noncomputable abbrev completedSphere (ℓ n : ℕ) : SSet.{0} :=
  completion (ZMod ℓ) (TopCat.toSSet.obj (TopCat.of (Sphere n)))

/-- The base point of the completed sphere: the image of the north pole. -/
noncomputable def completedSpherePoint (ℓ n : ℕ) : SSet.toTop.obj (completedSphere ℓ n) :=
  realizationPoint ((toCompletion (ZMod ℓ) (TopCat.toSSet.obj (TopCat.of (Sphere n)))).app _
    (TopCat.toSSetObj₀Equiv.symm (Sphere.pt n)))

/-- **The homotopy groups of the `ℓ`-completed spheres** `πᵢ((Sⁿ)^∧_ℓ)`, for the completion of
Bousfield and Kan with `R = ℤ/ℓ`; multiplicatively written, like `SpherePi`. -/
abbrev CompletedSpherePi (ℓ n i : ℕ) : Type :=
  HomotopyGroup.Pi i (SSet.toTop.obj (completedSphere ℓ n)) (completedSpherePoint ℓ n)

/-- **The `ℓ`-completion on homotopy groups**, `πᵢ(Sⁿ) ⟶ πᵢ((Sⁿ)^∧_ℓ)` for `i ≥ 1`, induced by the
natural map `φ : Sⁿ ⟶ (Sⁿ)^∧_ℓ`. -/
noncomputable def completionHom (ℓ n : ℕ) : (i : ℕ) → [NeZero i] →
    (SpherePi n i →* CompletedSpherePi ℓ n i)
  | 0, h => absurd rfl h.out
  | m + 1, _ => piOfSingularHom (X := TopCat.of (Sphere n))
      (toCompletion (ZMod ℓ) (TopCat.toSSet.obj (TopCat.of (Sphere n)))) (Sphere.pt n) m

end Spheres

end AtlasOfSpheres
