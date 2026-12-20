import AtlasOfSpheres.Theory.Simplicial.MappingPath
import AtlasOfSpheres.Theory.Simplicial.PointedPaths

/-!
# Discrete simplicial sets

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A simplicial set is discrete (`IsDiscreteSSet`) if all its structure maps are bijective. Maps to it
are determined by their values on vertices (`IsDiscreteSSet.hom_ext`), its paths are constant
(`IsDiscreteSSet.isIso_constPath`), and it is a Kan complex.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial Opposite
  HomotopicalAlgebra SSet SSet.modelCategoryQuillen


noncomputable section

namespace AtlasOfSpheres

open SSet.KanComplex

/-- A simplicial set is discrete if all its structure maps are bijective. -/
class IsDiscreteSSet (X : SSet.{u}) : Prop where
  bijective : ∀ {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b), Function.Bijective (X.map f)

namespace IsDiscreteSSet

/-- A constant simplicial set is discrete. -/
instance (A : Type u) : IsDiscreteSSet ((Functor.const SimplexCategoryᵒᵖ).obj A) :=
  ⟨fun _ ↦ Function.bijective_id⟩

/-- A simplicial set isomorphic to a discrete one is discrete. -/
lemma of_iso {X Y : SSet.{u}} (e : X ≅ Y) [IsDiscreteSSet X] : IsDiscreteSSet Y where
  bijective {a b} f := by
    have h : Y.map f = e.inv.app a ≫ X.map f ≫ e.hom.app b := by simp
    have h₁ : IsIso (X.map f) := (isIso_iff_bijective _).2 (IsDiscreteSSet.bijective f)
    exact (isIso_iff_bijective _).1 (h ▸ inferInstance)

variable {X : SSet.{u}} [IsDiscreteSSet X]

/-- The map `[0] ⟶ [n]` at the vertex `0`. -/
abbrev vertexMap (n : SimplexCategoryᵒᵖ) : n ⟶ op ⦋0⦌ :=
  (SimplexCategory.const ⦋0⦌ n.unop 0).op

/-- Maps to a discrete simplicial set agree if they agree on vertices. -/
lemma hom_ext {T : SSet.{u}} {f g : T ⟶ X} (h : ∀ t : T _⦋0⦌, f.app _ t = g.app _ t) : f = g := by
  ext n t
  apply (IsDiscreteSSet.bijective (X := X) (vertexMap n)).1
  have hf := ConcreteCategory.congr_hom (f.naturality (vertexMap n)) t
  have hg := ConcreteCategory.congr_hom (g.naturality (vertexMap n)) t
  exact hf.symm.trans ((h _).trans hg)

/-- The ends of an edge of a discrete simplicial set agree. -/
lemma map_eq_map {n : SimplexCategoryᵒᵖ} (f g : n ⟶ op ⦋0⦌) (x : X.obj n) :
    X.map f x = X.map g x := by
  let s : op ⦋0⦌ ⟶ n := (SimplexCategory.isTerminalZero.from n.unop).op
  obtain ⟨y, rfl⟩ := (IsDiscreteSSet.bijective (X := X) s).2 x
  have e : s ≫ f = s ≫ g :=
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  exact (ConcreteCategory.congr_hom (X.map_comp s f) y).symm.trans
    ((congrArg (fun t ↦ X.map t y) e).trans (ConcreteCategory.congr_hom (X.map_comp s g) y))

/-- Two maps out of a cylinder to a discrete simplicial set agree if they agree at one end. -/
lemma cylinder_hom_ext {T : SSet.{u}} (j : Fin 2) {f g : Δ[1] ⊗ T ⟶ X}
    (h : stdSimplex.δ j ▷ T ≫ f = stdSimplex.δ j ▷ T ≫ g) : f = g := by
  apply hom_ext
  rintro ⟨s, t⟩
  -- the edge `[0,1] × t` joins all vertices over `t`
  let e : (Δ[1] ⊗ T : SSet.{u}) _⦋1⦌ := (yonedaEquiv (𝟙 _), T.map (SimplexCategory.σ 0).op t)
  have hv (s' : (Δ[1] : SSet.{u}) _⦋0⦌) : ∃ a : op ⦋1⦌ ⟶ op ⦋0⦌,
      (Δ[1] ⊗ T : SSet.{u}).map a e = (s', t) := by
    obtain ⟨a, rfl⟩ := stdSimplex.objEquiv.{u}.symm.surjective s'
    refine ⟨a.op, Prod.ext ?_ ?_⟩
    · apply stdSimplex.objEquiv.{u}.injective
      change _ = stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm a)
      rw [Equiv.apply_symm_apply]
      exact Category.comp_id a
    · exact (ConcreteCategory.congr_hom (T.map_comp _ _) t).symm.trans
        ((congrArg (fun m ↦ T.map m t) (Quiver.Hom.unop_inj
          (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans
          (ConcreteCategory.congr_hom (T.map_id _) t))
  have key (f : Δ[1] ⊗ T ⟶ X) (s' : (Δ[1] : SSet.{u}) _⦋0⦌) :
      f.app _ (s, t) = f.app _ (s', t) := by
    obtain ⟨a, ha⟩ := hv s
    obtain ⟨a', ha'⟩ := hv s'
    rw [← ha, ← ha']
    exact (ConcreteCategory.congr_hom (f.naturality a) e).trans
      ((map_eq_map a a' _).trans (ConcreteCategory.congr_hom (f.naturality a') e).symm)
  let v : (Δ[0] : SSet.{u}) _⦋0⦌ := yonedaEquiv (𝟙 _)
  let s' := (stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app _ v
  rw [key f s', key g s']
  exact congrArg (fun m : Δ[0] ⊗ T ⟶ X ↦ m.app (op ⦋0⦌) (v, t)) h

/-- A path in a discrete simplicial set is determined by either end. -/
instance mono_pre_δ (j : Fin 2) :
    Mono ((pre (stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X) where
  right_cancellation {T} f g h := by
    apply uncurry_injective
    apply cylinder_hom_ext j
    rw [← uncurry_comp_pre_app, ← uncurry_comp_pre_app, h]

/-- The paths in a discrete simplicial set are constant. -/
lemma pre_δ_constPath (j : Fin 2) :
    (pre (stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X ≫ constPath X = 𝟙 _ := by
  rw [← cancel_mono ((pre (stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X), Category.assoc,
    constPath_pre_δ, Category.comp_id, Category.id_comp]

/-- In a discrete simplicial set every path is constant. -/
instance isIso_constPath : IsIso (constPath X) :=
  ⟨_, constPath_pre_δ X 0, pre_δ_constPath 0⟩

/-- In a discrete simplicial set every simplex is degenerate from a vertex. -/
lemma surjective_map_const (n : ℕ) :
    Function.Surjective (X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op) :=
  (IsDiscreteSSet.bijective _).2

/-- A discrete simplicial set is a Kan complex. -/
instance kanComplex : KanComplex X := by
  have := isIso_constHomEquiv_symm (X := X) (v := id) Function.bijective_id surjective_map_const
  exact isFibrant_of_fibration (inv ((constHomEquiv (X _⦋0⦌)).symm (id : X _⦋0⦌ → X _⦋0⦌)))

/-- A map of discrete simplicial sets that is bijective on vertices is an isomorphism. -/
lemma isIso_of_bijective {Y : SSet.{u}} [IsDiscreteSSet Y] (f : X ⟶ Y)
    (hf : Function.Bijective (f.app (op ⦋0⦌))) : IsIso f :=
  isIso_of_bijective_app_zero f surjective_map_const surjective_map_const hf

omit [IsDiscreteSSet X] in
/-- A retraction `r` of `X` onto a discrete simplicial set that is homotopic to the identity (by a
path `H` in the maps `X ⟶ X`) is a trivial fibration. -/
theorem rlp_monomorphisms_of_path {D : SSet.{u}} [IsDiscreteSSet D] [KanComplex X] (i : D ⟶ X)
    (r : X ⟶ D) (hir : i ≫ r = 𝟙 D) (H : X ⟶ (ihom Δ[1]).obj X)
    (h₀ : H ≫ (pre (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X = (r ≫ i) ≫ toPoints X)
    (h₁ : H ≫ (pre (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X = toPoints X) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp r := by
  intro K L j hj
  refine ⟨fun {a b} sq ↦ ?_⟩
  have := rlp_monomorphisms_pre_app (anodyneExtensions_δ 0) X j hj
  have sq' : CommSq (a ≫ H) j ((pre (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X)
      ((b ≫ i) ≫ toPoints X) := ⟨by
    rw [Category.assoc, h₀]
    simp only [← Category.assoc, sq.w]⟩
  let l := sq'.lift ≫ (pre (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X ≫ fromPoints X
  have hl : j ≫ l = a := by
    simp only [l, sq'.fac_left_assoc, Category.assoc, reassoc_of% h₁, toPoints_fromPoints,
      Category.comp_id]
  -- both ends of the path in `D` agree
  have hD (T : SSet.{u}) (c : T ⟶ (ihom Δ[1]).obj X) :
      c ≫ (pre (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X ≫ (ihom Δ[0]).map r =
        c ≫ (pre (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X ≫ (ihom Δ[0]).map r := by
    rw [← (pre _).naturality, ← (pre _).naturality, ← cancel_mono (constPath D)]
    simp only [Category.assoc, pre_δ_constPath]
  have hf : fromPoints X ≫ r = (ihom Δ[0]).map r ≫ fromPoints D := by
    rw [← cancel_epi (toPoints X), toPoints_fromPoints_assoc, toPoints_naturality_assoc,
      toPoints_fromPoints, Category.comp_id]
  refine ⟨⟨l, hl, ?_⟩⟩
  simp only [l, Category.assoc, hf]
  have e := congrArg (· ≫ fromPoints D) (hD _ sq'.lift)
  simp only [Category.assoc] at e
  rw [e, sq'.fac_right_assoc, Category.assoc, toPoints_naturality_assoc, toPoints_fromPoints,
    Category.comp_id, Category.assoc, hir, Category.comp_id]

/-- Discrete simplicial sets are closed under pullbacks. -/
lemma of_isPullback {P A B C : SSet.{u}} {f : P ⟶ A} {g : P ⟶ B} {h : A ⟶ C} {k : B ⟶ C}
    (sq : IsPullback f g h k) [IsDiscreteSSet A] [IsDiscreteSSet B] [IsDiscreteSSet C] :
    IsDiscreteSSet P where
  bijective {a b} φ := by
    have sqa := sq.map ((evaluation _ _).obj a)
    have sqb := sq.map ((evaluation _ _).obj b)
    have : IsIso (A.map φ) := (isIso_iff_bijective _).2 (IsDiscreteSSet.bijective φ)
    have : IsIso (B.map φ) := (isIso_iff_bijective _).2 (IsDiscreteSSet.bijective φ)
    have : IsIso (C.map φ) := (isIso_iff_bijective _).2 (IsDiscreteSSet.bijective φ)
    have e := IsPullback.of_iso sqb (Iso.refl _) (asIso (A.map φ)).symm (asIso (B.map φ)).symm
      (asIso (C.map φ)).symm (fst' := f.app b ≫ inv (A.map φ)) (snd' := g.app b ≫ inv (B.map φ))
      (f' := h.app a) (g' := k.app a) (by simp) (by simp) (by simp) (by simp)
    have hφ : P.map φ = (sqa.isoIsPullback _ _ e).hom := by
      apply e.hom_ext <;> simp
    rw [← isIso_iff_bijective, hφ]
    infer_instance

end IsDiscreteSSet

end AtlasOfSpheres
