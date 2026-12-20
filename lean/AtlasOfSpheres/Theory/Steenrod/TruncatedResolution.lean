import TauCeti.Algebra.Category.GradedModuleCat.Concentrated
import TauCeti.Algebra.Category.GradedModuleCat.Resolution
import TauCeti.Algebra.Category.GradedModuleCat.Free

/-!
# Resolutions known up to a degree

Let `A` be a graded algebra with `Aₚ = 0` for `p < 0`. A complex of graded free modules that
resolves `M` in the internal degrees `≤ N` (`TruncatedResolution`) extends to a resolution of `M`
by new generators in degrees `> N` only: take every homogeneous cycle of degree `> N` as a
generator. Into a module `Y` that lives in one degree `≤ N` there are no maps from the new
generators, so if the differentials vanish into `Y`, then `Extˢ(M, Y)` is `Hom(Cₛ, Y)` for the
given complex (`TruncatedResolution.extSuccEquiv`, `TruncatedResolution.homEquiv`).

This is what makes a finite computation up to `N` prove a theorem on `Ext`: no minimality of the
extended resolution is needed, and no finiteness of `A`.
-/

namespace AtlasOfSpheres

open CategoryTheory TauCeti TauCeti.GradedModuleCat

variable {k : Type} [CommRing k] {A : Type} [Ring A] [Algebra k A]
  (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]

/-- A complex of graded free modules over `M`, exact in the internal degrees `≤ N`. -/
structure TruncatedResolution (M : GradedModuleCat.{0} 𝒜) (N : ℤ) where
  /-- The generators. -/
  I : ℕ → Type
  /-- Their internal degrees. -/
  deg : ∀ s, I s → ℤ
  /-- The differentials. -/
  d : ∀ s, free 𝒜 (deg (s + 1)) ⟶ free 𝒜 (deg s)
  /-- The augmentation. -/
  ε : free 𝒜 (deg 0) ⟶ M
  d_d : ∀ s, d (s + 1) ≫ d s = 0
  d_ε : d 0 ≫ ε = 0
  surjective_ε : Function.Surjective ε.hom
  exact_ε : ∀ t ≤ N, ∀ x ∈ (free 𝒜 (deg 0)).grading.piece t, ε.hom x = 0 → ∃ y, (d 0).hom y = x
  exact_d : ∀ s, ∀ t ≤ N, ∀ x ∈ (free 𝒜 (deg (s + 1))).grading.piece t, (d s).hom x = 0 →
    ∃ y, (d (s + 1)).hom y = x

namespace TruncatedResolution

variable {𝒜}

section Sum

variable {I D : Type} (deg : I → ℤ) (δ : D → ℤ)

/-- The inclusion of the given generators. -/
noncomputable def incl : free 𝒜 deg ⟶ free 𝒜 (Sum.elim deg δ) :=
  freeLift fun i ↦ ⟨freeGenerator (.inl i),
    freeGenerator_mem_free_piece (d := Sum.elim deg δ) (.inl i)⟩

/-- The projection to the given generators. -/
noncomputable def proj : free 𝒜 (Sum.elim deg δ) ⟶ free 𝒜 deg :=
  freeLift fun
    | .inl i => ⟨freeGenerator i, freeGenerator_mem_free_piece i⟩
    | .inr _ => 0

/-- The inclusion of the new generators. -/
noncomputable def incr : free 𝒜 δ ⟶ free 𝒜 (Sum.elim deg δ) :=
  freeLift fun i ↦ ⟨freeGenerator (.inr i),
    freeGenerator_mem_free_piece (d := Sum.elim deg δ) (.inr i)⟩

/-- The projection to the new generators. -/
noncomputable def projr : free 𝒜 (Sum.elim deg δ) ⟶ free 𝒜 δ :=
  freeLift fun
    | .inl _ => 0
    | .inr i => ⟨freeGenerator i, freeGenerator_mem_free_piece i⟩

/-- The inclusion of the given generators sends a generator to itself. -/
@[simp] theorem incl_gen (i : I) :
    (incl (𝒜 := 𝒜) deg δ).hom (freeGenerator i) = freeGenerator (.inl i) := freeLift_generator _ i

/-- Projecting after including the given generators is the identity. -/
theorem incl_proj : incl (𝒜 := 𝒜) deg δ ≫ proj deg δ = 𝟙 _ := by
  refine free_hom_ext fun i ↦ ?_
  rw [GradedModuleCat.hom_comp, LinearMap.comp_apply, incl_gen]
  exact freeLift_generator _ _

/-- The free module on both kinds of generators is the direct sum of the two free modules. -/
theorem proj_add : proj (𝒜 := 𝒜) deg δ ≫ incl deg δ + projr deg δ ≫ incr deg δ = 𝟙 _ := by
  refine free_hom_ext fun i ↦ ?_
  rcases i with i | i
  · have a : (proj (𝒜 := 𝒜) deg δ).hom (freeGenerator (.inl i)) = freeGenerator i :=
      freeLift_generator _ _
    have b : (projr (𝒜 := 𝒜) deg δ).hom (freeGenerator (.inl i)) = 0 := freeLift_generator _ _
    simp only [GradedModuleCat.hom_add, GradedModuleCat.hom_comp, LinearMap.add_apply,
      LinearMap.comp_apply, a, b, map_zero, add_zero, GradedModuleCat.hom_id, LinearMap.id_apply]
    exact incl_gen deg δ i
  · have a : (proj (𝒜 := 𝒜) deg δ).hom (freeGenerator (.inr i)) = 0 := freeLift_generator _ _
    have b : (projr (𝒜 := 𝒜) deg δ).hom (freeGenerator (.inr i)) = freeGenerator i :=
      freeLift_generator _ _
    have c : (incr (𝒜 := 𝒜) deg δ).hom (freeGenerator i) = freeGenerator (.inr i) :=
      freeLift_generator _ _
    simp only [GradedModuleCat.hom_add, GradedModuleCat.hom_comp, LinearMap.add_apply,
      LinearMap.comp_apply, a, b, c, map_zero, zero_add, GradedModuleCat.hom_id, LinearMap.id_apply]

/-- The inclusion of the given generators is injective. -/
theorem incl_injective : Function.Injective (incl (𝒜 := 𝒜) deg δ).hom :=
  Function.LeftInverse.injective (g := (proj deg δ).hom) fun x ↦
    congrArg (fun f ↦ f.hom x) (incl_proj deg δ)

/-- In degrees below those of the new generators there are only the given ones. -/
theorem exists_incl (h𝒜 : ∀ p < 0, 𝒜 p = ⊥) {t : ℤ} (hδ : ∀ i, t < δ i)
    {x : free 𝒜 (Sum.elim deg δ)} (hx : x ∈ (free 𝒜 (Sum.elim deg δ)).grading.piece t) :
    ∃ y ∈ (free 𝒜 deg).grading.piece t, (incl deg δ).hom y = x := by
  refine ⟨_, map_mem (proj deg δ) hx, ?_⟩
  have h0 : (projr deg δ).hom x = 0 := by
    have h := (mem_free_piece_iff 𝒜 δ t _).1 (map_mem (projr deg δ) hx)
    refine DFinsupp.ext fun i ↦ ?_
    have hi := h i
    rw [h𝒜 _ (by have := hδ i; omega)] at hi
    exact hi
  have h := congrArg (fun f ↦ f.hom x) (proj_add (𝒜 := 𝒜) deg δ)
  simpa only [GradedModuleCat.hom_add, GradedModuleCat.hom_comp, LinearMap.add_apply,
    LinearMap.comp_apply, h0, map_zero, add_zero, GradedModuleCat.hom_id,
    LinearMap.id_apply] using h

end Sum

variable {M : GradedModuleCat.{0} 𝒜} {N : ℤ} (R : TruncatedResolution 𝒜 M N)

/-- A term of the extended resolution, with its differential. -/
structure Stage (s : ℕ) where
  /-- The new generators. -/
  D : Type
  /-- Their degrees. -/
  δ : D → ℤ
  lt_δ : ∀ z, N < δ z
  /-- The target of the differential. -/
  T : GradedModuleCat.{0} 𝒜
  /-- The differential. -/
  f : free 𝒜 (Sum.elim (R.deg s) δ) ⟶ T

/-- The term after a given one: a new generator for every homogeneous cycle of degree `> N`. -/
noncomputable def Stage.next {s : ℕ} (S : R.Stage s) : R.Stage (s + 1) where
  D := Σ t : {t : ℤ // N < t},
    {z : (free 𝒜 (Sum.elim (R.deg s) S.δ)).grading.piece t.1 // S.f.hom z.1 = 0}
  δ z := z.1.1
  lt_δ z := z.1.2
  T := free 𝒜 (Sum.elim (R.deg s) S.δ)
  f := freeLift fun
    | .inl i => ⟨(R.d s ≫ incl (R.deg s) S.δ).hom (freeGenerator i),
        map_mem _ (freeGenerator_mem_free_piece i)⟩
    | .inr z => z.2.1

/-- The terms of the extended resolution. -/
noncomputable def stage : ∀ s, R.Stage s
  | 0 =>
    { D := Empty
      δ := Empty.elim
      lt_δ := fun z ↦ z.elim
      T := M
      f := proj (R.deg 0) Empty.elim ≫ R.ε }
  | s + 1 => (stage s).next

/-- The terms of the extended resolution as graded modules. -/
noncomputable abbrev P (s : ℕ) : GradedModuleCat.{0} 𝒜 :=
  free 𝒜 (Sum.elim (R.deg s) (R.stage s).δ)

/-- The differentials. -/
noncomputable def D (s : ℕ) : R.P (s + 1) ⟶ R.P s := (R.stage (s + 1)).f

/-- The augmentation. -/
noncomputable def aug : R.P 0 ⟶ M := (R.stage 0).f

/-- The given complex in the extended one. -/
noncomputable abbrev inc (s : ℕ) : free 𝒜 (R.deg s) ⟶ R.P s := incl (R.deg s) (R.stage s).δ

/-- The given complex is a subcomplex of the extended one: the inclusion commutes with the
differentials. -/
theorem inc_D (s : ℕ) : R.inc (s + 1) ≫ R.D s = R.d s ≫ R.inc s := by
  refine free_hom_ext fun i ↦ ?_
  rw [GradedModuleCat.hom_comp, LinearMap.comp_apply, incl_gen]
  exact freeLift_generator _ _

/-- On the given generators the augmentation of the extended complex is the given one. -/
theorem inc_aug : R.inc 0 ≫ R.aug = R.ε := by
  change incl _ _ ≫ proj _ _ ≫ R.ε = _
  rw [← Category.assoc, incl_proj, Category.id_comp]

/-- The differential sends the new generator of a cycle `z` to `z`. -/
theorem D_inr (s : ℕ) (z : (R.stage (s + 1)).D) :
    (R.D s).hom (freeGenerator (.inr z)) = z.2.1.1 := freeLift_generator _ _

/-- On the given generators the differential of the extended complex is the given one. -/
theorem D_inl (s : ℕ) (i : R.I (s + 1)) :
    (R.D s).hom (freeGenerator (.inl i)) = (R.inc s).hom ((R.d s).hom (freeGenerator i)) :=
  freeLift_generator _ _

/-- The extended complex is a complex: `D ∘ D = 0`. -/
theorem D_D (s : ℕ) : R.D (s + 1) ≫ R.D s = 0 := by
  refine free_hom_ext fun i ↦ ?_
  rw [GradedModuleCat.hom_comp, LinearMap.comp_apply]
  rcases i with i | z
  · rw [D_inl]
    have h := congrArg (fun f ↦ f.hom ((R.d (s + 1)).hom (freeGenerator i))) (R.inc_D s)
    have h' := congrArg (fun f ↦ f.hom (freeGenerator i)) (R.d_d s)
    simp only [GradedModuleCat.hom_comp, LinearMap.comp_apply] at h h'
    rw [h, h']
    exact map_zero _
  · rw [D_inr]; exact z.2.2

/-- The augmentation vanishes on the boundaries: `aug ∘ D₀ = 0`. -/
theorem D_aug : R.D 0 ≫ R.aug = 0 := by
  refine free_hom_ext fun i ↦ ?_
  rw [GradedModuleCat.hom_comp, LinearMap.comp_apply]
  rcases i with i | z
  · rw [D_inl]
    have h := congrArg (fun f ↦ f.hom ((R.d 0).hom (freeGenerator i))) R.inc_aug
    have h' := congrArg (fun f ↦ f.hom (freeGenerator i)) R.d_ε
    simp only [GradedModuleCat.hom_comp, LinearMap.comp_apply] at h h'
    rw [h, h']
    rfl
  · rw [D_inr]; exact z.2.2

/-- The cycles of the extended complex are boundaries if those of the given one are. -/
theorem exact_aux (h𝒜 : ∀ p < 0, 𝒜 p = ⊥) (s : ℕ)
    (h : ∀ t ≤ N, ∀ y ∈ (free 𝒜 (R.deg s)).grading.piece t,
      (R.stage s).f.hom ((R.inc s).hom y) = 0 → ∃ y', (R.d s).hom y' = y)
    (x : R.P s) (hx : (R.stage s).f.hom x = 0) : ∃ y, (R.D s).hom y = x := by
  classical
  change x ∈ LinearMap.range (R.D s).hom
  rw [← DirectSum.sum_support_decompose (R.P s).grading.piece x]
  refine sum_mem fun t _ ↦ ?_
  set z := DirectSum.decompose (R.P s).grading.piece x t with hz
  have hz0 : (R.stage s).f.hom z.1 = 0 := by
    have e := (R.stage s).f.isHomogeneous.map_decompose t x
    rw [hx] at e
    simpa using e
  by_cases ht : t ≤ N
  · obtain ⟨y, hy, hyz⟩ := exists_incl (R.deg s) (R.stage s).δ h𝒜
      (fun i ↦ ht.trans_lt ((R.stage s).lt_δ i)) z.2
    obtain ⟨y', rfl⟩ := h t ht y hy (by rw [hyz]; exact hz0)
    refine ⟨(R.inc (s + 1)).hom y', ?_⟩
    rw [← hyz]
    exact congrArg (fun f ↦ f.hom y') (R.inc_D s)
  · exact ⟨_, R.D_inr s ⟨⟨t, not_le.1 ht⟩, ⟨z, hz0⟩⟩⟩

/-- The extended complex is exact at every term. -/
theorem exact_D (h𝒜 : ∀ p < 0, 𝒜 p = ⊥) (s : ℕ) :
    Function.Exact (R.D (s + 1)).hom (R.D s).hom := by
  refine fun x ↦ ⟨R.exact_aux h𝒜 (s + 1) (fun t ht y hy hy0 ↦ R.exact_d s t ht y hy ?_) x, ?_⟩
  · apply incl_injective (R.deg s) (R.stage s).δ
    rw [map_zero]
    exact (congrArg (fun f ↦ f.hom y) (R.inc_D s)).symm.trans hy0
  · rintro ⟨y, rfl⟩
    exact congrArg (fun f ↦ f.hom y) (R.D_D s)

/-- The extended complex is exact at `P₀`. -/
theorem exact_aug (h𝒜 : ∀ p < 0, 𝒜 p = ⊥) : Function.Exact (R.D 0).hom R.aug.hom := by
  refine fun x ↦ ⟨R.exact_aux h𝒜 0 (fun t ht y hy hy0 ↦ R.exact_ε t ht y hy ?_) x, ?_⟩
  · exact (congrArg (fun f ↦ f.hom y) R.inc_aug).symm.trans hy0
  · rintro ⟨y, rfl⟩
    exact congrArg (fun f ↦ f.hom y) R.D_aug

/-- The extended resolution. -/
noncomputable def extend (h𝒜 : ∀ p < 0, 𝒜 p = ⊥) : GradedProjectiveResolution 𝒜 M.grading where
  X s := R.P s
  grading s := (R.P s).grading
  gradedSMul s := (R.P s).gradedSMul
  projective s := inferInstance
  d s := (R.D s).hom
  π := R.aug.hom
  isHomogeneous_d s := (R.D s).isHomogeneous
  isHomogeneous_π := R.aug.isHomogeneous
  surjective_π m := by
    obtain ⟨x, rfl⟩ := R.surjective_ε m
    exact ⟨(R.inc 0).hom x, congrArg (fun f ↦ f.hom x) R.inc_aug⟩
  exact_d_π := R.exact_aug h𝒜
  exact_d_d s := R.exact_D h𝒜 s

/-! ### Ext -/

section Ext

variable {Y : GradedModuleCat.{0} 𝒜} {t : ℤ} (ht : t ≤ N)
  (hY : ∀ q, q ≠ t → Y.grading.piece q = ⊥)

include ht hY in
/-- A map into `Y` vanishes on the new generators, which have degrees `> N ≥ t`. -/
theorem map_inr (s : ℕ) (f : R.P s ⟶ Y) (z : (R.stage s).D) :
    f.hom (freeGenerator (.inr z)) = 0 := by
  have h := map_mem f
    (freeGenerator_mem_free_piece (d := Sum.elim (R.deg s) (R.stage s).δ) (.inr z))
  have h0 : Y.grading.piece (Sum.elim (R.deg s) (R.stage s).δ (.inr z)) = ⊥ :=
    hY _ (ht.trans_lt ((R.stage s).lt_δ z)).ne'
  rw [h0] at h
  exact h

/-- Into `Y` the extended terms have the same maps as the given ones. -/
noncomputable def homEquiv (s : ℕ) : (R.P s ⟶ Y) ≃ₗ[k] (free 𝒜 (R.deg s) ⟶ Y) :=
  LinearEquiv.ofBijective (Linear.leftComp k Y (R.inc s)) <| by
    refine ⟨fun f g h ↦ free_hom_ext fun i ↦ ?_, fun f ↦ ⟨proj _ _ ≫ f, ?_⟩⟩
    · rcases i with i | z
      · rw [← incl_gen]
        exact congrArg (fun f ↦ f.hom (freeGenerator i)) h
      · rw [R.map_inr ht hY, R.map_inr ht hY]
    · change incl _ _ ≫ proj _ _ ≫ f = f
      rw [← Category.assoc, incl_proj, Category.id_comp]

include ht hY in
/-- If the given differentials vanish into `Y`, so do the extended ones. -/
theorem D_comp (hmin : ∀ s (f : free 𝒜 (R.deg s) ⟶ Y), R.d s ≫ f = 0) (s : ℕ) (f : R.P s ⟶ Y) :
    R.D s ≫ f = 0 := by
  refine free_hom_ext fun i ↦ ?_
  rcases i with i | z
  · have h := congrArg (fun f ↦ f.hom (freeGenerator i)) (hmin s (R.inc s ≫ f))
    rw [GradedModuleCat.hom_comp, LinearMap.comp_apply, D_inl]
    exact h
  · exact R.map_inr ht hY (s + 1) (R.D s ≫ f) z

include ht hY in
/-- If the given differentials vanish into `Y`, so do those of the projective resolution made from
`R`. -/
theorem complex_d_comp (h𝒜 : ∀ p < 0, 𝒜 p = ⊥)
    (hmin : ∀ s (f : free 𝒜 (R.deg s) ⟶ Y), R.d s ≫ f = 0) (s : ℕ)
    (f : (R.extend h𝒜).toProjectiveResolution.complex.X s ⟶ Y) :
    (R.extend h𝒜).toProjectiveResolution.complex.d (s + 1) s ≫ f = 0 := by
  rw [(R.extend h𝒜).toProjectiveResolution_complex_d, Category.assoc, Category.assoc]
  exact (congrArg (_ ≫ ·) (R.D_comp ht hY hmin s
    (((R.extend h𝒜).toProjectiveResolutionXIso s).inv ≫ f))).trans Limits.comp_zero

variable [HasExt.{0} (GradedModuleCat.{0} 𝒜)]

open Abelian in
/-- **`Extˢ(M, Y)` from a complex known up to degree `N`.** Here `Y` lives in one degree `t ≤ N`,
and the differentials of the given complex vanish into `Y`. -/
noncomputable def extEquiv (h𝒜 : ∀ p < 0, 𝒜 p = ⊥)
    (hmin : ∀ s (f : free 𝒜 (R.deg s) ⟶ Y), R.d s ≫ f = 0) :
    ∀ s, Ext.{0} M Y s ≃ₗ[k] (free 𝒜 (R.deg s) ⟶ Y)
  | 0 => ((Ext.linearEquiv₀ (R := k)).trans
      ((R.extend h𝒜).augmentationLinearEquiv (R.D_comp ht hY hmin 0))).trans (R.homEquiv ht hY 0)
  | s + 1 => ((R.extend h𝒜).toProjectiveResolution.extLinearEquiv s
      (R.complex_d_comp ht hY h𝒜 hmin (s + 1)) (R.complex_d_comp ht hY h𝒜 hmin s)).symm.trans
        (R.homEquiv ht hY (s + 1))

end Ext

end TruncatedResolution

end AtlasOfSpheres
