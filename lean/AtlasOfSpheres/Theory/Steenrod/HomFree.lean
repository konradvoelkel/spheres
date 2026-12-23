import AtlasOfSpheres.Theory.Steenrod.TruncatedResolution

/-!
# Maps from a graded free module into a module in one degree

Let `Y` be a graded module that lives in the degree `t`. A map from a graded free module into `Y` is
a family of elements of `Y`, one for each generator of degree `t` (`homFreeEquiv`). This describes
the complex `Hom(C, Y)` behind `Ext(M, Y)`.
-/

namespace AtlasOfSpheres

open CategoryTheory TauCeti TauCeti.GradedModuleCat

variable {k : Type} [CommRing k] {A : Type} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {Y : GradedModuleCat.{0} 𝒜}

/-- A map out of a free module is determined by the images of the generators:
`f z = ∑ⱼ zⱼ • f(eⱼ)`. -/
theorem free_hom_apply_sum {n : ℕ} {dg : Fin n → ℤ} (f : free 𝒜 dg ⟶ Y) (z : free 𝒜 dg) :
    f.hom z = ∑ j, z j • f.hom (freeGenerator j) := by
  conv_lhs => rw [← (freeHomEquiv Y).symm_apply_apply f, freeHomEquiv_symm_apply,
    ← DirectSum.sum_univ_of z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact freeLift_lof (freeHomEquiv Y f) i (z i)

/-- If `Y` lives in the degree `t`, the maps from a free module into `Y` are the families of
elements of `Y`, one for each generator of degree `t`. -/
noncomputable def homFreeEquiv {I : Type} (d : I → ℕ) {t : ℕ}
    (hY : ∀ q, q ≠ (t : ℤ) → Y.grading.piece q = ⊥) (ht : Y.grading.piece t = ⊤) :
    (free 𝒜 (fun i ↦ (d i : ℤ)) ⟶ Y) ≃ₗ[k] ({i // d i = t} → Y) where
  toFun f i := (freeHomEquiv Y f i.1 : Y)
  invFun g := (freeHomEquiv Y).symm fun i ↦
    if h : d i = t then ⟨g ⟨i, h⟩, by rw [h, ht]; exact Submodule.mem_top⟩ else ⟨0, zero_mem _⟩
  map_add' f g := rfl
  map_smul' a f := rfl
  left_inv f := by
    refine (freeHomEquiv Y).injective ?_
    rw [LinearEquiv.apply_symm_apply]
    funext i
    apply Subtype.ext
    by_cases h : d i = t
    · simp [h]
    · have hmem := (freeHomEquiv Y f i).2
      have h0 : ∀ y ∈ Y.grading.piece (d i), y = 0 := by
        rw [hY _ (by exact_mod_cast h)]
        exact fun y hy ↦ (Submodule.mem_bot _).1 hy
      simp only [h, dite_false]
      exact (h0 _ hmem).symm
  right_inv g := by
    funext i
    refine (congrArg (fun x : ∀ i, Y.grading.piece (d i) ↦ (x i.1 : Y))
      ((freeHomEquiv Y).apply_symm_apply _)).trans ?_
    simp [i.2]

/-- The family of a map `f` has the values of `f` on the generators. -/
theorem homFreeEquiv_apply {I : Type} (d : I → ℕ) {t : ℕ}
    (hY : ∀ q, q ≠ (t : ℤ) → Y.grading.piece q = ⊥) (ht : Y.grading.piece t = ⊤)
    (f : free 𝒜 (fun i ↦ (d i : ℤ)) ⟶ Y) (i : {i // d i = t}) :
    homFreeEquiv d hY ht f i = f.hom (freeGenerator i.1) := rfl

end AtlasOfSpheres
