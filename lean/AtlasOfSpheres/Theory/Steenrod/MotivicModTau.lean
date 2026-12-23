import AtlasOfSpheres.Theory.Steenrod.MotivicExtPairs

/-!
# Ext over the motivic Steenrod algebra with coefficients modulo `τ`

`ExtModτ s t` is `Ext^{s,t}(𝔽₂[τ], 𝔽₂[τ]/τ)` over the ℂ-motivic Steenrod algebra. In topology it is
the `E₂` page of the motivic Adams spectral sequence of the cofibre of `τ`; that is not formalized
here.

In the resolution of a checked certificate whose generators cancel in pairs, the only entries
without an operation are `τ`, which acts as zero on `𝔽₂[τ]/τ`. So every generator of `Cₛ` of degree
`t` gives one dimension (`ExtCertificateC.Valid.nonempty_extModτ_equiv`).
-/

namespace AtlasOfSpheres

open CategoryTheory TauCeti TauCeti.GradedModuleCat DualSteenrod ExtCheck

namespace MotivicSteenrod

/-- The module `𝔽₂[τ]/τ`, on which elements of nonzero degree act as `0`. -/
def Fmodτ : Type := F2τ ⧸ (Ideal.span {τ} : Ideal F2τ)

/-- The additive group of `𝔽₂[τ]/τ`. -/
noncomputable instance : AddCommGroup Fmodτ :=
  inferInstanceAs (AddCommGroup (F2τ ⧸ (Ideal.span {τ} : Ideal F2τ)))

/-- `𝔽₂[τ]/τ` as a module over `𝔽₂[τ]`. -/
noncomputable instance : Module F2τ Fmodτ :=
  inferInstanceAs (Module F2τ (F2τ ⧸ (Ideal.span {τ} : Ideal F2τ)))

/-- `τ` acts as zero on `𝔽₂[τ]/τ`. -/
theorem τ_smul_Fmodτ (x : Fmodτ) : (τ : F2τ) • x = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (Ideal.span {τ} : Ideal F2τ) x
  exact (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mem_span_singleton.2 (Dvd.intro _ rfl))

/-- The motivic Steenrod algebra acts on `𝔽₂[τ]/τ` through the augmentation. -/
noncomputable instance : Module MotivicSteenrod Fmodτ := Module.compHom Fmodτ aug.toRingHom

/-- The action on `𝔽₂[τ]/τ` is multiplication by the augmentation. -/
theorem smul_Fmodτ (a : MotivicSteenrod) (x : Fmodτ) : a • x = aug a • x := rfl

/-- The actions of `𝔽₂[τ]` and of the motivic Steenrod algebra on `𝔽₂[τ]/τ` are compatible. -/
instance : IsScalarTower F2τ MotivicSteenrod Fmodτ :=
  ⟨fun c a x ↦ by rw [smul_Fmodτ, smul_Fmodτ, map_smul, smul_assoc]⟩

/-- The pieces of `𝔽₂[τ]/τ`, which lives in degree `0`. -/
noncomputable def piecesFmodτ (p : ℤ) : Submodule F2τ Fmodτ := if p = 0 then ⊤ else ⊥

/-- `𝔽₂[τ]/τ` is the internal direct sum of its pieces, all of it in degree `0`. -/
theorem isInternal_piecesFmodτ : DirectSum.IsInternal piecesFmodτ := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro i
    by_cases hi : i = 0
    · have : ⨆ j, ⨆ (_ : j ≠ i), piecesFmodτ j = ⊥ := by
        simp only [iSup_eq_bot]
        intro j hj
        simp [piecesFmodτ, show j ≠ 0 by rintro rfl; exact hj hi.symm]
      rw [this]
      exact disjoint_bot_right
    · simp [piecesFmodτ, hi]
  · exact top_unique (le_iSup_of_le 0 (by simp [piecesFmodτ]))

/-- `𝔽₂[τ]/τ` as a graded module over the motivic Steenrod algebra, in degree `0`. -/
noncomputable def pointModτ : TauCeti.GradedModuleCat.{0} deg where
  carrier := Fmodτ
  grading := ⟨piecesFmodτ, isInternal_piecesFmodτ⟩
  gradedSMul := ⟨fun {i j} a x ha hx ↦ by
    change a • x ∈ piecesFmodτ (i + j)
    by_cases hi : i = 0
    · subst hi
      rw [zero_add, smul_Fmodτ]
      exact Submodule.smul_mem _ _ hx
    · rw [smul_Fmodτ, aug_eq_zero hi ha, zero_smul]
      exact zero_mem _⟩

/-- The pieces of nonzero degree of `pointModτ` vanish. -/
theorem pointModτ_piece {q : ℤ} (hq : q ≠ 0) : pointModτ.grading.piece q = ⊥ := by
  change piecesFmodτ q = ⊥
  simp [piecesFmodτ, hq]

/-- The shift `𝔽₂[τ]/τ{t}` vanishes in the degrees `≠ t`. -/
theorem pointModτ_shift_piece (t : ℤ) {q : ℤ} (hq : q ≠ t) :
    (pointModτ.shiftObj t).grading.piece q = ⊥ := by
  refine shiftObj_piece_eq_bot_of_concentrated (fun _ ↦ pointModτ_piece) t q ?_
  rwa [zero_add]

/-- The shift `𝔽₂[τ]/τ{t}` is all of `𝔽₂[τ]/τ` in degree `t`. -/
theorem pointModτ_shift_piece_self (t : ℤ) : (pointModτ.shiftObj t).grading.piece t = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x ↦ (mem_shiftObj_piece_iff pointModτ t t x).2 ?_
  rw [sub_self]
  have : pointModτ.grading.piece 0 = ⊤ := by
    change piecesFmodτ 0 = ⊤
    simp [piecesFmodτ]
  rw [this]
  exact Submodule.mem_top

end MotivicSteenrod

/-- `Ext^{s,t}(𝔽₂[τ], 𝔽₂[τ]/τ)` over the ℂ-motivic Steenrod algebra. -/
abbrev ExtModτ (s : ℕ) (t : ℤ) : Type := Abelian.Ext.{0} MotivicSteenrod.pointC
  (MotivicSteenrod.pointModτ.shiftObj t) s

namespace ExtCertificateC

open MotivicSteenrod

variable {c : ExtCertificateC}

/-- The surviving coefficients are zero or `τ`, so they act as zero on `𝔽₂[τ]/τ`. -/
theorem ucoef_smul_Fmodτ (h : c.pairCheck = true) {s i : ℕ} (hi : i < c.base.num (s + 1)) (j : ℕ)
    (x : Fmodτ) : c.ucoef s i j • x = 0 := by
  rw [ucoef_eq_units]
  rcases units_of_pairCheck h s i hi with hu | ⟨j', hu, -⟩
  · rw [hu]
    exact zero_smul _ _
  · rw [hu]
    by_cases hj : j' = j
    · simpa [hj] using τ_smul_Fmodτ x
    · simp [hj]

/-- Every map `Cₛ ⟶ 𝔽₂[τ]/τ{t}` is killed by the differential. -/
theorem Valid.diff_comp_modτ (hc : c.Valid) (h : c.pairCheck = true) (t : ℤ) (s : ℕ)
    (f : free MotivicSteenrod.deg (c.base.fam s) ⟶ pointModτ.shiftObj t) : hc.diff s ≫ f = 0 := by
  refine free_hom_ext fun i ↦ ?_
  change f.hom ((hc.diff s).hom (freeGenerator i)) = 0
  rw [show (hc.diff s).hom (freeGenerator i) = c.dgen s i from freeLift_generator _ i,
    free_hom_apply_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  change aug (c.dgen s i j) • ((f.hom (freeGenerator j) : pointModτ.shiftObj t) : Fmodτ) = 0
  rw [aug_dgen hc i.2 j]
  exact ucoef_smul_Fmodτ h i.2 j _

/-- **`Extˢ,ᵗ` modulo `τ` from a certificate**: a copy of `𝔽₂[τ]/τ` for each generator of `Cₛ` of
degree `t`. -/
theorem Valid.nonempty_extModτ_equiv (hc : c.Valid) (h : c.pairCheck = true) (s : ℕ) {t : ℕ}
    (ht : t ≤ c.base.top) : Nonempty (ExtModτ s t ≃ₗ[F2τ]
      (c.Gens s t → F2τ ⧸ (Ideal.span {τ} : Ideal F2τ))) :=
  ⟨(hc.resolution.extEquiv (Y := pointModτ.shiftObj (t : ℤ)) (t := t) (by exact_mod_cast ht)
    (fun _ ↦ pointModτ_shift_piece t) (fun _ ↦ deg_eq_bot) (hc.diff_comp_modτ h t) s).trans
      (homFreeEquiv (fun i : Fin (c.base.num s) ↦ c.base.dgr s i)
        (fun _ ↦ pointModτ_shift_piece (t : ℤ)) (pointModτ_shift_piece_self (t : ℤ)))⟩

end ExtCertificateC

end AtlasOfSpheres
