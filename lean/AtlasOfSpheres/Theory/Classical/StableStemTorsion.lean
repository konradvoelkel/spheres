import AtlasOfSpheres.Theory.Classical.RationalSpheres

/-!
# The elements of the stable stems have finite order

*Theorem* (Serre). Every element of $`\pi^s_k`, $`k > 0`, has finite order
(`addOrderOf_stableStem_ne_zero`). It is `nonempty_stableStem_tensor_zero` of `RationalSpheres.lean`
in another form: a group whose tensor product with $`\mathbb{Q}` is zero is torsion.

That the stems are finite needs also that they are finitely generated, and this is not proved here.
-/

open TauCeti
open scoped TensorProduct

namespace AtlasOfSpheres

/-- *The stable stems of positive degree are torsion* (Serre). -/
theorem addOrderOf_stableStem_ne_zero {k : ℤ} (hk : 0 < k) (a : StableStem k) :
    addOrderOf a ≠ 0 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
  let f := TensorProduct.mk ℤ ℚ (StableStem (n : ℤ)) 1
  obtain ⟨e⟩ := RationalSphere.nonempty_stableStem_tensor_zero (k := n) (by lia)
  have h : Subsingleton (ℚ ⊗[ℤ] StableStem (n : ℤ)) :=
    ((TensorProduct.comm ℤ ℚ (StableStem (n : ℤ))).toEquiv.trans e.toEquiv).subsingleton
  have : IsLocalizedModule (nonZeroDivisors ℤ) f :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ _).2 (TensorProduct.isBaseChange ℤ _ ℚ)
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) f).1
    (Subsingleton.elim (f a) 0)
  intro h0
  exact nonZeroDivisors.coe_ne_zero c (by simpa [h0] using addOrderOf_dvd_iff_zsmul_eq_zero.2 hc)

end AtlasOfSpheres
