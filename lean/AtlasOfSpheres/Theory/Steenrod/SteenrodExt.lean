import AtlasOfSpheres.Theory.Steenrod.SteenrodResolution
import AtlasOfSpheres.Theory.Steenrod.SteenrodResolutionData

/-!
# Ext over the Steenrod algebra in low degrees

`SteenrodAlgebra.ExtA s t` is `Ext^{s,t}(𝔽₂, 𝔽₂)` over the Steenrod algebra at `2`: the `s`-th
`Ext` group in the category of graded modules from `𝔽₂` to `𝔽₂` in degree `t`. It is the `E₂` page
of the classical Adams spectral sequence, in the stem `t - s`.

`ExtCertificate.finrank_ext` reads its dimension off a checked certificate, and `finrank_extA` is
the result for `t ≤ 20` and every `s`. The certificate was found by a program; that it is right is
checked by Lean's kernel (`decide +kernel`, no compiled code). The Adams spectral sequence itself
is not formalized, so this says nothing yet about the stable stems.
-/

namespace AtlasOfSpheres

open CategoryTheory TauCeti TauCeti.GradedModuleCat SteenrodAlgebra

/-- The category of graded modules over the Steenrod algebra has `Ext` groups, since it has enough
projectives. -/
noncomputable instance : HasExt.{0} (GradedModuleCat.{0} SteenrodAlgebra.deg) :=
  hasExt_of_enoughProjectives _

/-- `Ext^{s,t}(𝔽₂, 𝔽₂)` over the Steenrod algebra at `2`. -/
abbrev SteenrodAlgebra.ExtA (s : ℕ) (t : ℤ) : Type := Abelian.Ext.{0} point (point.shiftObj t) s

/-- The shift `𝔽₂{t}` vanishes in the degrees `≠ t`. -/
theorem SteenrodAlgebra.point_shift_piece (t : ℤ) {q : ℤ} (hq : q ≠ t) :
    (point.shiftObj t).grading.piece q = ⊥ := by
  refine shiftObj_piece_eq_bot_of_concentrated (fun _ ↦ point_piece) t q ?_
  rwa [zero_add]

/-- The shift `𝔽₂{t}` has dimension `1` in degree `t` and `0` elsewhere. -/
theorem SteenrodAlgebra.finrank_point_shift_piece (t q : ℤ) :
    Module.finrank (ZMod 2) ((point.shiftObj t).grading.piece q) = if q = t then 1 else 0 := by
  split_ifs with h
  · subst h
    have : (point.shiftObj q).grading.piece q = ⊤ := by
      refine Submodule.eq_top_iff'.2 fun x ↦ (mem_shiftObj_piece_iff point q q x).2 ?_
      rw [sub_self, point_piece_zero]
      exact Submodule.mem_top
    rw [this]
    exact (finrank_top (ZMod 2) F2).trans finrank_F2
  · rw [point_shift_piece t h]
    exact finrank_bot _ _

/-- The pieces of the shift `𝔽₂{t}` are finite-dimensional. -/
instance (t q : ℤ) : Module.Finite (ZMod 2) ((point.shiftObj t).grading.piece q) := by
  by_cases h : q = t
  · exact Module.finite_of_finrank_pos (by rw [finrank_point_shift_piece, ite_eq_left h]; omega)
  · rw [point_shift_piece t h]
    infer_instance

/-- The number of entries of a list equal to `t`, as a sum over the positions. -/
theorem sum_getD_eq_count (l : List ℕ) (t : ℕ) :
    ∑ i : Fin l.length, (if l.getD i 0 = t then 1 else 0) = l.count t := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.count_cons, ← ih, add_comm]
    refine (Fin.sum_univ_succ (n := l.length) _).trans ?_
    simp

namespace ExtCertificate

/-- **Ext from a checked certificate**: the dimension of `Ext^{s,t}` is the number of generators of
degree `t` in `Cₛ`. -/
theorem finrank_ext {c : ExtCertificate} (hc : c.check = true) (s : ℕ) {t : ℕ} (ht : t ≤ c.top) :
    Module.finrank (ZMod 2) (ExtA s t) = (c.degs s).count t := by
  obtain ⟨hv, hmin⟩ := c.valid_and_minimal_of_check hc
  have e := hv.resolution.extEquiv (Y := point.shiftObj t) (t := t) (by exact_mod_cast ht)
    (fun _ ↦ point_shift_piece t) (fun _ ↦ deg_eq_bot)
    (hv.diff_comp hmin fun _ ↦ point_shift_piece t) s
  let e' : ExtA s t ≃ₗ[ZMod 2] ∀ i : Fin (c.num s), (point.shiftObj t).grading.piece (c.fam s i) :=
    e.trans (freeHomEquiv _)
  rw [e'.finrank_eq]
  refine (Module.finrank_pi_fintype (ZMod 2)).trans ?_
  rw [← sum_getD_eq_count]
  refine Finset.sum_congr rfl fun i _ ↦ (finrank_point_shift_piece _ _).trans ?_
  exact if_congr Nat.cast_inj rfl rfl

end ExtCertificate

/-- The certificate passes the check, by computation in the kernel. -/
theorem steenrodCertificate_check : steenrodCertificate.check = true := by decide +kernel

/-- The places `(s, t)` with `s ≠ t`, `t ≤ 20`, where `Ext^{s,t}` is not zero, each as often as its
dimension says: twice at `(5, 20)` (the usual names there are `h₀⁴h₄` and `h₁d₀`). -/
def extPlaces : List (ℕ × ℕ) :=
  [(1, 2), (1, 4), (1, 8), (1, 16), (2, 4), (2, 5), (2, 8), (2, 9), (2, 10), (2, 16), (2, 17),
    (2, 18), (2, 20), (3, 6), (3, 10), (3, 11), (3, 12), (3, 17), (3, 18), (3, 20), (4, 11),
    (4, 13), (4, 18), (4, 19), (5, 14), (5, 16), (5, 19), (5, 20), (5, 20), (6, 16), (6, 17),
    (6, 20), (7, 18)]

/-- **`Ext^{s,t}(𝔽₂, 𝔽₂)` over the Steenrod algebra for `t ≤ 20` and all `s`**: its dimension is `1`
for `s = t` (the powers of `h₀`), and for `s ≠ t` the number of times `(s, t)` is in `extPlaces`:
`2` at `(5, 20)`, `1` at the other places of the list, and `0` elsewhere. -/
theorem finrank_extA (s t : ℕ) (ht : t ≤ 20) : Module.finrank (ZMod 2) (ExtA s t) =
    if s = t then 1 else extPlaces.count (s, t) := by
  rw [ExtCertificate.finrank_ext steenrodCertificate_check s ht]
  by_cases hs : s < 21
  · have : ∀ s < 21, ∀ t < 21, (steenrodCertificate.degs s).count t =
        if s = t then 1 else extPlaces.count (s, t) := by decide +kernel
    exact this s hs t (by omega)
  · have h1 : steenrodCertificate.degs s = [] :=
      List.length_eq_zero_iff.1 (steenrodCertificate.num_eq_zero (not_lt.1 hs))
    have h2 : ∀ p ∈ extPlaces, p.1 < 21 := by decide
    rw [h1, List.count_nil, ite_eq_right (by omega), List.count_eq_zero_of_not_mem]
    exact fun h ↦ hs (h2 _ h)

end AtlasOfSpheres
