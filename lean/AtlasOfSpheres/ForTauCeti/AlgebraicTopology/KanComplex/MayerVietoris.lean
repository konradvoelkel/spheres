/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForTauCeti.AlgebraicTopology.KanComplex.Fibration
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The Mayer–Vietoris sequence of a pullback along a Kan fibration

Let `F` be the pullback of a Kan fibration `p : P ⟶ B` along `ρ : X ⟶ B`, all Kan complexes with
compatible base points.

* `pullbackδ`: the boundary $`\pi_{n+1}(B) \to \pi_n(F)`, the connecting map of `p` followed by the
  inclusion of the fibre; it is trivial on the image of `P` (`pullbackδ_map`) and natural in the
  square (`pullbackδ_natural`).
* `exists_mul_of_pullbackδ_eq_one`: a class with trivial boundary is a product of a class from `P`
  and a class from `X`.
* `exists_of_map_eq`: classes of `P` and `X` that agree in `B` come from a class of `F`.

The input is `exists_mul_of_δ_eq`: two classes with the same image under the connecting map differ
by a class from the total space, also in degree 1, where the target of the connecting map is only a
set.
-/

@[expose] public section

universe u

open CategoryTheory Limits Simplicial HomotopicalAlgebra SSet SSet.KanComplex
  SSet.KanComplex.HomotopySequence SSet.modelCategoryQuillen

noncomputable section

namespace SSet.KanComplex

/-- The constant map is trivial on homotopy groups. -/
lemma π_map_const {X Y : SSet.{u}} {n : ℕ} {x : X _⦋0⦌} (y : Y _⦋0⦌)
    (hy : (const y : X ⟶ Y).app _ x = y) (a : π n X x) : π.map (const y) hy a = 1 := by
  induction a with | mk p
  rw [π.map_mk, π.one_def]
  congr 1

section Coset

variable {E B : SSet.{u}} {p : E ⟶ B} [Fibration p] [KanComplex B]
  {b : B _⦋0⦌} {e : E _⦋0⦌} (he : p.app _ e = b)

/-- *Two classes of the base with the same image under the connecting map differ by a class from the
total space.* In degree 1 the difference is a face of a filled horn; in higher degrees the
connecting map is a homomorphism. -/
theorem exists_mul_of_δ_eq (n : ℕ) (x y : π (n + 1) B b) (h : δ p he n x = δ p he n y) :
    ∃ a : π (n + 1) E e, x = π.map p he a * y := by
  have : KanComplex E := isFibrant_of_fibration p
  obtain _ | n := n
  · induction x with | mk s
    induction y with | mk s'
    obtain ⟨t, ⟨T⟩⟩ := exists_deltaStruct he s
    obtain ⟨T'⟩ := (δ_mk_eq_mk_iff s' t).1 (h ▸ δ_mk_eq_of_deltaStruct T)
    let f (j : Fin 3) (_ : j ≠ 2) : Δ[1] ⟶ E := if j = 0 then T'.map else T.map
    have hf : horn.IsCompatible f := by
      rw [horn.isCompatible_iff]
      intro j k hj hk hjk
      obtain ⟨rfl, rfl⟩ := (by decide : ∀ j k : Fin 3, j ≠ 2 → k ≠ 2 → j < k → j = 0 ∧ k = 1)
        j k hj hk hjk
      exact T'.δ_zero_map.trans T.δ_zero_map.symm
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : Δ[2] ⟶ E, ∀ j hj, stdSimplex.δ j ≫ Φ = f j hj :=
      ⟨hf.liftOfKanComplex, fun j hj ↦ hf.δ_liftOfKanComplex j hj⟩
    have h₀ : stdSimplex.δ 0 ≫ Φ = T'.map := hΦ 0 (by decide)
    have h₁ : stdSimplex.δ 1 ≫ Φ = T.map := hΦ 1 (by decide)
    -- the third face, with constant ends
    let a : E.PtSimplex 1 e := PtSimplex.ofδ (stdSimplex.δ 2 ≫ Φ) fun j ↦ by
      fin_cases j
      · refine Eq.trans ?_ (T'.δ_succ_map 0)
        rw [← h₀]
        exact (stdSimplex.δ_comp_δ_assoc (show (0 : Fin 2) ≤ 1 by decide) Φ).symm ▸ rfl
      · refine Eq.trans ?_ (T.δ_succ_map 0)
        rw [← h₁]
        exact (stdSimplex.δ_comp_δ_assoc (show (1 : Fin 2) ≤ 1 by decide) Φ).symm ▸ rfl
    refine ⟨π.mk a, ?_⟩
    rw [π.map_mk]
    refine (PtSimplex.MulStruct.mul_eq (n := 0) ?_).symm
    exact
      { map := Φ ≫ p
        δ_castSucc_castSucc_map := by
          exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) h₀)).trans T'.map_comp
        δ_succ_castSucc_map := by
          exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) h₁)).trans T.map_comp
        δ_succ_succ_map := by
          exact (Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ p) (PtSimplex.ofδ_map (stdSimplex.δ 2 ≫ Φ) _).symm)
        δ_map_of_lt := fun j hj ↦ absurd hj (Fin.not_lt_zero _)
        δ_map_of_gt := fun j hj ↦ absurd hj (not_lt.2 (Fin.le_last j)) }
  · obtain ⟨a, ha⟩ := (δ_eq_one_iff (he := he) (x * y⁻¹)).1 (by
      rw [← δHom_apply, map_mul, map_inv, δHom_apply, δHom_apply, h, mul_inv_cancel,
        π.one_eq_group_one])
    exact ⟨a, by rw [ha, inv_mul_cancel_right]⟩

end Coset

section Square

variable {F P X B : SSet.{u}} {t : F ⟶ P} {q : F ⟶ X} {p : P ⟶ B} {ρ : X ⟶ B}
  (sq : IsPullback t q p ρ) [Fibration p] [KanComplex X] [KanComplex B]
  {f₀ : F _⦋0⦌} {p₀ : P _⦋0⦌} {x₀ : X _⦋0⦌} {b₀ : B _⦋0⦌}
  (ht : t.app _ f₀ = p₀) (hq : q.app _ f₀ = x₀) (hp : p.app _ p₀ = b₀) (hρ : ρ.app _ x₀ = b₀)

omit [Fibration p] [KanComplex X] [KanComplex B] in
include hρ in
/-- On the fibre over the image of the base point of `X`, `p` is constant. -/
lemma fiber_w : (fiber p b₀).ι ≫ p = const x₀ ≫ ρ := by rw [fiber.ι_comp, const_comp, hρ]

/-- The fibre of `p`, as the fibre of the pullback over the base point of `X`. -/
def fiberIncl : (fiber p b₀ : SSet) ⟶ F :=
  sq.lift (fiber p b₀).ι (const x₀) (fiber_w hρ)

omit [Fibration p] [KanComplex X] [KanComplex B] in
/-- The inclusion of the fibre in the pullback, followed by the projection to `P`. -/
@[reassoc (attr := simp)]
lemma fiberIncl_fst : fiberIncl sq hρ ≫ t = (fiber p b₀).ι := sq.lift_fst _ _ _

omit [Fibration p] [KanComplex X] [KanComplex B] in
/-- The inclusion of the fibre in the pullback is constant in `X`. -/
@[reassoc (attr := simp)]
lemma fiberIncl_snd : fiberIncl sq hρ ≫ q = const x₀ := sq.lift_snd _ _ _

omit [Fibration p] [KanComplex X] [KanComplex B] in
include ht hq in
/-- The inclusion of the fibre in the pullback preserves the base points. -/
lemma fiberIncl_app_basePoint :
    (fiberIncl sq hρ).app _ (fiber.basePoint p hp) = f₀ := by
  have h := (Types.isPullback_iff _ _ _ _).1 (sq.map ((evaluation _ _).obj (.op ⦋0⦌)))
  refine h.2.1 _ _ ⟨?_, ?_⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberIncl_fst sq hρ) (.op ⦋0⦌))
      (fiber.basePoint p hp)).trans ?_
    exact (fiber.ι_app_basePoint p hp).trans ht.symm
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (fiberIncl_snd sq hρ) (.op ⦋0⦌))
      (fiber.basePoint p hp)).trans ?_
    exact (show (const x₀ : (fiber p b₀ : SSet) ⟶ X).app _ (fiber.basePoint p hp) = x₀ by
      simp).trans hq.symm

/-- The boundary map $`\pi_{n+1}(B) \to \pi_n(F)` of a pullback along a Kan fibration. -/
def pullbackδ (n : ℕ) (w : π (n + 1) B b₀) : π n F f₀ :=
  π.map (fiberIncl sq hρ) (fiberIncl_app_basePoint sq ht hq hp hρ) (δ p hp n w)

omit [KanComplex X] in
/-- The boundary of a class from `P` is trivial. -/
lemma pullbackδ_map (n : ℕ) (a : π (n + 1) P p₀) :
    pullbackδ sq ht hq hp hρ n (π.map p hp a) = 1 := by
  rw [pullbackδ, δ_map, π.map_one]

variable [Fibration q]

/-- *Exactness at the base*: a class with trivial boundary is the product of a class from `P` and a
class from `X`. -/
theorem exists_mul_of_pullbackδ_eq_one (n : ℕ) (w : π (n + 1) B b₀)
    (hw : pullbackδ sq ht hq hp hρ n w = 1) :
    ∃ (a : π (n + 1) P p₀) (v : π (n + 1) X x₀), w = π.map p hp a * π.map ρ hρ v := by
  let k : (fiber p b₀ : SSet) ⟶ (fiber q x₀ : SSet) :=
    fiber.lift (fiberIncl sq hρ) q x₀ (fiberIncl_snd sq hρ)
  have hk : k ≫ (fiber q x₀).ι = fiberIncl sq hρ := fiber.lift_ι _ _ _ _
  have hk₀ : k.app _ (fiber.basePoint p hp) = fiber.basePoint q hq := by
    refine Subtype.ext ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hk (.op ⦋0⦌))
      (fiber.basePoint p hp)).trans ?_
    have h₂ : (fiber.basePoint q hq).1 = f₀ := fiber.ι_app_basePoint _ _
    exact (fiberIncl_app_basePoint sq ht hq hp hρ).trans h₂.symm
  have hkm : k ≫ fiberMap t ρ sq.w x₀ hρ = 𝟙 _ := by
    rw [← cancel_mono (fiber p b₀).ι, Category.assoc, fiberMap_ι, reassoc_of% hk, fiberIncl_fst,
      Category.id_comp]
  obtain ⟨v, hv⟩ := (map_fiber_ι_eq_one_iff (he := hq) (π.map k hk₀ (δ p hp n w))).1 (by
    rw [← hw, pullbackδ, π.map_map]
    congr 1)
  refine (exists_mul_of_δ_eq hp n w (π.map ρ hρ v) ?_).imp fun a ha ↦ ⟨v, ha⟩
  rw [← δ_natural t ρ sq.w hq hp ht hρ n v, hv]
  exact (π_map_retract k _ hkm hk₀ (fiberMap_app_basePoint t ρ sq.w hq hp ht hρ) _).symm

include sq in

/-- *Gluing*: classes of `P` and `X` that agree in `B` come from a class of the pullback. -/
theorem exists_of_map_eq (n : ℕ) (a : π (n + 1) P p₀) (v : π (n + 1) X x₀)
    (h : π.map p hp a = π.map ρ hρ v) :
    ∃ x : π (n + 1) F f₀, π.map t ht x = a ∧ π.map q hq x = v := by
  have : KanComplex F := isFibrant_of_fibration q
  have : KanComplex P := isFibrant_of_fibration p
  obtain ⟨x, hx⟩ := (δ_eq_one_iff (he := hq) v).1
    (π_map_fiberMap_injective sq ht hq hp hρ n (by
      rw [δ_natural t ρ sq.w hq hp ht hρ n v, ← h, δ_map, π.map_one]))
  have hw : π.map p hp (π.map t ht x) = π.map ρ hρ (π.map q hq x) :=
    π_map_map_eq t p q ρ sq.w ht hp hq hρ x
  obtain ⟨f, hf⟩ := (map_eq_one_iff (he := hp) (a * (π.map t ht x)⁻¹)).1 (by
    rw [π.map_mul, ← π.mapHom_apply p hp (_)⁻¹, map_inv, π.mapHom_apply, hw, hx, h,
      mul_inv_cancel, π.one_eq_group_one])
  refine ⟨π.map (fiberIncl sq hρ) (fiberIncl_app_basePoint sq ht hq hp hρ) f * x, ?_, ?_⟩
  · have e : π.map t ht (π.map (fiberIncl sq hρ) (fiberIncl_app_basePoint sq ht hq hp hρ) f) =
        π.map (fiber p b₀).ι (fiber.ι_app_basePoint p hp) f := by
      rw [π.map_map]
      congr 1
      exact fiberIncl_fst sq hρ
    rw [π.map_mul, e, hf, inv_mul_cancel_right]
  · have e : π.map q hq (π.map (fiberIncl sq hρ) (fiberIncl_app_basePoint sq ht hq hp hρ) f) =
        1 := by
      rw [π.map_map, ← π_map_const (X := (fiber p b₀ : SSet)) x₀ (by simp) f]
      congr 1
      exact fiberIncl_snd sq hρ
    rw [π.map_mul, e, hx, π.one_eq_group_one, one_mul]

end Square

section Natural

variable {F P X B F' P' X' B' : SSet.{u}} {t : F ⟶ P} {q : F ⟶ X} {p : P ⟶ B} {ρ : X ⟶ B}
  {t' : F' ⟶ P'} {q' : F' ⟶ X'} {p' : P' ⟶ B'} {ρ' : X' ⟶ B'}
  (sq : IsPullback t q p ρ) (sq' : IsPullback t' q' p' ρ') [Fibration p] [Fibration p']
  [KanComplex B] [KanComplex B']
  {f₀ : F _⦋0⦌} {p₀ : P _⦋0⦌} {x₀ : X _⦋0⦌} {b₀ : B _⦋0⦌}
  (ht : t.app _ f₀ = p₀) (hq : q.app _ f₀ = x₀) (hp : p.app _ p₀ = b₀) (hρ : ρ.app _ x₀ = b₀)
  {f₀' : F' _⦋0⦌} {p₀' : P' _⦋0⦌} {x₀' : X' _⦋0⦌} {b₀' : B' _⦋0⦌}
  (ht' : t'.app _ f₀' = p₀') (hq' : q'.app _ f₀' = x₀') (hp' : p'.app _ p₀' = b₀')
  (hρ' : ρ'.app _ x₀' = b₀')
  (κF : F ⟶ F') (κP : P ⟶ P') (κX : X ⟶ X') (κB : B ⟶ B')
  (w₁ : κF ≫ t' = t ≫ κP) (w₂ : κF ≫ q' = q ≫ κX) (w₃ : κP ≫ p' = p ≫ κB)
  (hF : κF.app _ f₀ = f₀') (hP : κP.app _ p₀ = p₀') (hX : κX.app _ x₀ = x₀')
  (hB : κB.app _ b₀ = b₀')

include w₁ w₂ w₃ hP hX in

/-- The boundary map is natural in the pullback square. -/
theorem pullbackδ_natural (n : ℕ) (w : π (n + 1) B b₀) :
    π.map κF hF (pullbackδ sq ht hq hp hρ n w) =
      pullbackδ sq' ht' hq' hp' hρ' n (π.map κB hB w) := by
  rw [pullbackδ, pullbackδ, ← δ_natural κP κB w₃ hp hp' hP hB n w]
  refine π_map_map_eq _ _ _ _ (sq'.hom_ext ?_ ?_) _ _ _ _ _
  · rw [Category.assoc, Category.assoc, w₁, fiberIncl_fst_assoc, fiberIncl_fst, fiberMap_ι]
  · rw [Category.assoc, Category.assoc, w₂, fiberIncl_snd_assoc, fiberIncl_snd, const_comp,
      comp_const, hX]

end Natural

end SSet.KanComplex
