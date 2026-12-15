import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# The algebraic simplices

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`AlgSimplex R p = R[t₀, …, t_p]/(∑ tᵢ - 1)`, the functions on the algebraic `p`-simplex over `R`, as
a functor of the ring and of the simplex (`algSimplex`). `AlgSimplex.comb c = ∑ cᵢ tᵢ` is the affine
function with the values `cᵢ` at the vertices.
-/

universe u

open CategoryTheory Opposite MvPolynomial

noncomputable section

namespace AtlasOfSpheres

/-- **The coordinate ring `R[Δ^p] = R[t₀, …, t_p]/(∑ tᵢ - 1)`** of the algebraic `p`-simplex. -/
def AlgSimplex (R : Type u) [CommRing R] (p : ℕ) : Type u :=
  MvPolynomial (Fin (p + 1)) R ⧸ Ideal.span {(∑ i, X i - 1 : MvPolynomial (Fin (p + 1)) R)}

namespace AlgSimplex

variable {R R' R'' A : Type u} [CommRing R] [CommRing R'] [CommRing R''] [CommRing A] {p q r : ℕ}

instance : CommRing (AlgSimplex R p) :=
  inferInstanceAs (CommRing (_ ⧸ _))

/-- The constants. -/
def C (R : Type u) [CommRing R] (p : ℕ) : R →+* AlgSimplex R p :=
  (Ideal.Quotient.mk _).comp MvPolynomial.C

/-- The barycentric coordinates. -/
def t (R : Type u) [CommRing R] {p : ℕ} (i : Fin (p + 1)) : AlgSimplex R p :=
  Ideal.Quotient.mk _ (X i)

theorem sum_t : ∑ i, t R (p := p) i = 1 := by
  have h : Ideal.Quotient.mk (Ideal.span {(∑ i, X i - 1 : MvPolynomial (Fin (p + 1)) R)})
      (∑ i, X i - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  rw [map_sub, map_sum, map_one, sub_eq_zero] at h
  exact h

/-- The homomorphism given by one on the constants and by elements with sum one. -/
def lift (φ : R →+* A) (v : Fin (p + 1) → A) (hv : ∑ i, v i = 1) : AlgSimplex R p →+* A :=
  Ideal.Quotient.lift _ (eval₂Hom φ v) fun x hx ↦ by
    have h : Ideal.span {(∑ i, X i - 1 : MvPolynomial (Fin (p + 1)) R)} ≤
        RingHom.ker (eval₂Hom φ v) := by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
      rw [map_sub, map_sum, map_one]
      simp only [eval₂Hom_X']
      rw [hv, sub_self]
    exact h hx

@[simp]
theorem lift_C (φ : R →+* A) (v : Fin (p + 1) → A) (hv : ∑ i, v i = 1) (a : R) :
    lift φ v hv (C R p a) = φ a := by
  exact eval₂Hom_C φ v a

@[simp]
theorem lift_t (φ : R →+* A) (v : Fin (p + 1) → A) (hv : ∑ i, v i = 1) (i : Fin (p + 1)) :
    lift φ v hv (t R i) = v i := by
  exact eval₂Hom_X' φ v i

theorem hom_ext {f g : AlgSimplex R p →+* A} (hC : ∀ a, f (C R p a) = g (C R p a))
    (ht : ∀ i, f (t R i) = g (t R i)) : f = g :=
  Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext hC ht)

/-- The map induced by a homomorphism of rings and a monotone map `[q] → [p]`:
`tᵢ ↦ ∑_{θ k = i} t_k`. -/
def map (φ : R →+* R') (θ : Fin (q + 1) → Fin (p + 1)) : AlgSimplex R p →+* AlgSimplex R' q :=
  lift ((C R' q).comp φ) (fun i ↦ ∑ k with θ k = i, t R' k) (by
    rw [Finset.sum_fiberwise, sum_t])

@[simp]
theorem map_C (φ : R →+* R') (θ : Fin (q + 1) → Fin (p + 1)) (a : R) :
    map φ θ (C R p a) = C R' q (φ a) :=
  lift_C _ _ _ _

@[simp]
theorem map_t (φ : R →+* R') (θ : Fin (q + 1) → Fin (p + 1)) (i : Fin (p + 1)) :
    map φ θ (t R i) = ∑ k with θ k = i, t R' k :=
  lift_t _ _ _ _

theorem map_id : map (RingHom.id R) (id : Fin (p + 1) → _) = RingHom.id _ :=
  hom_ext (by simp) fun i ↦ by simp [Finset.filter_eq']

theorem map_comp (φ : R →+* R') (ψ : R' →+* R'') (θ : Fin (q + 1) → Fin (p + 1))
    (η : Fin (r + 1) → Fin (q + 1)) : (map ψ η).comp (map φ θ) = map (ψ.comp φ) (θ ∘ η) :=
  hom_ext (by simp) fun i ↦ by
    simp only [RingHom.comp_apply, map_t, map_sum, Function.comp_apply]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun l ↦ θ (η l) = i)
      (t := Finset.univ.filter fun k ↦ θ k = i) (g := η) (by simp)]
    refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨fun h ↦ ⟨h ▸ hk, h⟩, fun h ↦ h.2⟩

/-- The combination `∑ᵢ c(τ i) tᵢ` of the coordinates with constant coefficients. -/
def comb (c : Fin (p + 1) → R) : AlgSimplex R p :=
  ∑ i, C R p (c i) * t R i

theorem map_comb (φ : R →+* R') (θ : Fin (q + 1) → Fin (p + 1)) (c : Fin (p + 1) → R) :
    map φ θ (comb c) = comb (fun k ↦ φ (c (θ k))) := by
  simp only [comb, map_sum, map_mul, map_C, map_t, Finset.mul_sum]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := θ)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  rw [(Finset.mem_filter.1 hk).2]

theorem comb_const (a : R) : comb (p := p) (fun _ ↦ a) = C R p a := by
  rw [comb, ← Finset.mul_sum, sum_t, mul_one]

end AlgSimplex

/-- The algebraic simplices as a functor of the ring and of the simplex. -/
def algSimplex : CommRingCat.{u} ⥤ SimplexCategoryᵒᵖ ⥤ CommRingCat.{u} where
  obj R :=
    { obj := fun p ↦ CommRingCat.of (AlgSimplex R p.unop.len)
      map := fun θ ↦ CommRingCat.ofHom (AlgSimplex.map (RingHom.id R) θ.unop.toOrderHom)
      map_id := fun _ ↦ congrArg CommRingCat.ofHom AlgSimplex.map_id
      map_comp := fun θ η ↦ congrArg CommRingCat.ofHom (AlgSimplex.map_comp (RingHom.id R)
        (RingHom.id R) θ.unop.toOrderHom η.unop.toOrderHom).symm }
  map φ :=
    { app := fun _ ↦ CommRingCat.ofHom (AlgSimplex.map φ.hom id)
      naturality := fun _ _ θ ↦ congrArg CommRingCat.ofHom
        ((AlgSimplex.map_comp (RingHom.id _) φ.hom θ.unop.toOrderHom id).trans
          (AlgSimplex.map_comp φ.hom (RingHom.id _) id θ.unop.toOrderHom).symm) }
  map_id _ := NatTrans.ext (funext fun _ ↦ congrArg CommRingCat.ofHom AlgSimplex.map_id)
  map_comp φ ψ := NatTrans.ext (funext fun _ ↦ congrArg CommRingCat.ofHom
    (AlgSimplex.map_comp φ.hom ψ.hom id id).symm)

end AtlasOfSpheres
