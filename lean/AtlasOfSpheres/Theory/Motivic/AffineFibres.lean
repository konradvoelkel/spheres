import AtlasOfSpheres.Theory.Motivic.OctonionicHopf

/-!
# Projections with affine fibres given by a pairing

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Main result: `isA1Equiv_of_pairing`. Let `β : B ⟶ 𝔸ⁿ⁺¹ ∖ 0`, and let `X ⟶ B` be the space of the
`(b, y, z)` with `β(b) · y = g(b, z)`, where `z` runs through an affine space and `g` is any
function. Then `X ⟶ B` is an A¹-equivalence. Where a coordinate of `β(b)` is invertible, the
corresponding coordinate of `y` is a function of the others, and the fibre is an affine space.

Every base scheme, and presheaves `B` that need not be representable. The statement is classical for
bundles of affine spaces over schemes.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh TauCeti Matrix

noncomputable section

namespace AtlasOfSpheres

open Punctured QuadricSphere

variable {S : Scheme.{u}} {n m : ℕ}

section Algebra

variable {R T : Type*} [CommRing R] [CommRing T]

/-- The vector `t y`, corrected in the coordinate `i`. -/
def corrY (i : Fin (n + 1)) (t c : R) (y : Fin (n + 1) → R) : Fin (n + 1) → R :=
  t • y + (Pi.single i c : Fin (n + 1) → R)

lemma map_corrY (f : R →+* T) (i : Fin (n + 1)) (t c : R) (y : Fin (n + 1) → R) :
    (fun j ↦ f (corrY i t c y j)) = corrY i (f t) (f c) fun j ↦ f (y j) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [corrY]
  · simp [corrY, h]

lemma dot_corrY {i : Fin (n + 1)} {q d e : R} {x y : Fin (n + 1) → R} (hq : q * x i = 1)
    (h : x ⬝ᵥ y = d) (t : R) : (x ⬝ᵥ corrY i t (q * (e - t * d)) y : R) = e := by
  rw [corrY, dotProduct_add, dotProduct_smul, dotProduct_single, h, smul_eq_mul]
  linear_combination (e - t * d) * hq

end Algebra

/-- A vector with a pairing equal to `1` has no zero. -/
lemma nz_of_dot {V : SmFtSite S} {x y : Fin (n + 1) → Fun V} (h : x ⬝ᵥ y = 1) : Nz x := by
  refine nz_iff.2 fun p ↦ ?_
  by_contra k
  push Not at k
  have k' (i) : valAt p (x i) = 0 := by
    by_contra l
    exact k i ((OP2.Symplectic.mem_basicOpen_iff_valAt _ _).2 l)
  have e := congrArg (valAt p) h
  rw [map_one] at e
  refine one_ne_zero (e.symm.trans ((map_sum (valAt p) _ _).trans
    (Finset.sum_eq_zero fun i _ ↦ ?_)))
  rw [map_mul, k' i, zero_mul]

/-- *The projection* `{(b, y, z) : β(b) · y = g(b, z)} ⟶ B` *is an A¹-equivalence.* -/
theorem isA1Equiv_of_pairing {X B : Pts S} (f : X ⟶ B)
    (β : B ⟶ nz S n ⋙ CategoryTheory.forget Pointed.{u})
    (y : ∀ V, X.obj V → Fin (n + 1) → Fun V.unop) (z : ∀ V, X.obj V → Fin m → Fun V.unop)
    (g : ∀ V, B.obj V → (Fin m → Fun V.unop) → Fun V.unop)
    (hy : ∀ {V W} (k : V ⟶ W) x, y W (X.map k x) = fun i ↦ pull k.unop (y V x i))
    (hz : ∀ {V W} (k : V ⟶ W) x, z W (X.map k x) = fun i ↦ pull k.unop (z V x i))
    (hg : ∀ {V W} (k : V ⟶ W) b c, g W (B.map k b) (fun i ↦ pull k.unop (c i)) =
      pull k.unop (g V b c))
    (eqn : ∀ V x, crd (β.app V (f.app V x)) ⬝ᵥ y V x = g V (f.app V x) (z V x))
    (ext : ∀ V x x', f.app V x = f.app V x' → y V x = y V x' → z V x = z V x' → x = x')
    (mk : ∀ V b c d, crd (β.app V b) ⬝ᵥ c = g V b d → ∃ x, f.app V x = b ∧ y V x = c ∧ z V x = d) :
    IsA1Equiv (dis.map f) := by
  refine isA1Equiv_of_local_over (nisnevichLocal S) f β ((List.finRange (n + 1)).map (crdFun S n))
    (fun V x a ↦ ?_) fun a ha P hP ↦ ?_
  · obtain ⟨i, hi⟩ := nz_iff.1 x.2 a
    exact ⟨_, List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩, hi⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  let P' : Part B := P.comap β
  have hu {V : (SmFtSite S)ᵒᵖ} (b : P'.pts.obj V) : IsUnit (crd (β.app V b.1) i) := hP V _ b.2
  let q {V : (SmFtSite S)ᵒᵖ} (b : P'.pts.obj V) : Fun V.unop := Ring.inverse (crd (β.app V b.1) i)
  have hq {V : (SmFtSite S)ᵒᵖ} (b : P'.pts.obj V) : q b * crd (β.app V b.1) i = 1 :=
    Ring.inverse_mul_cancel _ (hu b)
  have hβ {V W : (SmFtSite S)ᵒᵖ} (k : V ⟶ W) (b : P'.pts.obj V) :
      crd (β.app W (P'.pts.map k b).1) i = pull k.unop (crd (β.app V b.1) i) :=
    congrFun (congrArg (fun t ↦ crd t) (NatTrans.naturality_apply β k b.1)) i
  have hqn {V W : (SmFtSite S)ᵒᵖ} (k : V ⟶ W) (b : P'.pts.obj V) :
      q (P'.pts.map k b) = pull k.unop (q b) :=
    (congrArg Ring.inverse (hβ k b)).trans
      (OP2.Symplectic.map_ringInverse (pull k.unop) (hu b)).symm
  -- the section
  let y₀ {V : (SmFtSite S)ᵒᵖ} (b : P'.pts.obj V) : Fin (n + 1) → Fun V.unop :=
    corrY i 0 (q b * (g V b.1 0 - 0 * 0)) 0
  have h₀ {V : (SmFtSite S)ᵒᵖ} (b : P'.pts.obj V) : crd (β.app V b.1) ⬝ᵥ y₀ b = g V b.1 0 :=
    dot_corrY (hq b) (dotProduct_zero _) 0
  choose sec s₁ s₂ s₃ using fun (V : (SmFtSite S)ᵒᵖ) (b : P'.pts.obj V) ↦ mk V b.1 (y₀ b) 0 (h₀ b)
  have z₀ {V W : (SmFtSite S)ᵒᵖ} (k : V ⟶ W) {l : ℕ} :
      (0 : Fin l → Fun W.unop) = fun j ↦ pull k.unop ((0 : Fin l → Fun V.unop) j) :=
    funext fun _ ↦ (map_zero (pull k.unop)).symm
  have f_nat {V W : (SmFtSite S)ᵒᵖ} (k : V ⟶ W) (x : X.obj V) :
      f.app W (X.map k x) = B.map k (f.app V x) := NatTrans.naturality_apply f k x
  have g₀ {V W : (SmFtSite S)ᵒᵖ} (k : V ⟶ W) (b : P'.pts.obj V) :
      g W (P'.pts.map k b).1 0 = pull k.unop (g V b.1 0) := by
    rw [z₀ k]
    exact hg k b.1 0
  have hy₀ {V W : (SmFtSite S)ᵒᵖ} (k : V ⟶ W) (b : P'.pts.obj V) :
      y₀ (P'.pts.map k b) = fun j ↦ pull k.unop (y₀ b j) := by
    refine Eq.trans ?_ (map_corrY (pull k.unop) i 0 _ 0).symm
    rw [map_zero, map_mul, map_sub, map_mul, map_zero, ← z₀ k, ← g₀, ← hqn]
  -- base change of a family of functions
  let pl {V W : (SmFtSite S)ᵒᵖ} (k : V ⟶ W) {l : ℕ} (c : Fin l → Fun V.unop) : Fin l → Fun W.unop :=
    fun j ↦ pull k.unop (c j)
  let s : P'.pts ⟶ (P'.comap f).pts :=
    { app := fun V ↦ TypeCat.ofHom fun b ↦ ⟨sec V b, by
        change P'.mem V (f.app V (sec V b))
        rw [s₁]
        exact b.2⟩
      naturality := fun V W k ↦ typ_ext fun b ↦ Subtype.ext (ext W _ _
        ((s₁ W _).trans ((congrArg (B.map k) (s₁ V b)).symm.trans (f_nat k _).symm))
        ((s₂ W _).trans ((hy₀ k b).trans ((congrArg (pl k) (s₂ V b)).symm.trans (hy k _).symm)))
        ((s₃ W _).trans ((z₀ k).trans ((congrArg (pl k) (s₃ V b)).symm.trans (hz k _).symm)))) }
  let r : (P'.comap f).pts ⟶ P'.pts := Part.restr f P'
  -- the contraction
  have hK {V : (SmFtSite S)ᵒᵖ} (x : (P'.comap f).pts.obj V) (t : Fun V.unop) :
      crd (β.app V (r.app V x).1) ⬝ᵥ corrY i t (q (r.app V x) * (g V (r.app V x).1 (t • z V x.1) -
        t * g V (r.app V x).1 (z V x.1))) (y V x.1) = g V (r.app V x).1 (t • z V x.1) :=
    dot_corrY (hq (r.app V x)) (eqn V x.1) t
  choose con c₁ c₂ c₃ using fun (V : (SmFtSite S)ᵒᵖ) (a : (timesLine (P'.comap f).pts).obj V) ↦
    mk V (r.app V a.1).1 _ _ (hK a.1 a.2)
  have er {V W : (SmFtSite S)ᵒᵖ} (k : V ⟶ W) (x : (P'.comap f).pts.obj V) :
      r.app W ((P'.comap f).pts.map k x) = P'.pts.map k (r.app V x) :=
    NatTrans.naturality_apply r k x
  have ez {V W : (SmFtSite S)ᵒᵖ} (k : V ⟶ W) (x : (P'.comap f).pts.obj V) (t : Fun V.unop) :
      pull k.unop t • z W (X.map k x.1) = fun j ↦ pull k.unop ((t • z V x.1) j) := by
    rw [hz]
    exact funext fun _ ↦ (map_mul (pull k.unop) _ _).symm
  have ey {V W : (SmFtSite S)ᵒᵖ} (k : V ⟶ W) (x : (P'.comap f).pts.obj V) (t : Fun V.unop) :
      corrY i (pull k.unop t) (q (P'.pts.map k (r.app V x)) *
        (g W (B.map k (r.app V x).1) (pull k.unop t • z W (X.map k x.1)) -
          pull k.unop t * g W (B.map k (r.app V x).1) (z W (X.map k x.1)))) (y W (X.map k x.1)) =
      fun j ↦ pull k.unop (corrY i t (q (r.app V x) * (g V (r.app V x).1 (t • z V x.1) -
        t * g V (r.app V x).1 (z V x.1))) (y V x.1) j) := by
    refine Eq.trans ?_ (map_corrY (pull k.unop) i t _ _).symm
    rw [map_mul, map_sub, map_mul, ← hg, ← hg, ← hqn, ← ez, ← hz, ← hy]
  let K : timesLine (P'.comap f).pts ⟶ (P'.comap f).pts :=
    { app := fun V ↦ TypeCat.ofHom fun a ↦ ⟨con V a, by
        change P'.mem V (f.app V (con V a))
        rw [c₁]
        exact (r.app V a.1).2⟩
      naturality := fun V W k ↦ typ_ext fun a ↦ Subtype.ext (ext W _ _
        ((c₁ W _).trans ((congrArg Subtype.val (er k a.1)).trans
          ((congrArg (B.map k) (c₁ V a)).symm.trans (f_nat k _).symm)))
        ((c₂ W _).trans (Eq.trans (congrArg (fun b : P'.pts.obj W ↦ corrY i (pull k.unop a.2) (q b *
          (g W b.1 (pull k.unop a.2 • z W (X.map k a.1.1)) - pull k.unop a.2 *
            g W b.1 (z W (X.map k a.1.1)))) (y W (X.map k a.1.1))) (er k a.1))
          ((ey k a.1 a.2).trans ((congrArg (pl k) (c₂ V a)).symm.trans (hy k _).symm))))
        ((c₃ W _).trans ((ez k a.1 a.2).trans
          ((congrArg (pl k) (c₃ V a)).symm.trans (hz k _).symm)))) }
  refine (isA1Equiv_of_lineRetract s r ?_ K ?_ ?_).2
  · exact NatTrans.ext (funext fun V ↦ typ_ext fun b ↦ Subtype.ext (s₁ V b))
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ Subtype.ext (ext V _ _ ?_ ?_ ?_))
    · exact (c₁ V _).trans (s₁ V (r.app V x)).symm
    · refine (c₂ V _).trans (Eq.trans ?_ (s₂ V (r.app V x)).symm)
      change corrY i ((0 : ℤ) : Fun V.unop) (_ * (g V _ (((0 : ℤ) : Fun V.unop) • _) -
        ((0 : ℤ) : Fun V.unop) * _)) _ = _
      rw [Int.cast_zero, zero_smul, zero_mul]
      simp only [y₀, corrY, zero_smul, mul_zero]
      rfl
    · refine (c₃ V _).trans (Eq.trans ?_ (s₃ V (r.app V x)).symm)
      change ((0 : ℤ) : Fun V.unop) • _ = _
      rw [Int.cast_zero, zero_smul]
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ Subtype.ext (ext V _ _ ?_ ?_ ?_))
    · exact c₁ V _
    · refine (c₂ V _).trans ?_
      change corrY i ((1 : ℤ) : Fun V.unop) (_ * (g V _ (((1 : ℤ) : Fun V.unop) • _) -
        ((1 : ℤ) : Fun V.unop) * _)) _ = _
      rw [Int.cast_one, one_smul, one_mul, sub_self, mul_zero, corrY, one_smul, Pi.single_zero,
        add_zero]
      rfl
    · refine (c₃ V _).trans ?_
      change ((1 : ℤ) : Fun V.unop) • _ = _
      rw [Int.cast_one, one_smul]
      rfl

end AtlasOfSpheres

end
