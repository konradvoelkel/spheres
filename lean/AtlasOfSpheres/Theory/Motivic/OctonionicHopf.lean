import AtlasOfSpheres.Theory.Motivic.OctonionicPlaneSpheres
import AtlasOfSpheres.Theory.Motivic.HomotopySquare
import AtlasOfSpheres.Theory.Motivic.SplitCayleyPlaneCofibre

/-!
# The split octonionic plane is the cofibre of the Hopf map

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The norm of the split octonions is multiplicative, so the *Hopf construction* on their product is
the map `(u, v) ↦ (conj (u v), N u, N v)` from the quadric `N u + N v = 1` to the quadric of the
`(x, a, b)` with `N x = a b`, `a + b = 1`. With `z = -N v` the target is `Q₈`, `x · y = z (1 + z)`.
This is `hopf S`; its definition uses only the product, the conjugation and the norm of TauCeti's
`Octonion`.

Main results, over every scheme `S`:

* `hopf_homotopy`: on the quadric `N u + N v = 1`, the attaching map of the cell of the plane and
  the Hopf map are homotopic along the affine line, as maps to the complement of the pole. The
  homotopy `hopfHomotopy S` is an explicit polynomial formula.
* `ptA1Iso_sph`: this quadric, pointed at `(0, 1)`, is `S^{15,8}` by a zigzag of pointed
  A¹-equivalences.
* `octonionicPlane_hopf`: the plane is A¹-equivalent to the homotopy cofibre of `hopf S`.
* `octonionicPlane_hopf_scheme`: over `Spec k`, for every commutative ring `k`, the plane is the
  presheaf represented by the smooth affine scheme `OP2.plane k`.

## Conventions

The identifications of the source with `S^{15,8}` and of the target with `S^{8,4}` are those of
`ptA1Iso_sph` and `ptA1Iso_quadric`; no orientation is compared, so the class of `hopf S` between
the spheres is only defined up to the choice of these zigzags. The formula uses `conj (u v)` and not
`u v`; that it is the join form of the Hopf construction, up to pointed A¹-equivalences of source
and target, is `hopfConstruction_iso_hopf` in `OctonionicHopfElement.lean`. An automorphism of
source or target changes the class, not the cofibre. The map `hopf S` is pointed; the homotopy moves
the base point, and the equivalence of the plane with the cofibre is one of unpointed spaces.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh TauCeti Matrix

noncomputable section

namespace AtlasOfSpheres.OP2.Symplectic

open Punctured QuadricSphere

/-! ## Algebra -/

section Algebra

variable {R T : Type u} [CommRing R] [CommRing T]

/-- The point with homogeneous coordinates `(s, u, v)`, where `s² + N u + N v = 1`. -/
def homPt (s : R) (u v : Octonion R) : AlbertAlgebra R :=
  ⟨![s * s, Octonion.norm v, Octonion.norm u], ![Octonion.conj (u * v), s • u, s • v]⟩

lemma isRankOne_homPt {s : R} {u v : Octonion R}
    (h : s * s + Octonion.norm u + Octonion.norm v = 1) : IsRankOne (homPt s u v) where
  trace := by
    change s * s + Octonion.norm v + Octonion.norm u = 1
    linear_combination h
  diag i := by
    fin_cases i
    · change Octonion.norm v * Octonion.norm u = Octonion.norm (Octonion.conj (u * v))
      rw [Octonion.norm_conj, Octonion.norm_mul, mul_comm]
    · change Octonion.norm u * (s * s) = Octonion.norm (s • u)
      rw [Octonion.norm_smul]
      ring
    · change (s * s) * Octonion.norm v = Octonion.norm (s • v)
      rw [Octonion.norm_smul]
      ring
  off i := by
    fin_cases i
    · change Octonion.conj ((s • u) * (s • v)) = (s * s) • Octonion.conj (u * v)
      rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_smul]
    · change Octonion.conj ((s • v) * Octonion.conj (u * v)) = Octonion.norm v • (s • u)
      rw [smul_mul_assoc, map_smul, Octonion.conj_mul, Octonion.conj_conj, Octonion.mul_mul_conj,
        smul_comm]
    · change Octonion.conj (Octonion.conj (u * v) * (s • u)) = Octonion.norm u • (s • v)
      rw [mul_smul_comm, map_smul, Octonion.conj_mul, Octonion.conj_conj, Octonion.conj_mul_mul,
        smul_comm]

/-- An element of the Albert algebra in symplectic coordinates. -/
def triOf (A : AlbertAlgebra R) : Tri R := (bivOf A, nOf A, wOf A)

lemma toAlbert_triOf (A : AlbertAlgebra R) :
    toAlbert (triOf A).1 (triOf A).2.1 (triOf A).2.2 = A := toAlbert_of A

lemma tri_ext {y y' : Tri R} (h : toAlbert y.1 y.2.1 y.2.2 = toAlbert y'.1 y'.2.1 y'.2.2) :
    y = y' := albertEquiv.injective h

lemma map_triOf (f : R →+* T) (A : AlbertAlgebra R) : (triOf A).map f = triOf (OP2.map f A) :=
  tri_ext (by rw [map_toAlbert, toAlbert_triOf, toAlbert_triOf])

lemma isPlane_triOf {A : AlbertAlgebra R} (h : IsRankOne A) :
    IsPlane (triOf A).1 (triOf A).2.1 (triOf A).2.2 :=
  isPlane_of_isRankOne (by rwa [toAlbert_triOf])

/-- The octonion `u`, with the coordinates outside the isotropic subspace `b = 0`, `w = 0`
multiplied by `f`. -/
def scaleU (f : R) (u : Octonion R) : Octonion R := ⟨u.a, f * u.b, u.v, f • u.w⟩

/-- The octonion `v`, with the coordinates outside the isotropic subspace `b = 0`, `v = 0`
multiplied by `f`. -/
def scaleV (f : R) (v : Octonion R) : Octonion R := ⟨v.a, f * v.b, f • v.v, v.w⟩

lemma norm_scaleU (f : R) (u : Octonion R) :
    Octonion.norm (scaleU f u) = f * Octonion.norm u := by
  simp only [Octonion.norm_def, scaleU, dotProduct_smul, smul_eq_mul]
  ring

lemma norm_scaleV (f : R) (v : Octonion R) :
    Octonion.norm (scaleV f v) = f * Octonion.norm v := by
  simp only [Octonion.norm_def, scaleV, smul_dotProduct, smul_eq_mul]
  ring

lemma scaleU_one (u : Octonion R) : scaleU 1 u = u := by simp [scaleU]
lemma scaleV_one (v : Octonion R) : scaleV 1 v = v := by simp [scaleV]

/-- *The homotopy*: `s = 0` gives the Hopf map, `s = 1` the cell. -/
def hopfPt (s : R) (u v : Octonion R) : AlbertAlgebra R :=
  homPt s (scaleU (1 - s * s) u) (scaleV (1 - s * s) v)

lemma isRankOne_hopfPt (s : R) {u v : Octonion R} (h : Octonion.norm u + Octonion.norm v = 1) :
    IsRankOne (hopfPt s u v) := by
  refine isRankOne_homPt ?_
  rw [norm_scaleU, norm_scaleV]
  linear_combination (1 - s * s) * h

lemma map_hopfPt (f : R →+* T) (s : R) (u v : Octonion R) :
    OP2.map f (hopfPt s u v) = hopfPt (f s) (Octonion.map f u) (Octonion.map f v) := by
  have hu : Octonion.map f (scaleU (1 - s * s) u) = scaleU (1 - f s * f s) (Octonion.map f u) := by
    refine Octonion.ext ?_ ?_ (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> simp [scaleU]
  have hv : Octonion.map f (scaleV (1 - s * s) v) = scaleV (1 - f s * f s) (Octonion.map f v) := by
    refine Octonion.ext ?_ ?_ (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> simp [scaleV]
  have hn (x : Octonion R) : f (Octonion.norm x) = Octonion.norm (Octonion.map f x) := by
    simp [Octonion.norm_def, RingHom.map_dotProduct]
  rw [hopfPt, hopfPt, ← hu, ← hv]
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · fin_cases i
    · exact map_mul f s s
    · exact hn _
    · exact hn _
  · fin_cases i
    · change Octonion.map f (Octonion.conj _) = Octonion.conj _
      rw [← conj_map, map_mul]
    · exact Octonion.map_smul f s _
    · exact Octonion.map_smul f s _

/-- Where the homotopy meets the pole, `N u + N v` vanishes. -/
lemma hopfPt_ne_pole {k : Type u} [Field k] {s : k} {u v : Octonion k}
    (h : Octonion.norm u + Octonion.norm v = 1) (hn : (triOf (hopfPt s u v)).2.1 = Vec.zero)
    (ho : off (triOf (hopfPt s u v)).1 = Vec.zero) : False := by
  have h₁ : 1 * 1 + -1 * (s * s * 1 - _ * 0 + _ * 0 - _ * 0 + _ * 0) + 0 * 1 = (0 : k) :=
    congrArg Vec.x1 ho
  have hs : s * s = 1 := by linear_combination -h₁
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  have z {a : k} (ha : s * a = 0) : a = 0 := (mul_eq_zero.1 ha).resolve_left hs0
  have a₁ : v.a = 0 := z (neg_eq_zero.1 (congrArg Vec.x6 hn))
  have a₂ : v.w 2 = 0 := z (congrArg Vec.x5 hn)
  have a₃ : u.v 0 = 0 := z (congrArg Vec.x3 hn)
  have a₄ : u.v 1 = 0 := z (congrArg Vec.x4 hn)
  have o₃ := congrArg Vec.x3 ho
  have o₄ := congrArg Vec.x4 ho
  have o₅ := congrArg Vec.x5 ho
  have o₆ := congrArg Vec.x6 ho
  simp only [off, Vec.lin, Biv.act, e₁, triOf, bivOf, Vec.zero] at o₃ o₄ o₅ o₆
  have a₅ : v.w 1 = 0 := z (by
    change _ + -1 * (_ - (s * v.w 1) * 1 + _ - _ + _) + _ = (0 : k) at o₃
    linear_combination o₃)
  have a₆ : v.w 0 = 0 := z (by
    change _ + -1 * (_ - -(s * v.w 0) * 1 + _ - _ + _) + _ = (0 : k) at o₄
    linear_combination -o₄)
  have a₇ : u.a = 0 := z (by
    change _ + -1 * (_ - -(s * u.a) * 1 + _ - _ + _) + _ = (0 : k) at o₅
    linear_combination -o₅)
  have a₈ : u.v 2 = 0 := z (by
    change _ + -1 * (_ - -(s * u.v 2) * 1 + _ - _ + _) + _ = (0 : k) at o₆
    linear_combination -o₆)
  rw [Octonion.norm_def, Octonion.norm_def, dotProduct, dotProduct, Fin.sum_univ_three,
    Fin.sum_univ_three, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈] at h
  simp at h

lemma norm_map' (f : R →+* T) (x : Octonion R) :
    Octonion.norm (Octonion.map f x) = f (Octonion.norm x) := by
  simp [Octonion.norm_def, RingHom.map_dotProduct]

lemma oct_map_id (x : Octonion R) : Octonion.map (RingHom.id R) x = x := by
  rw [Octonion.map_id]; rfl

lemma oct_map_map {U : Type u} [CommRing U] (f : R →+* T) (g : T →+* U) (x : Octonion R) :
    Octonion.map g (Octonion.map f x) = Octonion.map (g.comp f) x := by
  rw [Octonion.map_comp]; rfl

/-- The value of the Hopf construction in the coordinates of `Q₈`. -/
def hopfQuadric (u v : Octonion R) (h : Octonion.norm u + Octonion.norm v = 1) : Quadric R 4 :=
  let x := Octonion.conj (u * v)
  ⟨(![x.a, x.v 0, x.v 1, x.v 2], ![-x.b, x.w 0, x.w 1, x.w 2], -Octonion.norm v), by
    have e : Octonion.norm x = Octonion.norm u * Octonion.norm v := by
      rw [Octonion.norm_conj, Octonion.norm_mul]
    rw [Octonion.norm_def, dotProduct, Fin.sum_univ_three] at e
    rw [dotProduct, Fin.sum_univ_four]
    change x.a * -x.b + x.v 0 * x.w 0 + x.v 1 * x.w 1 + x.v 2 * x.w 2 = _
    linear_combination -e - Octonion.norm v * h⟩

lemma hopfQuadric_base (h : Octonion.norm (0 : Octonion R) + Octonion.norm (1 : Octonion R) = 1) :
    hopfQuadric 0 1 h = quadricPoint R 4 := by
  refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_))
  · fin_cases i <;> simp [hopfQuadric, quadricPoint]
  · fin_cases i <;> simp [hopfQuadric, quadricPoint]
  · simp [hopfQuadric, quadricPoint]

lemma map_hopfQuadric (f : R →+* T) (u v : Octonion R)
    (h : Octonion.norm u + Octonion.norm v = 1)
    (h' : Octonion.norm (Octonion.map f u) + Octonion.norm (Octonion.map f v) = 1) :
    hopfQuadric (Octonion.map f u) (Octonion.map f v) h' = quadricMap f (hopfQuadric u v h) := by
  have e : Octonion.conj (Octonion.map f u * Octonion.map f v) =
      Octonion.map f (Octonion.conj (u * v)) := by rw [← map_mul, conj_map]
  refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_))
  · simp only [hopfQuadric, quadricMap, e]
    fin_cases i <;> rfl
  · simp only [hopfQuadric, quadricMap, e]
    fin_cases i
    · exact (map_neg f _).symm
    all_goals rfl
  · change -Octonion.norm (Octonion.map f v) = f (-Octonion.norm v)
    rw [norm_map', map_neg]

lemma map_hopfPt_ne_pole {k : Type u} [Field k] (f : R →+* k) {s : R} {u v : Octonion R}
    (h : Octonion.norm u + Octonion.norm v = 1)
    (hn : (triOf (hopfPt s u v)).2.1.map f = Vec.zero)
    (ho : (off (triOf (hopfPt s u v)).1).map f = Vec.zero) : False := by
  have e : (triOf (hopfPt s u v)).map f =
      triOf (hopfPt (f s) (Octonion.map f u) (Octonion.map f v)) := by rw [map_triOf, map_hopfPt]
  refine hopfPt_ne_pole (s := f s) (u := Octonion.map f u) (v := Octonion.map f v) ?_
    ((congrArg (fun t ↦ t.2.1) e).symm.trans hn) ?_
  · rw [norm_map', norm_map', ← map_add, h, map_one]
  · have e₁ : Biv.map f (triOf (hopfPt s u v)).1 =
        (triOf (hopfPt (f s) (Octonion.map f u) (Octonion.map f v))).1 := congrArg Prod.fst e
    rwa [map_off, e₁] at ho

/-- The coordinates of `(u, v)` in two isotropic subspaces: `b = 0`, `w = 0` for `u`, and `b = 0`,
`v = 0` for `v`. -/
def isoCrd (p : Octonion R × Octonion R) : Fin 8 → R :=
  ![p.2.a, p.2.w 0, p.2.w 1, p.2.w 2, p.1.a, p.1.v 0, p.1.v 1, p.1.v 2]

/-- The dual coordinates. -/
def isoDual (p : Octonion R × Octonion R) : Fin 8 → R :=
  ![p.2.b, -p.2.v 0, -p.2.v 1, -p.2.v 2, p.1.b, -p.1.w 0, -p.1.w 1, -p.1.w 2]

lemma map_isoCrd (f : R →+* T) (p : Octonion R × Octonion R) :
    isoCrd (Octonion.map f p.1, Octonion.map f p.2) = fun i ↦ f (isoCrd p i) := by
  funext i; fin_cases i <;> rfl

lemma map_isoDual (f : R →+* T) (p : Octonion R × Octonion R) :
    isoDual (Octonion.map f p.1, Octonion.map f p.2) = fun i ↦ f (isoDual p i) := by
  funext i
  fin_cases i <;> simp [isoDual]

/-- The pair of octonions with given coordinates. -/
def ofIso (x y : Fin 8 → R) : Octonion R × Octonion R :=
  (⟨x 4, y 4, ![x 5, x 6, x 7], ![-y 5, -y 6, -y 7]⟩,
    ⟨x 0, y 0, ![-y 1, -y 2, -y 3], ![x 1, x 2, x 3]⟩)

lemma isoCrd_dot (p : Octonion R × Octonion R) :
    isoCrd p ⬝ᵥ isoDual p = Octonion.norm p.1 + Octonion.norm p.2 := by
  rw [dotProduct, Fin.sum_univ_eight, Octonion.norm_def, Octonion.norm_def, dotProduct, dotProduct,
    Fin.sum_univ_three, Fin.sum_univ_three]
  change p.2.a * p.2.b + p.2.w 0 * -p.2.v 0 + p.2.w 1 * -p.2.v 1 + p.2.w 2 * -p.2.v 2 +
    p.1.a * p.1.b + p.1.v 0 * -p.1.w 0 + p.1.v 1 * -p.1.w 1 + p.1.v 2 * -p.1.w 2 = _
  ring

lemma isoCrd_ofIso (x y : Fin 8 → R) : isoCrd (ofIso x y) = x := by
  funext i; fin_cases i <;> rfl

lemma isoDual_ofIso (x y : Fin 8 → R) : isoDual (ofIso x y) = y := by
  funext i
  fin_cases i <;> first | rfl | exact neg_neg _

lemma ofIso_isoCrd (p : Octonion R × Octonion R) : ofIso (isoCrd p) (isoDual p) = p := by
  refine Prod.ext (Octonion.ext rfl rfl (funext fun i ↦ ?_) (funext fun i ↦ ?_))
    (Octonion.ext rfl rfl (funext fun i ↦ ?_) (funext fun i ↦ ?_)) <;>
  fin_cases i <;> first | rfl | exact neg_neg _

lemma map_ofIso (f : R →+* T) (x y : Fin 8 → R) :
    ((Octonion.map f (ofIso x y).1, Octonion.map f (ofIso x y).2) : Octonion T × Octonion T) =
      ofIso (fun i ↦ f (x i)) fun i ↦ f (y i) := by
  refine Prod.ext (Octonion.ext rfl rfl (funext fun i ↦ ?_) (funext fun i ↦ ?_))
    (Octonion.ext rfl rfl (funext fun i ↦ ?_) (funext fun i ↦ ?_)) <;>
  fin_cases i <;> simp [ofIso]

/-- The segment from `y` to the vector with the single entry `q` at `i`. -/
def seg {m : ℕ} (i : Fin m) (q t : R) (y : Fin m → R) : Fin m → R :=
  t • y + (Pi.single i ((1 - t) * q) : Fin m → R)

lemma map_seg {m : ℕ} (f : R →+* T) (i : Fin m) (q t : R) (y : Fin m → R) :
    (fun j ↦ f (seg i q t y j)) = seg i (f q) (f t) fun j ↦ f (y j) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [seg]
  · simp [seg, h]

lemma dot_seg {m : ℕ} {i : Fin m} {q : R} {x y : Fin m → R} (hq : q * x i = 1)
    (h : x ⬝ᵥ y = 1) (t : R) : (x ⬝ᵥ seg i q t y : R) = 1 := by
  rw [seg, dotProduct_add, dotProduct_smul, dotProduct_single, h, smul_eq_mul]
  linear_combination (1 - t) * hq

lemma seg_one {m : ℕ} (i : Fin m) (q : R) (y : Fin m → R) : seg i q 1 y = y := by
  funext j
  simp [seg]

lemma seg_zero {m : ℕ} (i : Fin m) (q : R) (y y' : Fin m → R) : seg i q 0 y = seg i q 0 y' := by
  funext j
  simp [seg]

/-- The point of the cell with the parameters `x`, `k`. -/
lemma cell_toPlane (x k : Vec R) (hx : x = x.inK) (hk : k = k.inK) :
    (cellPt ((Biv.zero, x, k) : Tri R)).toPlane =
      (⟨1, 0, 0, 0, 0, -x.x3, -x.x4, -x.x5, -x.x6, 0, 0, 0, 0, 0, 0⟩,
        ⟨0, Vec.form k x, k.x3, k.x4, k.x5, k.x6⟩, Vec.zero) := by
  have x₁ : x.x1 = 0 := congrArg Vec.x1 hx
  have x₂ : x.x2 = 0 := congrArg Vec.x2 hx
  have k₁ : k.x1 = 0 := congrArg Vec.x1 hk
  have k₂ : k.x2 = 0 := congrArg Vec.x2 hk
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext <;>
    simp only [cellPt, Tri.toPlane, Tri.c, ofProj, Biv.comb, Biv.wedge, Biv.unit, cellV₁, cellV₂,
      cellN, Biv.row, Biv.zero, Vec.form, Vec.inK, Vec.smul, Vec.zero, x₁, x₂, k₁, k₂] <;>
    ring

/-- The cell in the Albert algebra. -/
lemma toAlbert_cell (f : Fin 8 → R) (u v : Octonion R) (h : f = isoCrd (u, v)) :
    let y : Tri R := (cellPt (Biv.zero, ⟨0, 0, -f 2, f 1, f 4, f 7⟩,
      ⟨0, 0, f 5, f 6, f 3, -f 0⟩)).toPlane
    toAlbert y.1 y.2.1 y.2.2 = hopfPt 1 u v := by
  subst h
  intro y
  have hy : y = _ := cell_toPlane _ _ rfl rfl
  rw [hy]
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · fin_cases i <;> simp [toAlbert, hopfPt, homPt, norm_scaleU, norm_scaleV]
  · fin_cases i <;> refine Octonion.ext ?_ ?_ (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;>
      first
        | (fin_cases j <;> simp [toAlbert, hopfPt, homPt, scaleU, scaleV, isoCrd, Vec.zero])
        | simp [toAlbert, hopfPt, homPt, scaleU, scaleV, isoCrd, Vec.zero, Vec.form, dotProduct,
            Fin.sum_univ_three, mul_comm, add_comm]

end Algebra

variable (S : Scheme.{u})

/-! ## The quadric `N u + N v = 1` -/

/-- The pairs of octonions. -/
def octP : Pts S where
  obj V := Octonion (Fun V.unop) × Octonion (Fun V.unop)
  map g := TypeCat.ofHom fun p ↦ (Octonion.map (pull g.unop) p.1, Octonion.map (pull g.unop) p.2)
  map_id V := typ_ext fun p : Octonion (Fun V.unop) × Octonion (Fun V.unop) ↦ by
    have h : pull (𝟙 V.unop) = RingHom.id _ := RingHom.ext pull_id
    change (Octonion.map (pull (𝟙 V.unop)) p.1, Octonion.map (pull (𝟙 V.unop)) p.2) = p
    rw [h, oct_map_id, oct_map_id]
  map_comp {U _ _} g h := typ_ext fun p : Octonion (Fun U.unop) × Octonion (Fun U.unop) ↦ by
    have e : pull (h.unop ≫ g.unop) = (pull h.unop).comp (pull g.unop) :=
      RingHom.ext (pull_comp _ _)
    change (Octonion.map (pull (h.unop ≫ g.unop)) p.1, Octonion.map (pull (h.unop ≫ g.unop)) p.2) =
      (Octonion.map (pull h.unop) (Octonion.map (pull g.unop) p.1),
        Octonion.map (pull h.unop) (Octonion.map (pull g.unop) p.2))
    rw [e, oct_map_map, oct_map_map]

/-- The pairs of octonions with `N u + N v = 1`, pointed at `(0, 1)`. -/
def sphPre : (SmFtSite S)ᵒᵖ ⥤ Pointed.{u} where
  obj V := Pointed.of (⟨(0, 1), by simp⟩ :
    {p : Octonion (Fun V.unop) × Octonion (Fun V.unop) //
      Octonion.norm p.1 + Octonion.norm p.2 = 1})
  map g := ⟨fun p ↦ ⟨(octP S).map g p.1, by
      change Octonion.norm (Octonion.map _ _) + Octonion.norm (Octonion.map _ _) = 1
      rw [norm_map', norm_map', ← map_add, p.2, map_one]⟩,
    Subtype.ext (Prod.ext (map_zero (Octonion.map _)) (map_one (Octonion.map _)))⟩
  map_id V := Pointed.Hom.ext (funext fun p ↦ Subtype.ext (Functor.map_id_apply (octP S) V p.1))
  map_comp g h := Pointed.Hom.ext (funext fun p ↦ Subtype.ext
    (Functor.map_comp_apply (octP S) g h p.1))

/-- The presheaf of sets of these pairs. -/
abbrev sphP : Pts S := sphPre S ⋙ CategoryTheory.forget Pointed.{u}

/-- The quadric `N u + N v = 1` in the pairs of octonions. -/
def sphIncl : sphP S ⟶ octP S where
  app _ := TypeCat.ofHom fun p ↦ p.1
  naturality _ _ _ := rfl

variable {S} in
/-- The first octonion. -/
abbrev su {V : (SmFtSite S)ᵒᵖ} (p : (sphP S).obj V) : Octonion (Fun V.unop) := p.1.1

variable {S} in
/-- The second octonion. -/
abbrev sv {V : (SmFtSite S)ᵒᵖ} (p : (sphP S).obj V) : Octonion (Fun V.unop) := p.1.2

variable {S} in
lemma s_eq {V : (SmFtSite S)ᵒᵖ} (p : (sphP S).obj V) :
    Octonion.norm (su p) + Octonion.norm (sv p) = 1 := p.2

/-! ## The Hopf map and the homotopy -/

/-- *The octonionic Hopf map*, the Hopf construction on the product of the split octonions:
`(u, v) ↦ (conj (u v), -N v)`, pointed. -/
def hopfPre : sphPre S ⟶ quadricPre S 4 where
  app V := ⟨fun p : (sphP S).obj V ↦ hopfQuadric (su p) (sv p) (s_eq p),
    hopfQuadric_base (R := Fun V.unop) _⟩
  naturality _ _ g := Pointed.Hom.ext (funext fun p : (sphP S).obj _ ↦
    map_hopfQuadric (pull g.unop) (su p) (sv p) (s_eq p) (s_eq ((sphP S).map g p)))

/-- The Hopf map, on presheaves of sets. -/
def hopf : sphP S ⟶ Qp S 3 := Functor.whiskerRight (hopfPre S) (CategoryTheory.forget Pointed.{u})

/-- The projection of the quadric `N u + N v = 1` to `𝔸⁸ ∖ 0`: the coordinates of `u` in the
isotropic subspace `b = 0`, `w = 0` and of `v` in the isotropic subspace `b = 0`, `v = 0`. -/
def octToAff : octP S ⟶ aff8 S where
  app V := TypeCat.ofHom fun p : Octonion (Fun V.unop) × Octonion (Fun V.unop) ↦
    isoCrd p
  naturality _ _ g := typ_ext fun p ↦ funext fun i ↦ by fin_cases i <;> rfl

/-- The homotopy, as a map to the plane. -/
def hopfHomotopyPlane : timesLine (sphP S) ⟶ planeP S where
  app _ := TypeCat.ofHom fun a ↦
    ⟨triOf (hopfPt a.2 (su a.1) (sv a.1)), isPlane_triOf (isRankOne_hopfPt a.2 (s_eq a.1))⟩
  naturality _ _ g := typ_ext fun a ↦ Subtype.ext
    ((congrArg triOf (map_hopfPt (pull g.unop) a.2 _ _).symm).trans
      (map_triOf (pull g.unop) _).symm)

variable {S} in
lemma hopfHomotopyPlane_mem {V : (SmFtSite S)ᵒᵖ} (a : (timesLine (sphP S)).obj V) :
    (polePart S).mem V ((hopfHomotopyPlane S).app V a) :=
  (polePart_mem_iff _).2 fun x ⟨h₁, h₂⟩ ↦
    map_hopfPt_ne_pole (valAt (V := V.unop) x) (s_eq a.1) h₁ h₂

variable {S} in
lemma nz_isoCrd {V : (SmFtSite S)ᵒᵖ} (p : (sphP S).obj V) :
    Nz (V := V.unop) (n := 7) (isoCrd p.1) := by
  refine nz_iff.2 fun x ↦ ?_
  by_contra h
  push Not at h
  have h' (i) : valAt (V := V.unop) x (isoCrd p.1 i) = 0 := by
    by_contra k
    exact h i ((mem_basicOpen_iff_valAt _ _).2 k)
  have e := congrArg (valAt (V := V.unop) x) ((isoCrd_dot p.1).trans p.2)
  rw [map_one] at e
  refine one_ne_zero (e.symm.trans ((map_sum (valAt x) _ _).trans
    (Finset.sum_eq_zero fun i _ ↦ ?_)))
  rw [map_mul, h' i, zero_mul]

/-- The projection to `𝔸⁸ ∖ 0`, pointed. -/
def sphToAffPre : sphPre S ⟶ nz S 7 where
  app V := ⟨fun p : (sphP S).obj V ↦ ⟨isoCrd p.1, nz_isoCrd p⟩, Subtype.ext (by
    funext i
    fin_cases i <;> rfl)⟩
  naturality _ _ g := Pointed.Hom.ext (funext fun p : (sphP S).obj _ ↦ Subtype.ext
    (map_isoCrd (pull g.unop) p.1))

/-- The projection to `𝔸⁸ ∖ 0`, on presheaves of sets. -/
def sphToAff : sphP S ⟶ nz S 7 ⋙ CategoryTheory.forget Pointed.{u} :=
  Functor.whiskerRight (sphToAffPre S) (CategoryTheory.forget Pointed.{u})

/-- *The homotopy* `(u, v), s ↦ [s : u' + (1 - s²) u'' : v' + (1 - s²) v'']`, where `u'`, `v'` are
the coordinates of `octToAff` and `u''`, `v''` the others. It avoids the pole. -/
def hopfHomotopy : timesLine (sphP S) ⟶ (polePart S).pts :=
  Part.lift (hopfHomotopyPlane S) (polePart S) fun _ a ↦ hopfHomotopyPlane_mem a


/-- At `s = 1` the homotopy is the attaching map of the cell. -/
lemma atInt_one_hopfHomotopy : atInt (sphP S) 1 ≫ hopfHomotopy S = sphToAff S ≫ attach S := by
  refine NatTrans.ext (funext fun V ↦ typ_ext fun p ↦ Subtype.ext (Subtype.ext (tri_ext ?_)))
  refine (toAlbert_triOf _).trans (Eq.trans ?_ (toAlbert_cell (R := Fun V.unop) _ (su p) (sv p)
    rfl).symm)
  change hopfPt ((1 : ℤ) : Fun V.unop) (su p) (sv p) = _
  rw [Int.cast_one]

/-- At `s = 0` the homotopy is the Hopf map. -/
lemma atInt_zero_hopfHomotopy : atInt (sphP S) 0 ≫ hopfHomotopy S = hopf S ≫ quadricToPole S := by
  refine NatTrans.ext (funext fun V ↦ typ_ext fun p ↦ Subtype.ext (Subtype.ext (tri_ext ?_)))
  refine (toAlbert_triOf _).trans (Eq.trans ?_ (toAlbert_lineOfQuadric _).symm)
  change hopfPt ((0 : ℤ) : Fun V.unop) (su p) (sv p) = _
  rw [Int.cast_zero, hopfPt, mul_zero, sub_zero, scaleU_one, scaleV_one]
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · fin_cases i
    · exact mul_zero _
    · exact (neg_neg _).symm
    · change Octonion.norm (su p) = 1 + -Octonion.norm (sv p)
      linear_combination s_eq p
  · fin_cases i
    · refine Octonion.ext rfl (neg_neg _).symm (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;>
        fin_cases j <;> rfl
    · exact zero_smul _ _
    · exact zero_smul _ _

/-- *The attaching map of the cell is the Hopf map*, up to a homotopy along the affine line. -/
theorem hopf_homotopy : atInt (sphP S) 1 ≫ hopfHomotopy S = sphToAff S ≫ attach S ∧
    atInt (sphP S) 0 ≫ hopfHomotopy S = hopf S ≫ quadricToPole S :=
  ⟨atInt_one_hopfHomotopy S, atInt_zero_hopfHomotopy S⟩

/-! ## The source is a sphere -/

theorem isA1Equiv_sphToAff : IsA1Equiv (dis.map (sphToAff S)) := by
  refine isA1Equiv_of_local (nisnevichLocal S) (sphToAff S)
    ((List.finRange 8).map (crdFun S 7)) (fun V x a ↦ ?_) fun a ha P hP ↦ ?_
  · obtain ⟨i, hi⟩ := nz_iff.1 x.2 a
    exact ⟨_, List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩, hi⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    have hd {V : (SmFtSite S)ᵒᵖ} {x y : Fin 8 → Fun V.unop} (h : x ⬝ᵥ y = 1) :
        Octonion.norm (ofIso x y).1 + Octonion.norm (ofIso x y).2 = 1 := by
      rw [← isoCrd_dot, isoCrd_ofIso, isoDual_ofIso, h]
    have hm {V : (SmFtSite S)ᵒᵖ} (x : P.pts.obj V) {y : Fin 8 → Fun V.unop}
        (h : crd x.1 ⬝ᵥ y = 1) :
        (P.comap (sphToAff S)).mem V (⟨ofIso (crd x.1) y, hd h⟩ : (sphP S).obj V) := by
      have e : (sphToAff S).app V (⟨ofIso (crd x.1) y, hd h⟩ : (sphP S).obj V) = x.1 :=
        Subtype.ext (isoCrd_ofIso _ _)
      change P.mem V _
      rw [e]
      exact x.2
    have hu {V : (SmFtSite S)ᵒᵖ} (x : P.pts.obj V) : IsUnit (crd x.1 i) := hP V _ x.2
    have hq {V : (SmFtSite S)ᵒᵖ} (x : P.pts.obj V) :
        Ring.inverse (crd x.1 i) * crd x.1 i = 1 := Ring.inverse_mul_cancel _ (hu x)
    have h0 {V : (SmFtSite S)ᵒᵖ} (x : P.pts.obj V) :
        crd x.1 ⬝ᵥ seg i (Ring.inverse (crd x.1 i)) 0 0 = 1 := by
      rw [seg, zero_smul, zero_add, dotProduct_single, sub_zero, one_mul, mul_comm, hq]
    let r : (P.comap (sphToAff S)).pts ⟶ P.pts := Part.restr (sphToAff S) P
    have hn {V W : (SmFtSite S)ᵒᵖ} (g : V ⟶ W) (x : P.pts.obj V) (t : Fun V.unop)
        (y : Fin 8 → Fun V.unop) :
        ofIso (crd (P.pts.map g x).1) (seg i (Ring.inverse (crd (P.pts.map g x).1 i))
          (pull g.unop t) fun j ↦ pull g.unop (y j)) =
        (octP S).map g (ofIso (crd x.1) (seg i (Ring.inverse (crd x.1 i)) t y)) := by
      refine Eq.trans ?_ (map_ofIso (pull g.unop) _ _).symm
      rw [map_seg, map_ringInverse (pull g.unop) (hu x)]
      rfl
    let s : P.pts ⟶ (P.comap (sphToAff S)).pts :=
      { app := fun V ↦ TypeCat.ofHom fun x ↦ ⟨⟨ofIso (crd x.1) _, hd (h0 x)⟩, hm x (h0 x)⟩
        naturality := fun V W g ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext (by
          refine Eq.trans ?_ (hn g x 0 0)
          have e : (fun j ↦ pull g.unop ((0 : Fin 8 → Fun V.unop) j)) = 0 :=
            funext fun _ ↦ map_zero _
          rw [e, map_zero]
          rfl)) }
    have hK {V : (SmFtSite S)ᵒᵖ} (p : (P.comap (sphToAff S)).pts.obj V) :
        crd (r.app V p).1 ⬝ᵥ isoDual p.1.1 = 1 := (isoCrd_dot p.1.1).trans p.1.2
    let K : timesLine (P.comap (sphToAff S)).pts ⟶ (P.comap (sphToAff S)).pts :=
      { app := fun V ↦ TypeCat.ofHom fun a ↦
          ⟨⟨ofIso (crd (r.app V a.1).1) _, hd (dot_seg (hq (r.app V a.1)) (hK a.1) a.2)⟩,
            hm (r.app V a.1) (dot_seg (hq (r.app V a.1)) (hK a.1) a.2)⟩
        naturality := fun V W g ↦ typ_ext fun a ↦ Subtype.ext (Subtype.ext (by
          refine Eq.trans ?_ (hn g (r.app V a.1) a.2 (isoDual a.1.1.1))
          have e : isoDual ((octP S).map g a.1.1.1) = fun j ↦ pull g.unop (isoDual a.1.1.1 j) :=
            map_isoDual (pull g.unop) a.1.1.1
          have er : r.app W (((P.comap (sphToAff S)).pts).map g a.1) = P.pts.map g (r.app V a.1) :=
            NatTrans.naturality_apply r g a.1
          rw [← e]
          exact congrArg (fun x : P.pts.obj W ↦ ofIso (crd x.1) (seg i (Ring.inverse (crd x.1 i))
            (pull g.unop a.2) (isoDual ((octP S).map g a.1.1.1)))) er)) }
    refine (isA1Equiv_of_lineRetract s r ?_ K ?_ ?_).2
    · exact NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext
        (isoCrd_ofIso _ _)))
    · refine NatTrans.ext (funext fun V ↦ typ_ext fun p ↦ Subtype.ext (Subtype.ext ?_))
      change ofIso _ (seg i _ ((0 : ℤ) : Fun V.unop) _) = ofIso _ (seg i _ 0 0)
      rw [Int.cast_zero]
      exact congrArg (ofIso _) (seg_zero i _ _ _)
    · refine NatTrans.ext (funext fun V ↦ typ_ext fun p ↦ Subtype.ext (Subtype.ext ?_))
      change ofIso _ (seg i _ ((1 : ℤ) : Fun V.unop) _) = p.1.1
      rw [Int.cast_one, seg_one]
      exact ofIso_isoCrd p.1.1

/-- *The quadric `N u + N v = 1` is the motivic sphere `S^{15,8}`*, pointed at `(0, 1)`. -/
theorem ptA1Iso_sph : PtA1Iso (sphPre S ⋙ discretePointedSSet) (motSphereFt S 7 8) :=
  (PtA1Iso.of_equiv (Functor.whiskerRight (sphToAffPre S) discretePointedSSet)
    (isA1Equiv_sphToAff S)).trans (ptA1Iso_punctured S 7)

/-! ## The cofibre of the Hopf map -/

/-- The space `𝔸¹⁶` of the pairs of octonions is contractible. -/
theorem a1Contr_octP : A1Contr (octP S) := by
  let s : ptP S ⟶ octP S :=
    { app := fun V ↦ TypeCat.ofHom fun _ ↦ (0 : Octonion (Fun V.unop) × Octonion (Fun V.unop))
      naturality := fun _ _ g ↦ typ_ext fun _ ↦
        Prod.ext (map_zero (Octonion.map (pull g.unop))).symm
          (map_zero (Octonion.map (pull g.unop))).symm }
  let K : timesLine (octP S) ⟶ octP S :=
    { app := fun V ↦ TypeCat.ofHom fun a ↦
        ((a.2 • a.1.1, a.2 • a.1.2) : Octonion (Fun V.unop) × Octonion (Fun V.unop))
      naturality := fun _ _ g ↦ typ_ext fun a ↦
        Prod.ext (Octonion.map_smul (pull g.unop) a.2 a.1.1).symm
          (Octonion.map_smul (pull g.unop) a.2 a.1.2).symm }
  refine (isA1Equiv_of_lineRetract s (toPtP (octP S)) rfl K ?_ ?_).2
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun a ↦ ?_)
    change ((((0 : ℤ) : Fun V.unop) • a.1, ((0 : ℤ) : Fun V.unop) • a.2) :
      Octonion (Fun V.unop) × Octonion (Fun V.unop)) = 0
    rw [Int.cast_zero, zero_smul, zero_smul]
    rfl
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun a ↦ ?_)
    change ((((1 : ℤ) : Fun V.unop) • a.1, ((1 : ℤ) : Fun V.unop) • a.2) :
      Octonion (Fun V.unop) × Octonion (Fun V.unop)) = _
    rw [Int.cast_one, one_smul, one_smul]
    rfl

/-- *The homotopy cofibre of the Hopf map*: the pushout of `𝔸¹⁶ ⟵ {N u + N v = 1} ⟶ Q₈`. The first
map is injective and `𝔸¹⁶` is contractible (`a1Contr_octP`). -/
def hopfCofibre : Pts S := pushout (sphIncl S) (hopf S)

lemma sphIncl_injective (V) : Function.Injective ((sphIncl S).app V) := fun _ _ h ↦ Subtype.ext h

/-- The pushouts of `𝔸¹⁶ ⟵ {N u + N v = 1} ⟶ Y` along homotopic maps are equivalent. -/
lemma a1Iso_pushout_atInt {Y : Pts S} (H : timesLine (sphP S) ⟶ Y) (a : ℤ) {q : sphP S ⟶ Y}
    (h : atInt (sphP S) a ≫ H = q) :
    A1Iso (dis.obj (pushout (sphIncl S) q)) (dis.obj (pushout (timesLineMap (sphIncl S)) H)) := by
  subst h
  exact .of_equiv _ (isA1Equiv_pushoutMap (sphIncl_injective S)
    (fun V _ _ h ↦ Prod.ext (sphIncl_injective S V (congrArg (fun t ↦ t.1) h))
      (congrArg (fun t ↦ t.2) h))
    (isA1Equiv_atInt (sphP S) a) (isA1Equiv_atInt (octP S) a) (c := 𝟙 Y)
    (isA1Equiv_of_isIso (dis.map (𝟙 Y))) rfl (Category.comp_id _))

/-- *The split octonionic plane is the homotopy cofibre of the octonionic Hopf map*, over every
scheme `S`, by a zigzag of A¹-equivalences. -/
theorem octonionicPlane_hopf :
    A1Iso (dis.obj (hopfCofibre S)) ((MotSpaceFtOn.forget S).obj (op2Space S)) := by
  -- the line in the complement of the pole
  have h₁ : A1Iso (dis.obj (hopfCofibre S))
      (dis.obj (pushout (sphIncl S) (hopf S ≫ quadricToPole S))) :=
    .of_equiv _ (isA1Equiv_pushoutMap (sphIncl_injective S) (sphIncl_injective S)
      (a := 𝟙 _) (b := 𝟙 _) (isA1Equiv_of_isIso (dis.map (𝟙 _)))
      (isA1Equiv_of_isIso (dis.map (𝟙 _))) (isA1Equiv_quadricToPole S)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.id_comp _).symm)
  -- the homotopy
  have h₂ := a1Iso_pushout_atInt S (hopfHomotopy S) 0 (atInt_zero_hopfHomotopy S)
  have h₃ := a1Iso_pushout_atInt S (hopfHomotopy S) 1 (atInt_one_hopfHomotopy S)
  -- the projection to `𝔸⁸`
  have hb : IsA1Equiv (dis.map (octToAff S)) := by
    have e : octToAff S ≫ toPtP (aff8 S) = toPtP (octP S) := rfl
    refine .of_postcomp (a1Contr_aff8 S) ?_
    rw [← Functor.map_comp, e]
    exact a1Contr_octP S
  have h₄ : A1Iso (dis.obj (pushout (sphIncl S) (sphToAff S ≫ attach S)))
      (dis.obj (pushout (puncturedIncl S) (attach S))) :=
    .of_equiv _ (isA1Equiv_pushoutMap (sphIncl_injective S) (fun _ _ _ h ↦ Subtype.ext h)
      (isA1Equiv_sphToAff S) hb (c := 𝟙 _) (isA1Equiv_of_isIso (dis.map (𝟙 _))) rfl
      (Category.comp_id _))
  exact h₁.trans (h₂.trans (h₃.symm.trans (h₄.trans
    ((A1Iso.of_equiv _ (isA1Equiv_plane S)).trans (.of_equiv _
      (isA1Equiv_of_isIso (planeIsoOP2 S).hom))))))

/-- *Over an affine base* `Spec k`, for every commutative ring `k`, the smooth affine scheme
`OP2.plane k` of the rank-one elements of trace one in the split Albert algebra is the homotopy
cofibre of the octonionic Hopf map. -/
theorem octonionicPlane_hopf_scheme (k : Type u) [CommRing k] :
    A1Iso (dis.obj (hopfCofibre (specBase k))) ((rep (specBase k)).obj (OP2.plane k)) :=
  (octonionicPlane_hopf (specBase k)).trans
    (.of_equiv _ (isA1Equiv_of_isIso (OP2.planeIso k).inv))

end AtlasOfSpheres.OP2.Symplectic

end
