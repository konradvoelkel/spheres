import AtlasOfSpheres.Theory.Motivic.QuaternionicHopf
import AtlasOfSpheres.Theory.Motivic.OctonionUnitSphere
import AtlasOfSpheres.Theory.Motivic.HopfConstruction
import AtlasOfSpheres.Theory.Motivic.OctonionDoubling

/-!
# The quaternionic plane is the cofibre of the Hopf construction on `SL₂`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The split quaternions of norm one are the matrices of determinant one, the group `SL₂`.

Main results, over every scheme `S`:

* `ptA1Iso_sl₂`: the presheaf `sl₂Pre S` of this group is the motivic sphere `S^{3,2}`, by a zigzag
  of pointed A¹-equivalences.
* `hopfConstruction_iso_hopf₄`: the Hopf construction on the product `SL₂ × SL₂ ⟶ SL₂` and the
  explicit map `hopf₄ S`, `(u, v) ↦ (u v, -det v)`, are joined by a zigzag of commutative squares of
  pointed maps in which the maps between the sources and between the targets are A¹-equivalences.
* `quaternionicPlane_hopfConstruction`: the quaternionic projective plane is the homotopy cofibre of
  this Hopf construction.

D. Dugger and D. Isaksen, *Motivic Hopf elements and relations* (arXiv:1307.6596), define the second
Hopf map `ν` in `π_{3,2}` as the class of the Hopf construction on the product of the split
quaternions of norm one (Definition 4.7). Their split quaternions, the Cayley–Dickson double of
`R × R`, are the matrices of size two: `quatEquiv`, with `quatEquiv_star` and `det_quatEquiv`.

## The proof

It is the one of `OctonionicHopfElement.lean`, with `𝔸² ∖ 0` in place of `𝔸⁴ ∖ 0`. The product of
matrices is associative, so the path from `(u, 0)` to `(0, v)` is `(u P, v Q)`, where `P` and `Q`
are the diagonal matrices of `OctonionUnitSphere.lean`.

## What is not proved

The statements are about maps of pointed spaces. There is no stable homotopy category here, so no
statement about a class in `π_{3,2}`, and no orientation is compared, and the join
is not compared with `S¹ ∧ X ∧ Y`. The equivalence with the plane is not pointed.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh TauCeti Matrix

noncomputable section

namespace AtlasOfSpheres.OP2

/-! ## The split quaternions as a double -/

section Double

variable (R : Type*) [CommRing R]

/-- *The split quaternions as the Cayley–Dickson double of `R × R`*: `(a, b)` goes to `a + b i`,
where `R × R` is the diagonal and `i` has the rows `(0, 1)`, `(-1, 0)`. -/
def quatEquiv : CayleyDickson (SwapProd R) ≃+* Matrix (Fin 2) (Fin 2) R where
  toFun x := !![x.fst.1, x.snd.1; -x.snd.2, x.fst.2]
  invFun z := ⟨(z 0 0, z 1 1), (z 0 1, -z 1 0)⟩
  left_inv x := by
    ext <;> refine Prod.ext ?_ ?_ <;> simp
  right_inv z := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

variable {R}

/-- The involution of the double is the adjugate. -/
theorem quatEquiv_star (x : CayleyDickson (SwapProd R)) :
    quatEquiv R (star x) = (quatEquiv R x).adjugate := by
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatEquiv]

/-- The determinant is the split form `a₁ a₂ + b₁ b₂` of the double. -/
theorem det_quatEquiv (x : CayleyDickson (SwapProd R)) :
    (quatEquiv R x).det = x.fst.1 * x.fst.2 + x.snd.1 * x.snd.2 := by
  simp [quatEquiv, Matrix.det_fin_two]

end Double

namespace Symplectic

open Punctured QuadricSphere

/-! ## Algebra -/

section Algebra

variable {R T : Type u} [CommRing R] [CommRing T]

/-- The second column of a matrix, from below. -/
def colCrd (c : Quat R) : Fin 2 → R := ![c 1 1, c 0 1]

/-- The dual coordinates. -/
def colDual (c : Quat R) : Fin 2 → R := ![c 0 0, -c 1 0]

/-- The matrix with given coordinates. -/
def ofCol (x y : Fin 2 → R) : Quat R := !![y 0, x 1; -y 1, x 0]

lemma colCrd_dot (c : Quat R) : colCrd c ⬝ᵥ colDual c = c.det := by
  rw [dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  change c 1 1 * c 0 0 + c 0 1 * -c 1 0 = _
  ring

lemma colCrd_ofCol (x y : Fin 2 → R) : colCrd (ofCol x y) = x := by
  funext i
  fin_cases i <;> rfl

lemma colDual_ofCol (x y : Fin 2 → R) : colDual (ofCol x y) = y := by
  funext i
  fin_cases i <;> first | rfl | exact neg_neg _

lemma det_ofCol (x y : Fin 2 → R) : (ofCol x y).det = x ⬝ᵥ y := by
  rw [← colCrd_dot, colCrd_ofCol, colDual_ofCol]

lemma col_ext {c d : Quat R} (h : colCrd c = colCrd d) (h' : colDual c = colDual d) : c = d := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  exacts [congrFun h' 0, congrFun h 1, neg_injective (congrFun h' 1), congrFun h 0]

lemma map_colCrd (f : R →+* T) (c : Quat R) : colCrd (c.map f) = fun i ↦ f (colCrd c i) := by
  funext i
  fin_cases i <;> rfl

lemma map_colDual (f : R →+* T) (c : Quat R) : colDual (c.map f) = fun i ↦ f (colDual c i) := by
  funext i
  fin_cases i <;> simp [colDual]

lemma colCrd_one : colCrd (1 : Quat R) = Pi.single 0 1 := by
  funext i
  fin_cases i <;> simp [colCrd]

lemma map_diag₂ (f : R →+* T) (p q : R) :
    (diagonal ![p, q] : Quat R).map f = diagonal ![f p, f q] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma det_diag₂ (p q : R) : (diagonal ![p, q] : Quat R).det = p * q := by
  simp [Matrix.det_diagonal]

lemma diag₂_scalar (p : R) : (diagonal ![p, p] : Quat R) = p • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Right multiplication with a diagonal matrix scales the second column. -/
lemma colCrd_mul_diag (c : Quat R) (p q : R) :
    colCrd (c * diagonal ![p, q]) = q • colCrd c := by
  funext i
  fin_cases i <;> simp [colCrd, mul_comm]

/-- The matrix `P`. -/
def matP (s : R × R × R) : Quat R := diagonal ![sP₁ s, sP₂ s]

/-- The matrix `Q`. -/
def matQ (s : R × R × R) : Quat R := diagonal ![sQ₁ s, sQ₂ s]

lemma map_matP (f : R →+* T) (s : R × R × R) : (matP s).map f = matP (sMap f s) := by
  rw [matP, map_diag₂, map_sP₁, map_sP₂, matP]

lemma map_matQ (f : R →+* T) (s : R × R × R) : (matQ s).map f = matQ (sMap f s) := by
  rw [matQ, map_diag₂, map_sQ₁, map_sQ₂, matQ]

/-- The point of the quadric `det u + det v = 1` with the parameters `u`, `v`, `s`. -/
def joinPt₄ (u v : Quat R) (s : R × R × R) : Quat R × Quat R := (u * matP s, v * matQ s)

lemma det_join {u v : Quat R} (hu : u.det = 1) (hv : v.det = 1) (s : R × R × R) :
    (joinPt₄ u v s).1.det + (joinPt₄ u v s).2.det = 1 := by
  rw [joinPt₄, Matrix.det_mul, Matrix.det_mul, hu, hv, matP, matQ, det_diag₂, det_diag₂]
  linear_combination s_det s

lemma map_joinPt₄ (f : R →+* T) (u v : Quat R) (s : R × R × R) :
    ((joinPt₄ u v s).1.map f, (joinPt₄ u v s).2.map f) =
      joinPt₄ (u.map f) (v.map f) (sMap f s) := by
  refine Prod.ext ?_ ?_
  · exact (map_mul₂ f _ _).trans (congrArg (_ * ·) (map_matP f s))
  · exact (map_mul₂ f _ _).trans (congrArg (_ * ·) (map_matQ f s))

lemma joinPt₄_zero (u v : Quat R) : joinPt₄ u v (0, 0, 0) = (u, 0) := by
  refine Prod.ext ?_ ?_
  · simp [joinPt₄, matP, sP₁, sP₂, diag₂_scalar]
  · simp [joinPt₄, matQ, sQ₁, sQ₂, diag₂_scalar]

lemma joinPt₄_one (u v : Quat R) : joinPt₄ u v (1, 1, 1) = (0, v) := by
  refine Prod.ext ?_ ?_
  · simp [joinPt₄, matP, sP₁, sP₂, diag₂_scalar]
  · simp [joinPt₄, matQ, sQ₁, sQ₂, diag₂_scalar]

lemma det_susp {w : Quat R} (hw : w.det = 1) (s : R × R × R) :
    (w * (matP s * matQ s)).det = - -(sQ₁ s * sQ₂ s) * (1 + -(sQ₁ s * sQ₂ s)) := by
  rw [Matrix.det_mul, Matrix.det_mul, hw, matP, matQ, det_diag₂, det_diag₂]
  linear_combination (sQ₁ s * sQ₂ s) * s_det s

/-- The point of `Q₄` with the parameters `w`, `s`. -/
def suspPt₄ (w : Quat R) (hw : w.det = 1) (s : R × R × R) : Quadric R 2 :=
  quadOf₄ (w * (matP s * matQ s)) (-(sQ₁ s * sQ₂ s)) (det_susp hw s)

lemma map_suspPt₄ (f : R →+* T) (w : Quat R) (hw : w.det = 1) (hw' : (w.map f).det = 1)
    (s : R × R × R) : quadricMap f (suspPt₄ w hw s) = suspPt₄ (w.map f) hw' (sMap f s) := by
  have e : (w * (matP s * matQ s)).map f = w.map f * (matP (sMap f s) * matQ (sMap f s)) := by
    rw [map_mul₂, map_mul₂, map_matP, map_matQ]
  have e' : f (-(sQ₁ s * sQ₂ s)) = -(sQ₁ (sMap f s) * sQ₂ (sMap f s)) := by
    rw [map_neg, map_mul, map_sQ₁, map_sQ₂]
  refine (map_quadOf₄ f _ _ _ ?_).trans (quadOf₄_congr e e' _ _)
  rw [e, e']
  exact det_susp hw' _

/-- *The Hopf map on the diagonal.* -/
theorem hopfQuadric₄_joinPt {u v : Quat R} (hu : u.det = 1) (hv : v.det = 1)
    (huv : (u * v).det = 1) (t : R) :
    hopfQuadric₄ (joinPt₄ u v (t, t, t)).1 (joinPt₄ u v (t, t, t)).2 (det_join hu hv _) =
      suspPt₄ (u * v) huv (t, t, t) := by
  have hP : matP (t, t, t) = (1 - t * t) • (1 : Quat R) := diag₂_scalar _
  refine quadOf₄_congr ?_ (congrArg Neg.neg ?_) _ _
  · change (u * matP _) * (v * matQ _) = (u * v) * (matP _ * matQ _)
    rw [hP, mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc, one_mul, mul_smul_comm,
      mul_assoc]
  · change (v * matQ _).det = _
    rw [Matrix.det_mul, hv, matQ, det_diag₂, one_mul]

/-- The first coordinates of `suspPt₄`. -/
lemma suspPt₄_x (w : Quat R) (hw : w.det = 1) (s : R × R × R) :
    (suspPt₄ w hw s).1.1 = (sP₂ s * sQ₂ s) • colCrd w := by
  change colCrd (w * (matP s * matQ s)) = _
  rw [matP, matQ, ← mul_assoc, colCrd_mul_diag, colCrd_mul_diag, smul_smul, mul_comm]

lemma suspPt₄_zero (w : Quat R) (hw : w.det = 1) :
    suspPt₄ w hw (0, 0, 0) = ⟨(0, 0, 0), by simp⟩ := by
  have e : w * (matP (0, 0, 0) * matQ (0, 0, 0)) = 0 := by
    simp [matQ, sQ₁, sQ₂, diag₂_scalar]
  refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_))
  · simp only [suspPt₄, quadOf₄, e]
    fin_cases i <;> simp
  · simp only [suspPt₄, quadOf₄, e]
    fin_cases i <;> simp
  · simp [suspPt₄, quadOf₄, sQ₁, sQ₂]

lemma suspPt₄_one (w : Quat R) (hw : w.det = 1) :
    suspPt₄ w hw (1, 1, 1) = quadricPoint R 2 := by
  have e : w * (matP (1, 1, 1) * matQ (1, 1, 1)) = 0 := by
    simp [matP, sP₁, sP₂, diag₂_scalar]
  refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_))
  · simp only [suspPt₄, quadOf₄, e]
    fin_cases i <;> simp [quadricPoint]
  · simp only [suspPt₄, quadOf₄, e]
    fin_cases i <;> simp [quadricPoint]
  · simp [suspPt₄, quadOf₄, sQ₁, sQ₂, quadricPoint]

/-- All four coordinates. -/
def allCrd₂ (c : Quat R) : Fin (2 + 2) → R := ![c 0 0, c 0 1, c 1 0, c 1 1]

/-- The matrix with given coordinates. -/
def ofAll₂ (z : Fin (2 + 2) → R) : Quat R := !![z 0, z 1; z 2, z 3]

omit [CommRing R] in
lemma allCrd₂_ofAll (z : Fin (2 + 2) → R) : allCrd₂ (ofAll₂ z) = z := by
  funext i
  fin_cases i <;> rfl

omit [CommRing R] in
lemma ofAll₂_allCrd (c : Quat R) : ofAll₂ (allCrd₂ c) = c := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma map_allCrd₂ (f : R →+* T) (c : Quat R) :
    allCrd₂ (c.map f) = fun i ↦ f (allCrd₂ c i) := by
  funext i
  fin_cases i <;> rfl

lemma map_ofAll₂ (f : R →+* T) (z : Fin (2 + 2) → R) :
    (ofAll₂ z).map f = ofAll₂ fun i ↦ f (z i) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end Algebra

/-! ## The sphere `SL₂` -/

variable (S : Scheme.{u})

/-- *The group `SL₂`*, the split quaternions of norm one, pointed at `1`. -/
def sl₂Pre : (SmFtSite S)ᵒᵖ ⥤ Pointed.{u} where
  obj V := Pointed.of (1 : SpecialLinearGroup (Fin 2) (Fun V.unop))
  map g := ⟨SpecialLinearGroup.map (pull g.unop), map_one _⟩
  map_id V := Pointed.Hom.ext (funext fun _ ↦ Subtype.ext
    (Matrix.ext fun _ _ ↦ pull_id (U := V.unop) _))
  map_comp g h := Pointed.Hom.ext (funext fun _ ↦ Subtype.ext
    (Matrix.ext fun _ _ ↦ pull_comp h.unop g.unop _))

/-- The presheaf of sets of `SL₂`. -/
abbrev sl₂P : Pts S := sl₂Pre S ⋙ CategoryTheory.forget Pointed.{u}

variable {S} in
/-- The matrix. -/
abbrev um {V : (SmFtSite S)ᵒᵖ} (c : (sl₂P S).obj V) : Quat (Fun V.unop) := c.1

variable {S} in
/-- Its determinant is one. -/
lemma um_det {V : (SmFtSite S)ᵒᵖ} (c : (sl₂P S).obj V) : (um c).det = 1 := c.2

/-- The projection of `SL₂` to `𝔸² ∖ 0`, pointed: the second column. -/
def sl₂ToAffPre : sl₂Pre S ⟶ nz S 1 where
  app V := ⟨fun c : (sl₂P S).obj V ↦ ⟨colCrd (um c),
    nz_of_dot ((colCrd_dot (um c)).trans (um_det c))⟩, Subtype.ext colCrd_one⟩
  naturality _ _ g := Pointed.Hom.ext (funext fun c : (sl₂P S).obj _ ↦ Subtype.ext
    (map_colCrd (pull g.unop) (um c)))

/-- The projection of `SL₂` to `𝔸² ∖ 0`. -/
abbrev sl₂ToAff : sl₂P S ⟶ nz S 1 ⋙ CategoryTheory.forget Pointed.{u} :=
  Functor.whiskerRight (sl₂ToAffPre S) (CategoryTheory.forget Pointed.{u})

theorem isA1Equiv_sl₂ToAff : IsA1Equiv (dis.map (sl₂ToAff S)) := by
  refine isA1Equiv_of_pairing (m := 0) (sl₂ToAff S) (𝟙 _) (fun V c ↦ colDual (um c))
    (fun _ _ ↦ Fin.elim0) (fun _ _ _ ↦ 1) (fun k c ↦ map_colDual (pull k.unop) (um c))
    (fun _ _ ↦ funext fun i ↦ i.elim0) (fun k _ _ ↦ (map_one (pull k.unop)).symm)
    (fun V c ↦ (colCrd_dot (um c)).trans (um_det c)) (fun V c d h h' _ ↦ ?_) fun V b y _ h ↦ ?_
  · exact Subtype.ext (col_ext (congrArg Subtype.val h) h')
  · exact ⟨⟨ofCol (crd b) y, (det_ofCol _ _).trans h⟩, Subtype.ext (colCrd_ofCol _ _),
      colDual_ofCol _ _, funext fun i ↦ i.elim0⟩

/-- *The group `SL₂` is the motivic sphere* `S^{3,2}`. -/
theorem ptA1Iso_sl₂ : PtA1Iso (sl₂Pre S ⋙ discretePointedSSet) (motSphereFt S 1 2) :=
  (PtA1Iso.of_equiv (Functor.whiskerRight (sl₂ToAffPre S) discretePointedSSet)
    (isA1Equiv_sl₂ToAff S)).trans (ptA1Iso_punctured S 1)

/-- *The product of `SL₂`*. -/
def sl₂Mul : prodP (sl₂P S) (sl₂P S) ⟶ sl₂P S where
  app V := TypeCat.ofHom fun p ↦
    let u : SpecialLinearGroup (Fin 2) (Fun V.unop) := p.1
    let v : SpecialLinearGroup (Fin 2) (Fun V.unop) := p.2
    u * v
  naturality _ _ g := typ_ext fun p ↦
    Subtype.ext (map_mul₂ (pull g.unop) (um p.1) (um p.2)).symm

/-! ## The join -/

/-- The path from `(u, 0)` to `(0, v)` in the quadric `det u + det v = 1`, with parameters in
`𝔸³`. -/
def joinCube₄ : cube (prodP (sl₂P S) (sl₂P S)) ⟶ sphP₄ S where
  app V := TypeCat.ofHom fun x ↦ ⟨joinPt₄ (um x.1.1.1.1) (um x.1.1.1.2)
    ((x.1.1.2, x.1.2, x.2) : Fun V.unop × Fun V.unop × Fun V.unop),
    det_join (um_det _) (um_det _) _⟩
  naturality _ _ g := typ_ext fun x ↦ Subtype.ext
    (map_joinPt₄ (pull g.unop) (um x.1.1.1.1) (um x.1.1.1.2) (x.1.1.2, x.1.2, x.2)).symm

/-- The points `(u, 0)`. -/
def sphLeft₄ : sl₂P S ⟶ sphP₄ S where
  app V := TypeCat.ofHom fun u ↦ ⟨(um u, 0), by simp [um_det]⟩
  naturality _ _ g := typ_ext fun _ ↦ Subtype.ext (Prod.ext rfl (map_zero₂ (pull g.unop)).symm)

/-- The points `(0, v)`. -/
def sphRight₄ : sl₂P S ⟶ sphP₄ S where
  app V := TypeCat.ofHom fun u ↦ ⟨(0, um u), by simp [um_det]⟩
  naturality _ _ g := typ_ext fun _ ↦ Subtype.ext (Prod.ext (map_zero₂ (pull g.unop)).symm rfl)

/-- The part of the quadric where the second column of `u` is nowhere zero. -/
def partU₄ : Part (sphP₄ S) := ⟨fun _ p ↦ Nz (colCrd (qu p)), fun g p h ↦ by
  have k := nz_map g.unop h
  rwa [← map_colCrd] at k⟩

/-- The part of the quadric where the second column of `v` is nowhere zero. -/
def partV₄ : Part (sphP₄ S) := ⟨fun _ p ↦ Nz (colCrd (qv p)), fun g p h ↦ by
  have k := nz_map g.unop h
  rwa [← map_colCrd] at k⟩

variable {S}

/-- The two parts cover the quadric. -/
lemma cover_sph₄ (V : SmFtSite S) (p : (sphP₄ S).obj (op V)) :
    ∃ T : Sieve V, NisCover T ∧ ∀ ⦃W⦄ (g : W ⟶ V), T g →
      (partU₄ S).mem _ ((sphP₄ S).map g.op p) ∨ (partV₄ S).mem _ ((sphP₄ S).map g.op p) := by
  let f : Fin 2 ⊕ Fin 2 → Fun V := Sum.elim (colCrd (qu p)) (colCrd (qv p))
  let T : Sieve V :=
    { arrows := fun W g ↦ ∃ i, IsUnit (pull g (f i))
      downward_closed := fun ⟨i, hi⟩ g ↦ ⟨i, by rw [pull_comp]; exact hi.map _⟩ }
  refine ⟨T, nisCover_of_isUnit f (fun b ↦ ?_) T fun W g i h ↦ ⟨i, h⟩, fun W g ⟨i, hi⟩ ↦ ?_⟩
  · by_contra hx
    push Not at hx
    have hx' (i) : valAt b (f i) = 0 := by
      by_contra k
      exact hx i ((mem_basicOpen_iff_valAt _ _).2 k)
    have z {c : Quat (Fun V)} (h : ∀ i, valAt b (colCrd c i) = 0) : valAt b c.det = 0 := by
      rw [← colCrd_dot]
      refine (map_sum (valAt b) _ _).trans (Finset.sum_eq_zero fun i _ ↦ ?_)
      rw [map_mul, h i, zero_mul]
    have e := congrArg (valAt b) (q_eq p)
    rw [map_add, z fun i ↦ hx' (.inl i), z fun i ↦ hx' (.inr i), map_one, add_zero] at e
    exact zero_ne_one e
  · rcases i with i | i
    · refine .inl (nz_of_isUnit i ?_)
      change IsUnit (colCrd ((qu p).map (pull g)) i)
      rw [map_colCrd]
      exact hi
    · refine .inr (nz_of_isUnit i ?_)
      change IsUnit (colCrd ((qv p).map (pull g)) i)
      rw [map_colCrd]
      exact hi

/-- The presheaf of sets of `𝔸² ∖ 0`. -/
abbrev nz₂ (S : Scheme.{u}) : Pts S := nz S 1 ⋙ CategoryTheory.forget Pointed.{u}

variable (S)

/-- The second column of `u`, on the part `partU₄`. -/
def partUMap₄ : (partU₄ S).pts ⟶ nz₂ S where
  app _ := TypeCat.ofHom fun p ↦ ⟨colCrd (qu p.1), p.2⟩
  naturality _ _ g := typ_ext fun p ↦ Subtype.ext (map_colCrd (pull g.unop) (qu p.1))

/-- The second column of `v`, on the part `partV₄`. -/
def partVMap₄ : (partV₄ S).pts ⟶ nz₂ S where
  app _ := TypeCat.ofHom fun p ↦ ⟨colCrd (qv p.1), p.2⟩
  naturality _ _ g := typ_ext fun p ↦ Subtype.ext (map_colCrd (pull g.unop) (qv p.1))

/-- The second columns of `u` and `v`, on the intersection. -/
def partUVMap₄ : ((partU₄ S).inter (partV₄ S)).pts ⟶ prodP (nz₂ S) (nz₂ S) where
  app _ := TypeCat.ofHom fun p ↦ (⟨colCrd (qu p.1), p.2.1⟩, ⟨colCrd (qv p.1), p.2.2⟩)
  naturality _ _ g := typ_ext fun p ↦ Prod.ext
    (Subtype.ext (map_colCrd (pull g.unop) (qu p.1)))
    (Subtype.ext (map_colCrd (pull g.unop) (qv p.1)))

theorem isA1Equiv_partUMap₄ : IsA1Equiv (dis.map (partUMap₄ S)) := by
  refine isA1Equiv_of_pairing (partUMap₄ S) (𝟙 _) (fun V p ↦ colDual (qu p.1))
    (fun V p ↦ allCrd₂ (qv p.1)) (fun V _ z ↦ 1 - (ofAll₂ z).det)
    (fun k p ↦ map_colDual (pull k.unop) (qu p.1)) (fun k p ↦ map_allCrd₂ (pull k.unop) (qv p.1))
    (fun k _ z ↦ ?_) (fun V p ↦ ?_) (fun V p q h h' h'' ↦ ?_) fun V b y z h ↦ ?_
  · rw [map_sub, map_one, ← map_det₂, map_ofAll₂]
  · refine (colCrd_dot (qu p.1)).trans ?_
    rw [ofAll₂_allCrd]
    exact eq_sub_of_add_eq (q_eq p.1)
  · refine Subtype.ext (Subtype.ext (Prod.ext (col_ext (congrArg Subtype.val h) h') ?_))
    exact (ofAll₂_allCrd _).symm.trans ((congrArg ofAll₂ h'').trans (ofAll₂_allCrd _))
  · refine ⟨⟨⟨(ofCol (crd b) y, ofAll₂ z), ?_⟩, ?_⟩, Subtype.ext (colCrd_ofCol _ _),
      colDual_ofCol _ _, allCrd₂_ofAll z⟩
    · change (ofCol (crd b) y).det + (ofAll₂ z).det = 1
      rw [det_ofCol]
      exact add_eq_of_eq_sub h
    · change Nz (colCrd (ofCol (crd b) y))
      rw [colCrd_ofCol]
      exact b.2

theorem isA1Equiv_partVMap₄ : IsA1Equiv (dis.map (partVMap₄ S)) := by
  refine isA1Equiv_of_pairing (partVMap₄ S) (𝟙 _) (fun V p ↦ colDual (qv p.1))
    (fun V p ↦ allCrd₂ (qu p.1)) (fun V _ z ↦ 1 - (ofAll₂ z).det)
    (fun k p ↦ map_colDual (pull k.unop) (qv p.1)) (fun k p ↦ map_allCrd₂ (pull k.unop) (qu p.1))
    (fun k _ z ↦ ?_) (fun V p ↦ ?_) (fun V p q h h' h'' ↦ ?_) fun V b y z h ↦ ?_
  · rw [map_sub, map_one, ← map_det₂, map_ofAll₂]
  · refine (colCrd_dot (qv p.1)).trans ?_
    rw [ofAll₂_allCrd]
    exact eq_sub_of_add_eq' (q_eq p.1)
  · refine Subtype.ext (Subtype.ext (Prod.ext ?_ (col_ext (congrArg Subtype.val h) h')))
    exact (ofAll₂_allCrd _).symm.trans ((congrArg ofAll₂ h'').trans (ofAll₂_allCrd _))
  · refine ⟨⟨⟨(ofAll₂ z, ofCol (crd b) y), ?_⟩, ?_⟩, Subtype.ext (colCrd_ofCol _ _),
      colDual_ofCol _ _, allCrd₂_ofAll z⟩
    · change (ofAll₂ z).det + (ofCol (crd b) y).det = 1
      rw [det_ofCol]
      exact add_eq_of_eq_sub' h
    · change Nz (colCrd (ofCol (crd b) y))
      rw [colCrd_ofCol]
      exact b.2

theorem isA1Equiv_partUVMap₄ : IsA1Equiv (dis.map (partUVMap₄ S)) := by
  refine isA1Equiv_of_pairing (partUVMap₄ S) (prodFst _ _) (fun V p ↦ colDual (qu p.1))
    (fun V p ↦ colDual (qv p.1)) (fun V b z ↦ 1 - crd b.2 ⬝ᵥ z)
    (fun k p ↦ map_colDual (pull k.unop) (qu p.1)) (fun k p ↦ map_colDual (pull k.unop) (qv p.1))
    (fun k b z ↦ ?_) (fun V p ↦ ?_) (fun V p q h h' h'' ↦ ?_) fun V b y z h ↦ ?_
  · rw [map_sub, map_one, pull_dot]
    rfl
  · refine (colCrd_dot (qu p.1)).trans ?_
    refine (eq_sub_of_add_eq (q_eq p.1)).trans (congrArg (1 - ·) ?_)
    exact (colCrd_dot (qv p.1)).symm
  · exact Subtype.ext (Subtype.ext (Prod.ext
      (col_ext (congrArg (fun t ↦ t.1.1) h) h') (col_ext (congrArg (fun t ↦ t.2.1) h) h'')))
  · refine ⟨⟨⟨(ofCol (crd b.1) y, ofCol (crd b.2) z), ?_⟩, ?_, ?_⟩,
      Prod.ext (Subtype.ext (colCrd_ofCol _ _)) (Subtype.ext (colCrd_ofCol _ _)),
      colDual_ofCol _ _, colDual_ofCol _ _⟩
    · change (ofCol (crd b.1) y).det + (ofCol (crd b.2) z).det = 1
      rw [det_ofCol, det_ofCol]
      exact add_eq_of_eq_sub h
    · change Nz (colCrd (ofCol (crd b.1) y))
      rw [colCrd_ofCol]
      exact b.1.2
    · change Nz (colCrd (ofCol (crd b.2) z))
      rw [colCrd_ofCol]
      exact b.2.2

/-- The second columns of two matrices of determinant one. -/
def sl₂ToAff₂ : prodP (sl₂P S) (sl₂P S) ⟶ prodP (nz₂ S) (nz₂ S) where
  app V := TypeCat.ofHom fun p ↦ ((sl₂ToAff S).app V p.1, (sl₂ToAff S).app V p.2)
  naturality _ _ g := typ_ext fun p ↦ Prod.ext
    (Subtype.ext (map_colCrd (pull g.unop) (um p.1)))
    (Subtype.ext (map_colCrd (pull g.unop) (um p.2)))

theorem isA1Equiv_sl₂ToAff₂ : IsA1Equiv (dis.map (sl₂ToAff₂ S)) := by
  let a : prodP (sl₂P S) (sl₂P S) ⟶ prodP (sl₂P S) (nz₂ S) :=
    { app := fun V ↦ TypeCat.ofHom fun p ↦ (p.1, (sl₂ToAff S).app V p.2)
      naturality := fun _ _ g ↦ typ_ext fun p ↦ Prod.ext rfl
        (Subtype.ext (map_colCrd (pull g.unop) (um p.2))) }
  let b : prodP (sl₂P S) (nz₂ S) ⟶ prodP (nz₂ S) (nz₂ S) :=
    { app := fun V ↦ TypeCat.ofHom fun p ↦ ((sl₂ToAff S).app V p.1, p.2)
      naturality := fun _ _ g ↦ typ_ext fun p ↦ Prod.ext
        (Subtype.ext (map_colCrd (pull g.unop) (um p.1))) rfl }
  have ha : IsA1Equiv (dis.map a) := by
    refine isA1Equiv_of_pairing (m := 0) a (prodSnd _ _) (fun V c ↦ colDual (um c.2))
      (fun _ _ ↦ Fin.elim0) (fun _ _ _ ↦ 1) (fun k c ↦ map_colDual (pull k.unop) (um c.2))
      (fun _ _ ↦ funext fun i ↦ i.elim0) (fun k _ _ ↦ (map_one (pull k.unop)).symm)
      (fun V c ↦ (colCrd_dot (um c.2)).trans (um_det c.2)) (fun V c d h h' _ ↦ ?_)
      fun V b y _ h ↦ ?_
    · exact Prod.ext (congrArg (fun t ↦ t.1) h)
        (Subtype.ext (col_ext (congrArg (fun t ↦ t.2.1) h) h'))
    · exact ⟨(b.1, ⟨ofCol (crd b.2) y, (det_ofCol _ _).trans h⟩),
        Prod.ext rfl (Subtype.ext (colCrd_ofCol _ _)), colDual_ofCol _ _,
        funext fun i ↦ i.elim0⟩
  have hb : IsA1Equiv (dis.map b) := by
    refine isA1Equiv_of_pairing (m := 0) b (prodFst _ _) (fun V c ↦ colDual (um c.1))
      (fun _ _ ↦ Fin.elim0) (fun _ _ _ ↦ 1) (fun k c ↦ map_colDual (pull k.unop) (um c.1))
      (fun _ _ ↦ funext fun i ↦ i.elim0) (fun k _ _ ↦ (map_one (pull k.unop)).symm)
      (fun V c ↦ (colCrd_dot (um c.1)).trans (um_det c.1)) (fun V c d h h' _ ↦ ?_)
      fun V b y _ h ↦ ?_
    · exact Prod.ext (Subtype.ext (col_ext (congrArg (fun t ↦ t.1.1) h) h'))
        (congrArg (fun t ↦ t.2) h)
    · exact ⟨(⟨ofCol (crd b.1) y, (det_ofCol _ _).trans h⟩, b.2),
        Prod.ext (Subtype.ext (colCrd_ofCol _ _)) rfl, colDual_ofCol _ _,
        funext fun i ↦ i.elim0⟩
  have h := ha.comp hb
  rw [← Functor.map_comp] at h
  exact h

lemma joinCube₄_zero : at₃ _ 0 0 0 ≫ joinCube₄ S = prodFst _ _ ≫ sphLeft₄ S := by
  refine NatTrans.ext (funext fun V ↦ typ_ext fun p ↦ Subtype.ext ?_)
  change joinPt₄ (um p.1) (um p.2) (((0 : ℤ) : Fun V.unop), ((0 : ℤ) : Fun V.unop),
    ((0 : ℤ) : Fun V.unop)) = (um p.1, 0)
  rw [Int.cast_zero, joinPt₄_zero]

lemma joinCube₄_one : at₃ _ 1 1 1 ≫ joinCube₄ S = prodSnd _ _ ≫ sphRight₄ S := by
  refine NatTrans.ext (funext fun V ↦ typ_ext fun p ↦ Subtype.ext ?_)
  change joinPt₄ (um p.1) (um p.2) (((1 : ℤ) : Fun V.unop), ((1 : ℤ) : Fun V.unop),
    ((1 : ℤ) : Fun V.unop)) = (0, um p.2)
  rw [Int.cast_one, joinPt₄_one]

/-- The map of the join, with an affine line in the cylinder, to the quadric
`det u + det v = 1`. -/
def joinToSph₄ : pathDbl (prodFst (sl₂P S) (sl₂P S)) (prodSnd (sl₂P S) (sl₂P S)) ⟶
    dis.obj (sphP₄ S) :=
  pathDesc (diagCube _ ≫ joinCube₄ S) (sphLeft₄ S) (sphRight₄ S) (diag_zero (joinCube₄_zero S))
    (diag_one (joinCube₄_one S))

variable {S} in
lemma nz_colCrd {V : (SmFtSite S)ᵒᵖ} (u : (sl₂P S).obj V) : Nz (V := V.unop) (colCrd (um u)) :=
  nz_of_dot ((colCrd_dot (um u)).trans (um_det u))

/-- *The join of two copies of `SL₂` is the quadric* `det u + det v = 1`. -/
theorem isA1Equiv_joinToSph₄ : IsA1Equiv (joinToSph₄ S) := by
  have hP (V) (x : (timesLine (timesLine (prodP (sl₂P S) (sl₂P S)))).obj V) :
      colCrd (um x.1.1.1 * matP (x.1.2, x.2, ((0 : ℤ) : Fun V.unop))) = colCrd (um x.1.1.1) := by
    rw [matP, colCrd_mul_diag, sP₂, Int.cast_zero, mul_zero, sub_zero, one_smul]
  have hQ (V) (x : (timesLine (prodP (sl₂P S) (sl₂P S))).obj V) :
      colCrd (um x.1.2 * matQ (((1 : ℤ) : Fun V.unop), ((1 : ℤ) : Fun V.unop), x.2)) =
        colCrd (um x.1.2) := by
    rw [matQ, colCrd_mul_diag, sQ₂, Int.cast_one, one_smul]
  refine isA1Equiv_pathDesc (nisnevichLocal S) (joinCube₄ S) (sphLeft₄ S) (sphRight₄ S)
    (joinCube₄_zero S) (joinCube₄_one S) (partU₄ S) (partV₄ S) cover_sph₄ (fun V x ↦ ?_)
    (fun V x ↦ ?_) (fun V u ↦ nz_colCrd u) (fun V u ↦ nz_colCrd u) ?_ ?_ ?_
  · change Nz (V := V.unop) (colCrd (_ * _))
    exact (hP V x).symm ▸ nz_colCrd x.1.1.1
  · change Nz (V := V.unop) (colCrd (_ * _))
    exact (hQ V x).symm ▸ nz_colCrd x.1.2
  · refine .of_postcomp (isA1Equiv_partUMap₄ S) ?_
    rw [← Functor.map_comp]
    exact isA1Equiv_sl₂ToAff S
  · refine .of_postcomp (isA1Equiv_partVMap₄ S) ?_
    rw [← Functor.map_comp]
    exact isA1Equiv_sl₂ToAff S
  · refine .of_postcomp (isA1Equiv_partUVMap₄ S) ?_
    rw [← Functor.map_comp]
    convert isA1Equiv_sl₂ToAff₂ S using 2
    refine NatTrans.ext (funext fun V ↦ typ_ext fun p ↦ Prod.ext (Subtype.ext ?_)
      (Subtype.ext ?_))
    · exact hP V ((p, ((1 : ℤ) : Fun V.unop)), ((1 : ℤ) : Fun V.unop))
    · exact hQ V (p, ((0 : ℤ) : Fun V.unop))

/-! ## The suspension -/

/-- The path from `(0, 0, 0)` to `(0, 0, -1)` in `Q₄`, with parameters in `𝔸³`. -/
def suspCube₄ : cube (sl₂P S) ⟶ Qp S 1 where
  app V := TypeCat.ofHom fun x ↦ suspPt₄ (um x.1.1.1) (um_det _)
    ((x.1.1.2, x.1.2, x.2) : Fun V.unop × Fun V.unop × Fun V.unop)
  naturality _ _ g := typ_ext fun x ↦
    (map_suspPt₄ (pull g.unop) (um x.1.1.1) (um_det _)
      (um_det ((sl₂P S).map g x.1.1.1)) (x.1.1.2, x.1.2, x.2)).symm

/-- The point `(0, 0, 0)` of `Q₄`. -/
def quadLeft₄ : ptP S ⟶ Qp S 1 where
  app V := TypeCat.ofHom fun _ ↦ mkQ 0 0 0 (by simp)
  naturality _ _ g := typ_ext fun _ ↦ q_ext (funext fun _ ↦ (map_zero (pull g.unop)).symm)
    (funext fun _ ↦ (map_zero (pull g.unop)).symm) (map_zero (pull g.unop)).symm

/-- The point `(0, 0, -1)` of `Q₄`. -/
def quadRight₄ : ptP S ⟶ Qp S 1 where
  app V := TypeCat.ofHom fun _ ↦ quadricPoint (Fun V.unop) 2
  naturality _ _ g := typ_ext fun _ ↦ (((quadricPre S 2).map g).map_point).symm

lemma suspCube₄_zero : at₃ _ 0 0 0 ≫ suspCube₄ S = toPtP _ ≫ quadLeft₄ S := by
  refine NatTrans.ext (funext fun V ↦ typ_ext fun p ↦ ?_)
  change suspPt₄ (um p) (um_det p) (((0 : ℤ) : Fun V.unop), ((0 : ℤ) : Fun V.unop),
    ((0 : ℤ) : Fun V.unop)) = _
  rw [Int.cast_zero, suspPt₄_zero]
  rfl

lemma suspCube₄_one : at₃ _ 1 1 1 ≫ suspCube₄ S = toPtP _ ≫ quadRight₄ S := by
  refine NatTrans.ext (funext fun V ↦ typ_ext fun p ↦ ?_)
  change suspPt₄ (um p) (um_det p) (((1 : ℤ) : Fun V.unop), ((1 : ℤ) : Fun V.unop),
    ((1 : ℤ) : Fun V.unop)) = _
  rw [Int.cast_one, suspPt₄_one]
  rfl

/-- The map of the suspension, with an affine line in the cylinder, to `Q₄`. -/
def suspToQuad₄ : pathDbl (toPtP (sl₂P S)) (toPtP (sl₂P S)) ⟶ dis.obj (Qp S 1) :=
  pathDesc (diagCube _ ≫ suspCube₄ S) (quadLeft₄ S) (quadRight₄ S) (diag_zero (suspCube₄_zero S))
    (diag_one (suspCube₄_one S))

variable {S} in
/-- Where `p₂ = 1`, the path stays in the part `(x, 1 + z) ≠ 0`. -/
lemma nz_suspPt₄ {V : SmFtSite S} (w : Quat (Fun V)) (hw : w.det = 1)
    (s : Fun V × Fun V × Fun V) (h : sP₂ s = 1) :
    Nz (sn (suspPt₄ w hw s).1.1 (1 + (suspPt₄ w hw s).1.2.2)) := by
  have hd {x y : Fin 2 → Fun V} (t t' : Fun V) : sn x t ⬝ᵥ sn y t' = x ⬝ᵥ y + t * t' := by
    rw [dotProduct, Fin.sum_univ_castSucc]
    simp only [sn, Fin.snoc_castSucc, Fin.snoc_last]
    rfl
  refine nz_of_dot (y := sn (s.1 • colDual w) 1) ?_
  rw [hd, suspPt₄_x, h, one_mul, smul_dotProduct, dotProduct_smul, colCrd_dot, hw]
  change sQ₂ s • s.1 • 1 + (1 + -(sQ₁ s * sQ₂ s)) * 1 = 1
  have k := s_det s
  rw [h, mul_one] at k
  simp only [smul_eq_mul]
  have e : sP₁ s = 1 - s.1 * sQ₂ s := rfl
  rw [e] at k
  linear_combination -k

/-- *The suspension of `SL₂` is the quadric* `Q₄`. -/
theorem isA1Equiv_suspToQuad₄ : IsA1Equiv (suspToQuad₄ S) := by
  have key {P : Part (Qp S 1)} (hP : A1Contr P.pts) (f : ptP S ⟶ P.pts) :
      IsA1Equiv (dis.map f) := by
    refine .of_postcomp hP ?_
    rw [← Functor.map_comp]
    exact isA1Equiv_of_isIso (dis.map (𝟙 (ptP S)))
  refine isA1Equiv_pathDesc (nisnevichLocal S) (suspCube₄ S) (quadLeft₄ S) (quadRight₄ S)
    (suspCube₄_zero S) (suspCube₄_one S) (partZ' S 1) (partZ S 1) (fun V y ↦ ?_) (fun V x ↦ ?_)
    (fun V x ↦ ?_) (fun V _ ↦ nz_of_isUnit (Fin.last _) ?_)
    (fun V _ ↦ nz_of_isUnit (Fin.last _) ?_) (key a1Contr_partZ' _) (key a1Contr_partZ _) ?_
  · obtain ⟨T, hT, h⟩ := cover_quadric V y
    exact ⟨T, hT, fun W g hg ↦ (h g hg).symm⟩
  · exact nz_suspPt₄ (V := V.unop) (um x.1.1) (um_det x.1.1)
      (x.1.2, x.2, ((0 : ℤ) : Fun V.unop)) (by simp [sP₂])
  · refine nz_of_isUnit (Fin.last _) ?_
    rw [sn_last]
    change IsUnit (-(sQ₁ (((1 : ℤ) : Fun V.unop), ((1 : ℤ) : Fun V.unop), x.2) *
      ((1 : ℤ) : Fun V.unop)))
    simp [sQ₁]
  · rw [sn_last]
    change IsUnit (1 + (0 : Fun V.unop))
    simp
  · rw [sn_last]
    exact isUnit_one.neg
  · let e : ((partZ' S 1).inter (partZ S 1)).pts ⟶ ((partZ S 1).inter (partZ' S 1)).pts :=
      Part.incl fun _ _ h ↦ ⟨h.2, h.1⟩
    have : IsIso e := ⟨Part.incl fun _ _ h ↦ ⟨h.2, h.1⟩, rfl, rfl⟩
    have h := (isA1Equiv_of_isIso (dis.map e)).comp (isA1Equiv_interMap S 1)
    refine .of_postcomp h ?_
    rw [← Functor.map_comp, ← Functor.map_comp]
    convert isA1Equiv_sl₂ToAff S using 2
    refine NatTrans.ext (funext fun V ↦ typ_ext fun p ↦ Subtype.ext ?_)
    refine (suspPt₄_x (um p) (um_det p) (((1 : ℤ) : Fun V.unop), ((1 : ℤ) : Fun V.unop),
      ((0 : ℤ) : Fun V.unop))).trans ?_
    simp only [sP₂, sQ₂, Int.cast_one, Int.cast_zero, mul_zero, sub_zero, mul_one, one_smul]
    rfl

/-! ## The comparison -/

lemma joinCube₄_hopf_app {V : (SmFtSite S)ᵒᵖ} (x : (cube (prodP (sl₂P S) (sl₂P S))).obj V) :
    (hopf₄ S).app V ((joinCube₄ S).app V x) =
      hopfQuadric₄ (joinPt₄ (um x.1.1.1.1) (um x.1.1.1.2) (x.1.1.2, x.1.2, x.2)).1
        (joinPt₄ (um x.1.1.1.1) (um x.1.1.1.2) (x.1.1.2, x.1.2, x.2)).2
        (det_join (um_det _) (um_det _) _) := rfl

/-- On the diagonal, the Hopf map is the product. -/
lemma joinCube₄_hopf : (diagCube _ ≫ joinCube₄ S) ≫ hopf₄ S =
    timesLineMap (sl₂Mul S) ≫ diagCube _ ≫ suspCube₄ S :=
  NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ (joinCube₄_hopf_app S (((x.1, x.2), x.2), x.2)).trans
    (hopfQuadric₄_joinPt (um_det x.1.1) (um_det x.1.2) (um_det ((sl₂Mul S).app V x.1)) x.2))

lemma sphLeft₄_hopf : sphLeft₄ S ≫ hopf₄ S = toPtP (sl₂P S) ≫ quadLeft₄ S :=
  NatTrans.ext (funext fun V ↦ typ_ext fun u ↦ hopfQuadric₄_left (um u) (by simp [um_det]))

lemma sphRight₄_hopf : sphRight₄ S ≫ hopf₄ S = toPtP (sl₂P S) ≫ quadRight₄ S :=
  NatTrans.ext (funext fun V ↦ typ_ext fun u ↦ hopfQuadric₄_right (um u) (by simp [um_det]))

/-- *The square*: on the join with an affine line in the cylinder, the explicit Hopf map is the Hopf
construction. -/
theorem joinToSph₄_hopf : joinToSph₄ S ≫ dis.map (hopf₄ S) =
    pathMap (sl₂Mul S) (toPtP (sl₂P S)) (toPtP (sl₂P S)) (comp_toPtP _ _)
      (comp_toPtP _ _) ≫ suspToQuad₄ S := by
  exact pathDesc_naturality (diag_zero (joinCube₄_zero S)) (diag_one (joinCube₄_one S))
    (diag_zero (suspCube₄_zero S)) (diag_one (suspCube₄_one S)) (sl₂Mul S) (toPtP (sl₂P S))
    (toPtP (sl₂P S)) (comp_toPtP _ _) (comp_toPtP _ _) (hopf₄ S) (joinCube₄_hopf S)
    (sphLeft₄_hopf S) (sphRight₄_hopf S)

/-- The base point of the join: the matrix `1` in the second end. -/
def joinPoint₄ : (unredJoin (sl₂P S) (sl₂P S)).BasePoint := (setPoint (sl₂Pre S)).map (dblInr _ _)

/-- The base point of the suspension: the second end. -/
def suspPoint₄ : (unredSusp (sl₂P S)).BasePoint :=
  ((setPoint (sl₂Pre S)).map (dis.map (toPtP (sl₂P S)))).map (dblInr _ _)

/-- *The Hopf construction on the product of `SL₂`*, a map of pointed spaces. -/
def quaternionicHopf : (joinPoint₄ S).toPointed ⟶ (suspPoint₄ S).toPointed :=
  ptHom _ _ (hopfConstruction (sl₂Mul S)) (by
    rw [joinPoint₄, suspPoint₄, basePoint_map_comp, basePoint_map_comp, hopfConstruction,
      dblInr_map])

/-- The explicit Hopf map, as a map of pointed spaces. -/
def hopfPtd₄ : sphPre₄ S ⋙ discretePointedSSet ⟶ quadricSpace S 2 :=
  Functor.whiskerRight (hopfPre₄ S) discretePointedSSet

/-- *The Hopf construction on the product of `SL₂` is the explicit Hopf map*
`(u, v) ↦ (u v, -det v)`, up to pointed A¹-equivalences of source and target, over every scheme. -/
theorem hopfConstruction_iso_hopf₄ :
    PtA1ArrowIso (Arrow.mk (quaternionicHopf S)) (Arrow.mk (hopfPtd₄ S)) := by
  -- the middle map
  let x : (pathDbl (prodFst (sl₂P S) (sl₂P S)) (prodSnd (sl₂P S) (sl₂P S))).BasePoint :=
    (setPoint (sl₂Pre S)).map (dblInr _ _)
  let y : (pathDbl (toPtP (sl₂P S)) (toPtP (sl₂P S))).BasePoint :=
    ((setPoint (sl₂Pre S)).map (dis.map (toPtP (sl₂P S)))).map (dblInr _ _)
  let m : x.toPointed ⟶ y.toPointed :=
    ptHom _ _ (pathMap (sl₂Mul S) (toPtP (sl₂P S)) (toPtP (sl₂P S)) (comp_toPtP _ _)
      (comp_toPtP _ _)) (congrArg (setPoint (sl₂Pre S)).map (dblInr_map _ _))
  have h₁ : PtA1ArrowIso (Arrow.mk m) (Arrow.mk (quaternionicHopf S)) := by
    refine .of_square _ _ (pathProj _ _) (pathProj _ _) ?_ ?_ (pathMap_proj _ _ _ (comp_toPtP _ _)
      (comp_toPtP _ _)).symm
      (isA1Equiv_pathProj _ _) (isA1Equiv_pathProj _ _)
    · rw [BasePoint.basePoint_toPointed, BasePoint.basePoint_toPointed]
      exact congrArg (setPoint (sl₂Pre S)).map (dblInr_proj _ _)
    · rw [BasePoint.basePoint_toPointed, BasePoint.basePoint_toPointed]
      exact congrArg ((setPoint (sl₂Pre S)).map (dis.map (toPtP (sl₂P S)))).map (dblInr_proj _ _)
  have h₂ : PtA1ArrowIso (Arrow.mk m) (Arrow.mk (hopfPtd₄ S)) := by
    refine .of_square _ _ (joinToSph₄ S) (suspToQuad₄ S) ?_ ?_ (joinToSph₄_hopf S)
      (isA1Equiv_joinToSph₄ S) (isA1Equiv_suspToQuad₄ S)
    · rw [BasePoint.basePoint_toPointed]
      exact congrArg (setPoint (sl₂Pre S)).map (dblInr_pathDesc (diag_zero (joinCube₄_zero S))
        (diag_one (joinCube₄_one S)))
    · rw [BasePoint.basePoint_toPointed]
      exact congrArg ((setPoint (sl₂Pre S)).map (dis.map (toPtP (sl₂P S)))).map
        (dblInr_pathDesc (diag_zero (suspCube₄_zero S)) (diag_one (suspCube₄_one S)))
  exact .trans _ _ _ (.symm _ _ h₁) h₂

/-- *The quaternionic projective plane is the homotopy cofibre of the Hopf construction on the
product of `SL₂`*, over every scheme. -/
theorem quaternionicPlane_hopfConstruction :
    A1Iso (homotopyCofibre (hopfConstruction (sl₂Mul S))) (dis.obj (hp2P S)) :=
  (hopfConstruction_iso_hopf₄ S).cofibre.trans
    ((a1Iso_homotopyCofibre_dis (sphIncl₄ S) (sphIncl₄_injective S) (a1Contr_quatP₂ S)
      (hopf₄ S)).trans (quaternionicPlane_hopf S))

end Symplectic

end AtlasOfSpheres.OP2

end
