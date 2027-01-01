import AtlasOfSpheres.Theory.Motivic.QuaternionicPlane
import AtlasOfSpheres.Theory.Motivic.OctonionicHopf
import AtlasOfSpheres.Theory.Motivic.AffineFibres

/-!
# The quaternionic projective plane is the cofibre of the Hopf map

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The split quaternions over a commutative ring `R` are the `2 × 2` matrices, with the determinant as
norm. The *quaternionic Hopf map* `hopf₄ S` is `(u, v) ↦ (u v, -det v)`, from the quadric
`det u + det v = 1` to the quadric of the `(w, z)` with `det w = -z (1 + z)`, which is `Q₄`.

Main results, over every scheme `S`:

* `hopf₄_homotopy`: on the quadric `det u + det v = 1`, the attaching map of the cell of the plane
  and the Hopf map are homotopic along the affine line, as maps to the complement of the pole.
* `ptA1Iso_sph₄`: this quadric, pointed at `(0, 1)`, is `S^{7,4}` by a zigzag of pointed
  A¹-equivalences; `ptA1Iso_quadric` identifies `Q₄` with `S^{4,2}`.
* `quaternionicPlane_hopf`: the quaternionic projective plane is A¹-equivalent to the homotopy
  cofibre of `hopf₄ S`.

The homotopy is `(u, v), s ↦ ⟨s ℓ + x, s m + (1 - s²) y⟩`, the plane spanned by two vectors, where
`x` consists of the first column of `u` and the first column of the adjugate of `v`, and `y` of the
second columns.

The identifications with spheres are not compared with an orientation. The homotopy moves the base
point, and the equivalence of the plane with the cofibre is one of unpointed spaces.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh Matrix

noncomputable section

namespace AtlasOfSpheres.OP2.Symplectic

open Punctured QuadricSphere

/-- The split quaternions: the matrices of size two. -/
abbrev Quat (R : Type u) : Type u := Matrix (Fin 2) (Fin 2) R

/-! ## Algebra -/

section Algebra

variable {R T : Type u} [CommRing R] [CommRing T]

lemma map_det₂ (f : R →+* T) (u : Quat R) : (u.map f).det = f u.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, map_sub, map_mul, map_mul]
  rfl

lemma map_mul₂ (f : R →+* T) (u v : Quat R) : (u * v).map f = u.map f * v.map f :=
  Matrix.map_mul

lemma map_zero₂ (f : R →+* T) : (0 : Quat R).map f = 0 := Matrix.map_zero f (map_zero f)

lemma map_one₂ (f : R →+* T) : (1 : Quat R).map f = 1 :=
  Matrix.map_one f (map_zero f) (map_one f)

lemma map_smul₂ (f : R →+* T) (t : R) (u : Quat R) : (t • u).map f = f t • u.map f := by
  ext i j
  exact map_mul f t (u i j)

/-- The first vector of the homotopy. -/
def hVec₁ (s : R) (u v : Quat R) : Vec R := ⟨s, 0, u 0 0, u 1 0, v 1 1, -v 1 0⟩

/-- The second vector of the homotopy. -/
def hVec₂ (s : R) (u v : Quat R) : Vec R :=
  ⟨0, s, (1 - s * s) * u 0 1, (1 - s * s) * u 1 1, (1 - s * s) * -v 0 1, (1 - s * s) * v 0 0⟩

/-- *The homotopy*: `s = 0` gives the Hopf map, `s = 1` the cell. -/
def hBiv (s : R) (u v : Quat R) : Biv R := Biv.wedge (hVec₁ s u v) (hVec₂ s u v)

lemma form_hVec (s : R) {u v : Quat R} (h : u.det + v.det = 1) :
    Vec.form (hVec₁ s u v) (hVec₂ s u v) = 1 := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two] at h
  simp only [Vec.form, hVec₁, hVec₂]
  linear_combination (1 - s * s) * h

lemma map_hBiv (f : R →+* T) (s : R) (u v : Quat R) :
    (hBiv s u v).map f = hBiv (f s) (u.map f) (v.map f) := by
  rw [hBiv, map_wedge, hBiv]
  congr 1
  · ext <;> simp [hVec₁, Vec.map]
  · ext <;> simp [hVec₂, Vec.map]

/-- At `s = 1` the homotopy is the cell. -/
lemma hBiv_one (u v : Quat R) : hBiv 1 u v =
    (cellPt (Biv.zero, ⟨0, 0, u 0 0, u 1 0, v 1 1, -v 1 0⟩, Vec.zero)).1 := by
  ext <;> simp only [hBiv, hVec₁, hVec₂, cellPt, cellV₁, cellV₂, Biv.row, Biv.zero, Biv.wedge,
    Vec.inK, Vec.form] <;> ring

/-- The homotopy avoids the pole. -/
lemma hBiv_ne_pole {k : Type u} [Field k] {s : k} {u v : Quat k} (h : u.det + v.det = 1)
    (ho : off (hBiv s u v) = Vec.zero) : False := by
  simp only [off, hBiv, act_wedge, Vec.lin, hVec₁, hVec₂, Vec.form, e₁, Vec.zero,
    Vec.ext_iff] at ho
  obtain ⟨o₁, -, o₃, o₄, o₅, o₆⟩ := ho
  have hs : s * s = 1 := by linear_combination -o₁
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  have z {a : k} (ha : s * a = 0) : a = 0 := (mul_eq_zero.1 ha).resolve_left hs0
  have a₃ : u 0 0 = 0 := z (by linear_combination -o₃)
  have a₄ : u 1 0 = 0 := z (by linear_combination -o₄)
  have a₅ : v 1 1 = 0 := z (by linear_combination -o₅)
  have a₆ : v 1 0 = 0 := z (by linear_combination o₆)
  rw [Matrix.det_fin_two, Matrix.det_fin_two, a₃, a₄, a₅, a₆] at h
  simp at h

/-- The point of `Q₄` with the quaternion `w` and the last coordinate `z`. -/
def quadOf₄ (w : Quat R) (z : R) (h : w.det = -z * (1 + z)) : Quadric R 2 :=
  ⟨(![w 1 1, w 0 1], ![-w 0 0, w 1 0], z), by
    rw [Matrix.det_fin_two] at h
    rw [dotProduct, Fin.sum_univ_two]
    change w 1 1 * -w 0 0 + w 0 1 * w 1 0 = _
    linear_combination -h⟩

lemma quadOf₄_congr {x x' : Quat R} {z z' : R} (hx : x = x') (hz : z = z')
    (h : x.det = -z * (1 + z)) (h' : x'.det = -z' * (1 + z')) :
    quadOf₄ x z h = quadOf₄ x' z' h' := by
  subst hx hz
  rfl

lemma map_quadOf₄ (f : R →+* T) (x : Quat R) (z : R) (h : x.det = -z * (1 + z))
    (h' : (x.map f).det = -f z * (1 + f z)) :
    quadricMap f (quadOf₄ x z h) = quadOf₄ (x.map f) (f z) h' := by
  refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) rfl))
  · fin_cases i <;> rfl
  · fin_cases i
    · exact map_neg f _
    · rfl

lemma hopf_norm₄ {u v : Quat R} (h : u.det + v.det = 1) :
    (u * v).det = - -v.det * (1 + -v.det) := by
  rw [Matrix.det_mul]
  linear_combination v.det * h

/-- The value of the Hopf map. -/
def hopfQuadric₄ (u v : Quat R) (h : u.det + v.det = 1) : Quadric R 2 :=
  quadOf₄ (u * v) (-v.det) (hopf_norm₄ h)

lemma hopfQuadric₄_left (u : Quat R) (h : u.det + (0 : Quat R).det = 1) :
    hopfQuadric₄ u 0 h = ⟨(0, 0, 0), by simp⟩ := by
  refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_))
  · fin_cases i <;> simp [hopfQuadric₄, quadOf₄]
  · fin_cases i <;> simp [hopfQuadric₄, quadOf₄]
  · simp [hopfQuadric₄, quadOf₄]

lemma hopfQuadric₄_right (v : Quat R) (h : (0 : Quat R).det + v.det = 1) :
    hopfQuadric₄ 0 v h = quadricPoint R 2 := by
  have hv : v.det = 1 := by simpa using h
  refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_))
  · fin_cases i <;> simp [hopfQuadric₄, quadOf₄, quadricPoint]
  · fin_cases i <;> simp [hopfQuadric₄, quadOf₄, quadricPoint]
  · simp [hopfQuadric₄, quadOf₄, quadricPoint, hv]

lemma map_hopfQuadric₄ (f : R →+* T) (u v : Quat R) (h : u.det + v.det = 1)
    (h' : (u.map f).det + (v.map f).det = 1) :
    hopfQuadric₄ (u.map f) (v.map f) h' = quadricMap f (hopfQuadric₄ u v h) := by
  have e : u.map f * v.map f = (u * v).map f := (map_mul₂ f u v).symm
  have e' : -(v.map f).det = f (-v.det) := by rw [map_det₂, map_neg]
  refine (quadOf₄_congr e e' _ ?_).trans (map_quadOf₄ f _ _ _ _).symm
  rw [← e, ← e']
  exact hopf_norm₄ h'

/-- The coordinates of `(u, v)` in two isotropic subspaces. -/
def isoCrd₄ (p : Quat R × Quat R) : Fin 4 → R := ![p.2 1 1, p.2 1 0, p.1 0 0, p.1 1 0]

/-- The dual coordinates. -/
def isoDual₄ (p : Quat R × Quat R) : Fin 4 → R := ![p.2 0 0, -p.2 0 1, p.1 1 1, -p.1 0 1]

lemma isoCrd₄_dot (p : Quat R × Quat R) : isoCrd₄ p ⬝ᵥ isoDual₄ p = p.1.det + p.2.det := by
  rw [dotProduct, Fin.sum_univ_four, Matrix.det_fin_two, Matrix.det_fin_two]
  change p.2 1 1 * p.2 0 0 + p.2 1 0 * -p.2 0 1 + p.1 0 0 * p.1 1 1 + p.1 1 0 * -p.1 0 1 = _
  ring

/-- The pair of quaternions with given coordinates. -/
def ofIso₄ (x y : Fin 4 → R) : Quat R × Quat R :=
  (!![x 2, -y 3; x 3, y 2], !![y 0, -y 1; x 1, x 0])

lemma isoCrd₄_ofIso (x y : Fin 4 → R) : isoCrd₄ (ofIso₄ x y) = x := by
  funext i
  fin_cases i <;> rfl

lemma isoDual₄_ofIso (x y : Fin 4 → R) : isoDual₄ (ofIso₄ x y) = y := by
  funext i
  fin_cases i <;> first | rfl | exact neg_neg _

lemma iso₄_ext {p q : Quat R × Quat R} (h : isoCrd₄ p = isoCrd₄ q)
    (h' : isoDual₄ p = isoDual₄ q) : p = q := by
  refine Prod.ext (Matrix.ext fun i j ↦ ?_) (Matrix.ext fun i j ↦ ?_)
  · fin_cases i <;> fin_cases j
    exacts [congrFun h 2, neg_injective (congrFun h' 3), congrFun h 3, congrFun h' 2]
  · fin_cases i <;> fin_cases j
    exacts [congrFun h' 0, neg_injective (congrFun h' 1), congrFun h 1, congrFun h 0]

lemma map_isoCrd₄ (f : R →+* T) (p : Quat R × Quat R) :
    isoCrd₄ (p.1.map f, p.2.map f) = fun i ↦ f (isoCrd₄ p i) := by
  funext i
  fin_cases i <;> rfl

lemma map_isoDual₄ (f : R →+* T) (p : Quat R × Quat R) :
    isoDual₄ (p.1.map f, p.2.map f) = fun i ↦ f (isoDual₄ p i) := by
  funext i
  fin_cases i <;> simp [isoDual₄]

end Algebra

variable (S : Scheme.{u})

/-! ## The quadric `det u + det v = 1` -/

/-- The pairs of quaternions. -/
def quatP₂ : Pts S where
  obj V := Quat (Fun V.unop) × Quat (Fun V.unop)
  map g := TypeCat.ofHom fun p ↦ (p.1.map (pull g.unop), p.2.map (pull g.unop))
  map_id V := typ_ext fun _ : Quat (Fun V.unop) × Quat (Fun V.unop) ↦
    Prod.ext (Matrix.ext fun _ _ ↦ pull_id (U := V.unop) _)
      (Matrix.ext fun _ _ ↦ pull_id (U := V.unop) _)
  map_comp {U _ _} g h := typ_ext fun _ : Quat (Fun U.unop) × Quat (Fun U.unop) ↦
    Prod.ext (Matrix.ext fun _ _ ↦ pull_comp h.unop g.unop _)
      (Matrix.ext fun _ _ ↦ pull_comp h.unop g.unop _)

/-- The pairs of quaternions with `det u + det v = 1`, pointed at `(0, 1)`. -/
def sphPre₄ : (SmFtSite S)ᵒᵖ ⥤ Pointed.{u} where
  obj V := Pointed.of (⟨(0, 1), by simp⟩ :
    {p : Quat (Fun V.unop) × Quat (Fun V.unop) // p.1.det + p.2.det = 1})
  map g := ⟨fun p ↦ ⟨(quatP₂ S).map g p.1, by
      change (p.1.1.map _).det + (p.1.2.map _).det = 1
      rw [map_det₂, map_det₂, ← map_add, p.2, map_one]⟩,
    Subtype.ext (Prod.ext (map_zero₂ _) (map_one₂ _))⟩
  map_id V := Pointed.Hom.ext (funext fun p ↦ Subtype.ext (Functor.map_id_apply (quatP₂ S) V p.1))
  map_comp g h := Pointed.Hom.ext (funext fun p ↦ Subtype.ext
    (Functor.map_comp_apply (quatP₂ S) g h p.1))

/-- The presheaf of sets of these pairs. -/
abbrev sphP₄ : Pts S := sphPre₄ S ⋙ CategoryTheory.forget Pointed.{u}

/-- The quadric `det u + det v = 1` in the pairs of quaternions. -/
def sphIncl₄ : sphP₄ S ⟶ quatP₂ S where
  app _ := TypeCat.ofHom fun p ↦ p.1
  naturality _ _ _ := rfl

lemma sphIncl₄_injective (V) : Function.Injective ((sphIncl₄ S).app V) :=
  fun _ _ h ↦ Subtype.ext h

variable {S} in
/-- The first quaternion. -/
abbrev qu {V : (SmFtSite S)ᵒᵖ} (p : (sphP₄ S).obj V) : Quat (Fun V.unop) := p.1.1

variable {S} in
/-- The second quaternion. -/
abbrev qv {V : (SmFtSite S)ᵒᵖ} (p : (sphP₄ S).obj V) : Quat (Fun V.unop) := p.1.2

variable {S} in
lemma q_eq {V : (SmFtSite S)ᵒᵖ} (p : (sphP₄ S).obj V) : (qu p).det + (qv p).det = 1 := p.2

/-! ## The Hopf map and the homotopy -/

/-- *The quaternionic Hopf map* `(u, v) ↦ (u v, -det v)`, pointed. -/
def hopfPre₄ : sphPre₄ S ⟶ quadricPre S 2 where
  app V := ⟨fun p : (sphP₄ S).obj V ↦ hopfQuadric₄ (qu p) (qv p) (q_eq p),
    hopfQuadric₄_right (R := Fun V.unop) 1 (by simp)⟩
  naturality _ _ g := Pointed.Hom.ext (funext fun p : (sphP₄ S).obj _ ↦
    map_hopfQuadric₄ (pull g.unop) (qu p) (qv p) (q_eq p) (q_eq ((sphP₄ S).map g p)))

/-- The Hopf map, on presheaves of sets. -/
def hopf₄ : sphP₄ S ⟶ Qp S 1 :=
  Functor.whiskerRight (hopfPre₄ S) (CategoryTheory.forget Pointed.{u})

/-- The homotopy, as a map to the plane. -/
def hopfHomotopyPlane₄ : timesLine (sphP₄ S) ⟶ hpT S where
  app _ := TypeCat.ofHom fun a ↦ ⟨(hBiv a.2 (qu a.1) (qv a.1), Vec.zero, Vec.zero),
    ⟨isProj_wedge (form_hVec a.2 (q_eq a.1)), act_vzero _, rfl⟩, rfl⟩
  naturality _ _ g := typ_ext fun a ↦ Subtype.ext (Prod.ext
    (map_hBiv (pull g.unop) a.2 (qu a.1) (qv a.1)).symm
    (Prod.ext (map_vzero (pull g.unop)).symm (map_vzero (pull g.unop)).symm))

/-- *The homotopy.* It avoids the pole. -/
def hopfHomotopy₄ : timesLine (sphP₄ S) ⟶ (hpPole S).pts :=
  Part.lift (hopfHomotopyPlane₄ S) (hpPole S) fun V a ↦ (hpPole_mem_iff _).2 fun x h ↦ by
    have e : (off (hBiv a.2 (qu a.1) (qv a.1))).map (valAt (V := V.unop) x) = Vec.zero := h
    rw [map_off, map_hBiv] at e
    refine hBiv_ne_pole ?_ e
    rw [map_det₂, map_det₂, ← map_add, q_eq, map_one]

/-- The projection of the quadric `det u + det v = 1` to `𝔸⁴ ∖ 0`, pointed. -/
def sphToAffPre₄ : sphPre₄ S ⟶ nz S 3 where
  app V := ⟨fun p : (sphP₄ S).obj V ↦ ⟨isoCrd₄ p.1,
    nz_of_dot ((isoCrd₄_dot p.1).trans p.2)⟩, Subtype.ext (by
      funext i
      fin_cases i <;> simp [isoCrd₄] <;> rfl)⟩
  naturality _ _ g := Pointed.Hom.ext (funext fun p : (sphP₄ S).obj _ ↦ Subtype.ext
    (map_isoCrd₄ (pull g.unop) p.1))

/-- The projection to `𝔸⁴ ∖ 0`, on presheaves of sets. -/
def sphToAff₄ : sphP₄ S ⟶ nz S 3 ⋙ CategoryTheory.forget Pointed.{u} :=
  Functor.whiskerRight (sphToAffPre₄ S) (CategoryTheory.forget Pointed.{u})

/-- The same projection, from the pairs of quaternions to `𝔸⁴`. -/
def quatToAff : quatP₂ S ⟶ aff4 S where
  app V := TypeCat.ofHom fun p : Quat (Fun V.unop) × Quat (Fun V.unop) ↦ isoCrd₄ p
  naturality _ _ g := typ_ext fun p ↦ map_isoCrd₄ (pull g.unop) p

/-- At `s = 1` the homotopy is the attaching map of the cell. -/
lemma atInt_one_hopfHomotopy₄ :
    atInt (sphP₄ S) 1 ≫ hopfHomotopy₄ S = sphToAff₄ S ≫ attach₄ S := by
  refine NatTrans.ext (funext fun V ↦ typ_ext fun p ↦ Subtype.ext (Subtype.ext
    (Prod.ext ?_ (Prod.ext (cellPt_n rfl).symm rfl))))
  change hBiv ((1 : ℤ) : Fun V.unop) (qu p) (qv p) = _
  rw [Int.cast_one]
  exact hBiv_one (qu p) (qv p)

/-- At `s = 0` the homotopy is the Hopf map. -/
lemma atInt_zero_hopfHomotopy₄ :
    atInt (sphP₄ S) 0 ≫ hopfHomotopy₄ S = hopf₄ S ≫ quadricToHPole S := by
  refine NatTrans.ext (funext fun V ↦ typ_ext fun p ↦ Subtype.ext (Subtype.ext
    (Prod.ext ?_ rfl)))
  have h := q_eq p
  rw [Matrix.det_fin_two, Matrix.det_fin_two] at h
  change hBiv ((0 : ℤ) : Fun V.unop) (qu p) (qv p) =
    (hlineOfQuadric (hopfQuadric₄ (qu p) (qv p) (q_eq p))).1
  rw [Int.cast_zero, hBiv]
  ext <;> simp [hVec₁, hVec₂, Biv.wedge, hlineOfQuadric, hopfQuadric₄, quadOf₄, Biv.ofK,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  · linear_combination h
  all_goals ring

/-- *The attaching map of the cell is the Hopf map*, up to a homotopy along the affine line. -/
theorem hopf₄_homotopy : atInt (sphP₄ S) 1 ≫ hopfHomotopy₄ S = sphToAff₄ S ≫ attach₄ S ∧
    atInt (sphP₄ S) 0 ≫ hopfHomotopy₄ S = hopf₄ S ≫ quadricToHPole S :=
  ⟨atInt_one_hopfHomotopy₄ S, atInt_zero_hopfHomotopy₄ S⟩

/-! ## The source is a sphere -/

theorem isA1Equiv_sphToAff₄ : IsA1Equiv (dis.map (sphToAff₄ S)) := by
  refine isA1Equiv_of_pairing (m := 0) (sphToAff₄ S) (𝟙 _) (fun V p ↦ isoDual₄ p.1)
    (fun _ _ ↦ Fin.elim0) (fun _ _ _ ↦ 1) (fun k p ↦ map_isoDual₄ (pull k.unop) p.1)
    (fun _ _ ↦ funext fun i ↦ i.elim0) (fun k _ _ ↦ (map_one (pull k.unop)).symm)
    (fun V p ↦ (isoCrd₄_dot p.1).trans p.2) (fun V p q h h' _ ↦ ?_) fun V b y _ h ↦ ?_
  · exact Subtype.ext (iso₄_ext (congrArg Subtype.val h) h')
  · refine ⟨⟨ofIso₄ (crd b) y, ?_⟩, Subtype.ext (isoCrd₄_ofIso _ _), isoDual₄_ofIso _ _,
      funext fun i ↦ i.elim0⟩
    rw [← isoCrd₄_dot, isoCrd₄_ofIso, isoDual₄_ofIso]
    exact h

/-- *The quadric `det u + det v = 1` is the motivic sphere `S^{7,4}`*, pointed at `(0, 1)`. -/
theorem ptA1Iso_sph₄ : PtA1Iso (sphPre₄ S ⋙ discretePointedSSet) (motSphereFt S 3 4) :=
  (PtA1Iso.of_equiv (Functor.whiskerRight (sphToAffPre₄ S) discretePointedSSet)
    (isA1Equiv_sphToAff₄ S)).trans (ptA1Iso_punctured S 3)

/-! ## The cofibre of the Hopf map -/

/-- The space `𝔸⁸` of the pairs of quaternions is contractible. -/
theorem a1Contr_quatP₂ : A1Contr (quatP₂ S) := by
  let s : ptP S ⟶ quatP₂ S :=
    { app := fun V ↦ TypeCat.ofHom fun _ ↦ (0 : Quat (Fun V.unop) × Quat (Fun V.unop))
      naturality := fun _ _ g ↦ typ_ext fun _ ↦
        Prod.ext (map_zero₂ (pull g.unop)).symm (map_zero₂ (pull g.unop)).symm }
  let K : timesLine (quatP₂ S) ⟶ quatP₂ S :=
    { app := fun V ↦ TypeCat.ofHom fun a ↦
        ((a.2 • a.1.1, a.2 • a.1.2) : Quat (Fun V.unop) × Quat (Fun V.unop))
      naturality := fun _ _ g ↦ typ_ext fun a ↦
        Prod.ext (map_smul₂ (pull g.unop) a.2 a.1.1).symm
          (map_smul₂ (pull g.unop) a.2 a.1.2).symm }
  refine (isA1Equiv_of_lineRetract s (toPtP (quatP₂ S)) rfl K ?_ ?_).2
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun a ↦ ?_)
    change ((((0 : ℤ) : Fun V.unop) • a.1, ((0 : ℤ) : Fun V.unop) • a.2) :
      Quat (Fun V.unop) × Quat (Fun V.unop)) = 0
    rw [Int.cast_zero, zero_smul, zero_smul]
    rfl
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun a ↦ ?_)
    change ((((1 : ℤ) : Fun V.unop) • a.1, ((1 : ℤ) : Fun V.unop) • a.2) :
      Quat (Fun V.unop) × Quat (Fun V.unop)) = _
    rw [Int.cast_one, one_smul, one_smul]
    rfl

/-- *The homotopy cofibre of the Hopf map*: the pushout of `𝔸⁸ ⟵ {det u + det v = 1} ⟶ Q₄`. The
first map is injective and `𝔸⁸` is contractible (`a1Contr_quatP₂`). -/
def hopfCofibre₄ : Pts S := pushout (sphIncl₄ S) (hopf₄ S)

/-- The pushouts of `𝔸⁸ ⟵ {det u + det v = 1} ⟶ Y` along homotopic maps are equivalent. -/
lemma a1Iso_pushout_atInt₄ {Y : Pts S} (H : timesLine (sphP₄ S) ⟶ Y) (a : ℤ) {q : sphP₄ S ⟶ Y}
    (h : atInt (sphP₄ S) a ≫ H = q) :
    A1Iso (dis.obj (pushout (sphIncl₄ S) q)) (dis.obj (pushout (timesLineMap (sphIncl₄ S)) H)) := by
  subst h
  exact .of_equiv _ (isA1Equiv_pushoutMap (sphIncl₄_injective S)
    (fun V _ _ h ↦ Prod.ext (sphIncl₄_injective S V (congrArg (fun t ↦ t.1) h))
      (congrArg (fun t ↦ t.2) h))
    (isA1Equiv_atInt (sphP₄ S) a) (isA1Equiv_atInt (quatP₂ S) a) (c := 𝟙 Y)
    (isA1Equiv_of_isIso (dis.map (𝟙 Y))) rfl (Category.comp_id _))

/-- *The quaternionic projective plane is the homotopy cofibre of the quaternionic Hopf map*, over
every scheme `S`, by a zigzag of A¹-equivalences. -/
theorem quaternionicPlane_hopf : A1Iso (dis.obj (hopfCofibre₄ S)) (dis.obj (hp2P S)) := by
  -- the line in the complement of the pole
  have h₁ : A1Iso (dis.obj (hopfCofibre₄ S))
      (dis.obj (pushout (sphIncl₄ S) (hopf₄ S ≫ quadricToHPole S))) :=
    .of_equiv _ (isA1Equiv_pushoutMap (sphIncl₄_injective S) (sphIncl₄_injective S)
      (a := 𝟙 _) (b := 𝟙 _) (isA1Equiv_of_isIso (dis.map (𝟙 _)))
      (isA1Equiv_of_isIso (dis.map (𝟙 _))) (isA1Equiv_quadricToHPole S)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.id_comp _).symm)
  -- the homotopy
  have h₂ := a1Iso_pushout_atInt₄ S (hopfHomotopy₄ S) 0 (atInt_zero_hopfHomotopy₄ S)
  have h₃ := a1Iso_pushout_atInt₄ S (hopfHomotopy₄ S) 1 (atInt_one_hopfHomotopy₄ S)
  -- the projection to `𝔸⁴`
  have hb : IsA1Equiv (dis.map (quatToAff S)) := by
    have e : quatToAff S ≫ toPtP (aff4 S) = toPtP (quatP₂ S) := rfl
    refine .of_postcomp (a1Contr_aff4 S) ?_
    rw [← Functor.map_comp, e]
    exact a1Contr_quatP₂ S
  have h₄ : A1Iso (dis.obj (pushout (sphIncl₄ S) (sphToAff₄ S ≫ attach₄ S)))
      (dis.obj (pushout (puncturedIncl₄ S) (attach₄ S))) :=
    .of_equiv _ (isA1Equiv_pushoutMap (sphIncl₄_injective S) (puncturedIncl₄_injective S)
      (isA1Equiv_sphToAff₄ S) hb (c := 𝟙 _) (isA1Equiv_of_isIso (dis.map (𝟙 _))) rfl
      (Category.comp_id _))
  have := isIso_hpToTri S
  exact h₁.trans (h₂.trans (h₃.symm.trans (h₄.trans ((A1Iso.of_equiv _ (isA1Equiv_hp2 S)).trans
    (.of_equiv _ (isA1Equiv_of_isIso (dis.map (inv (hpToTri S)))))))))

end AtlasOfSpheres.OP2.Symplectic

end
