import AtlasOfSpheres.Theory.Motivic.AffineFibres

/-!
# The split octonions of norm one

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Over every scheme `S`:

* `unitPre S` is the pointed presheaf of the split octonions of norm one;
* `ptA1Iso_unit`: this is the motivic sphere `S^{7,4}`, by a zigzag of pointed A¹-equivalences;
* `joinPt u v s` and `suspPt w s`, for `s` in `𝔸³`: explicit points of the quadric `N u + N v = 1`
  and of `Q₈`, which join `(u, 0)` to `(0, v)` and the two points of `Q₈` with
  `x = y = 0`, where `z = 0` and `z = -1`;
* `hopfQuadric_joinPt`: on the diagonal `s = (t, t, t)` the octonionic Hopf map takes `joinPt u v s`
  to `suspPt (u v) s`. For other `s` this is false in general.

The formulas: for a matrix `((p₁, -q₁), (q₂, p₂))` of determinant one let `P = diag (p₁, p₂)` and
`Q = diag (q₁, q₂)` in the diagonal of the Zorn matrices. Then `joinPt` is
`(u P, conj u ((u v) Q))` and `suspPt` has the octonion coordinate `conj (w (P Q))` and
`z = -N Q`, so `1 + z = N P`. The matrix is the product of three elementary ones with the
entries `-s₁, s₂, -s₃`; for equal `sᵢ` its diagonal is scalar.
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

/-- The coordinates of an octonion in the isotropic subspace `a = 0`, `w = 0`. -/
def halfCrd (c : Octonion R) : Fin 4 → R := ![c.b, -c.v 0, -c.v 1, -c.v 2]

/-- The dual coordinates. -/
def halfDual (c : Octonion R) : Fin 4 → R := ![c.a, c.w 0, c.w 1, c.w 2]

/-- The octonion with given coordinates. -/
def ofHalf (x y : Fin 4 → R) : Octonion R := ⟨y 0, x 0, ![-x 1, -x 2, -x 3], ![y 1, y 2, y 3]⟩

lemma halfCrd_dot (c : Octonion R) : halfCrd c ⬝ᵥ halfDual c = Octonion.norm c := by
  rw [dotProduct, Fin.sum_univ_four, Octonion.norm_def, dotProduct, Fin.sum_univ_three]
  change c.b * c.a + -c.v 0 * c.w 0 + -c.v 1 * c.w 1 + -c.v 2 * c.w 2 = _
  ring

lemma halfCrd_ofHalf (x y : Fin 4 → R) : halfCrd (ofHalf x y) = x := by
  funext i
  fin_cases i <;> first | rfl | exact neg_neg _

lemma halfDual_ofHalf (x y : Fin 4 → R) : halfDual (ofHalf x y) = y := by
  funext i
  fin_cases i <;> rfl

lemma norm_ofHalf (x y : Fin 4 → R) : Octonion.norm (ofHalf x y) = x ⬝ᵥ y := by
  rw [← halfCrd_dot, halfCrd_ofHalf, halfDual_ofHalf]

lemma half_ext {c d : Octonion R} (h : halfCrd c = halfCrd d) (h' : halfDual c = halfDual d) :
    c = d := by
  refine Octonion.ext (congrFun h' 0) (congrFun h 0) (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · fin_cases i
    exacts [neg_injective (congrFun h 1), neg_injective (congrFun h 2),
      neg_injective (congrFun h 3)]
  · fin_cases i
    exacts [congrFun h' 1, congrFun h' 2, congrFun h' 3]

lemma map_halfCrd (f : R →+* T) (c : Octonion R) :
    halfCrd (Octonion.map f c) = fun i ↦ f (halfCrd c i) := by
  funext i
  fin_cases i <;> simp [halfCrd]

lemma map_halfDual (f : R →+* T) (c : Octonion R) :
    halfDual (Octonion.map f c) = fun i ↦ f (halfDual c i) := by
  funext i
  fin_cases i <;> rfl

lemma halfCrd_one : halfCrd (1 : Octonion R) = Pi.single 0 1 := by
  funext i
  fin_cases i <;> simp [halfCrd]

/-- The octonion with the diagonal `(p, q)`. -/
def diagOct (p q : R) : Octonion R := ⟨p, q, 0, 0⟩

lemma norm_diagOct (p q : R) : Octonion.norm (diagOct p q) = p * q := by
  simp [diagOct, Octonion.norm_def]

lemma diagOct_mul (p q p' q' : R) : diagOct p q * diagOct p' q' = diagOct (p * p') (q * q') := by
  refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [diagOct]

lemma diagOct_scalar (p : R) : diagOct p p = p • (1 : Octonion R) := by
  refine Octonion.ext ?_ ?_ ?_ ?_ <;> simp [diagOct]

lemma map_diagOct (f : R →+* T) (p q : R) :
    Octonion.map f (diagOct p q) = diagOct (f p) (f q) := by
  refine Octonion.ext rfl rfl (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> simp [diagOct]

/-- Right multiplication with a diagonal octonion scales the coordinates of `halfCrd`. -/
lemma halfCrd_mul_diag (c : Octonion R) (p q : R) : halfCrd (c * diagOct p q) = q • halfCrd c := by
  funext i
  fin_cases i <;> simp [halfCrd, diagOct, mul_comm]

/-- The four entries of the product of elementary matrices, `(p₁, p₂, q₁, q₂)`. -/
def sP₁ (s : R × R × R) : R := 1 - s.1 * s.2.1
/-- The entry `p₂`. -/
def sP₂ (s : R × R × R) : R := 1 - s.2.1 * s.2.2
/-- The entry `q₁`. -/
def sQ₁ (s : R × R × R) : R := s.1 + s.2.2 * (1 - s.1 * s.2.1)
/-- The entry `q₂`. -/
def sQ₂ (s : R × R × R) : R := s.2.1

/-- The determinant is one. -/
lemma s_det (s : R × R × R) : sP₁ s * sP₂ s + sQ₁ s * sQ₂ s = 1 := by
  simp only [sP₁, sP₂, sQ₁, sQ₂]
  ring

/-- The image of a parameter under a ring map. -/
def sMap (f : R →+* T) (s : R × R × R) : T × T × T := (f s.1, f s.2.1, f s.2.2)

lemma map_sP₁ (f : R →+* T) (s : R × R × R) : f (sP₁ s) = sP₁ (sMap f s) := by simp [sP₁, sMap]
lemma map_sP₂ (f : R →+* T) (s : R × R × R) : f (sP₂ s) = sP₂ (sMap f s) := by simp [sP₂, sMap]
lemma map_sQ₁ (f : R →+* T) (s : R × R × R) : f (sQ₁ s) = sQ₁ (sMap f s) := by simp [sQ₁, sMap]
lemma map_sQ₂ (f : R →+* T) (s : R × R × R) : f (sQ₂ s) = sQ₂ (sMap f s) := rfl

/-- The first octonion of `joinPt`. -/
def joinU (u : Octonion R) (s : R × R × R) : Octonion R := u * diagOct (sP₁ s) (sP₂ s)

/-- The second octonion of `joinPt`. -/
def joinV (u v : Octonion R) (s : R × R × R) : Octonion R :=
  Octonion.conj u * ((u * v) * diagOct (sQ₁ s) (sQ₂ s))

lemma norm_join {u v : Octonion R} (hu : Octonion.norm u = 1) (hv : Octonion.norm v = 1)
    (s : R × R × R) : Octonion.norm (joinU u s) + Octonion.norm (joinV u v s) = 1 := by
  rw [joinU, joinV, Octonion.norm_mul, Octonion.norm_mul, Octonion.norm_mul, Octonion.norm_mul,
    Octonion.norm_conj, hu, hv, norm_diagOct, norm_diagOct]
  linear_combination s_det s

/-- The point of the quadric `N u + N v = 1` with the parameters `u`, `v`, `s`. -/
def joinPt (u v : Octonion R) (s : R × R × R) : Octonion R × Octonion R := (joinU u s, joinV u v s)

lemma map_joinPt (f : R →+* T) (u v : Octonion R) (s : R × R × R) :
    (Octonion.map f (joinPt u v s).1, Octonion.map f (joinPt u v s).2) =
      joinPt (Octonion.map f u) (Octonion.map f v) (sMap f s) := by
  refine Prod.ext ?_ ?_
  · change Octonion.map f (u * _) = _ * _
    rw [map_mul, map_diagOct, map_sP₁, map_sP₂]
  · change Octonion.map f (Octonion.conj u * ((u * v) * _)) = Octonion.conj _ * ((_ * _) * _)
    rw [map_mul, map_mul, map_mul, conj_map, map_diagOct, map_sQ₁, map_sQ₂]

lemma joinV_of_one {u v : Octonion R} (hu : Octonion.norm u = 1) {s : R × R × R}
    (h₁ : sQ₁ s = 1) (h₂ : sQ₂ s = 1) : joinV u v s = v := by
  rw [joinV, h₁, h₂, diagOct_scalar, one_smul, mul_one, Octonion.conj_mul_mul, hu, one_smul]

lemma joinPt_zero (u v : Octonion R) : joinPt u v (0, 0, 0) = (u, 0) := by
  refine Prod.ext ?_ ?_
  · simp [joinPt, joinU, sP₁, sP₂, diagOct_scalar]
  · simp [joinPt, joinV, sQ₁, sQ₂, diagOct_scalar]

lemma joinPt_one {u : Octonion R} (hu : Octonion.norm u = 1) (v : Octonion R) :
    joinPt u v (1, 1, 1) = (0, v) := by
  refine Prod.ext ?_ (joinV_of_one hu (by simp [sQ₁]) rfl)
  simp [joinPt, joinU, sP₁, sP₂, diagOct_scalar]

/-- The point of `Q₈` with the octonion `x` and the last coordinate `z`. -/
def quadOf (x : Octonion R) (z : R) (h : Octonion.norm x = -z * (1 + z)) : Quadric R 4 :=
  ⟨(![x.a, x.v 0, x.v 1, x.v 2], ![-x.b, x.w 0, x.w 1, x.w 2], z), by
    rw [Octonion.norm_def, dotProduct, Fin.sum_univ_three] at h
    rw [dotProduct, Fin.sum_univ_four]
    change x.a * -x.b + x.v 0 * x.w 0 + x.v 1 * x.w 1 + x.v 2 * x.w 2 = _
    linear_combination -h⟩

lemma quadOf_congr {x x' : Octonion R} {z z' : R} (hx : x = x') (hz : z = z')
    (h : Octonion.norm x = -z * (1 + z)) (h' : Octonion.norm x' = -z' * (1 + z')) :
    quadOf x z h = quadOf x' z' h' := by
  subst hx hz
  rfl

lemma map_quadOf (f : R →+* T) (x : Octonion R) (z : R) (h : Octonion.norm x = -z * (1 + z))
    (h' : Octonion.norm (Octonion.map f x) = -f z * (1 + f z)) :
    quadricMap f (quadOf x z h) = quadOf (Octonion.map f x) (f z) h' := by
  refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) rfl))
  · fin_cases i <;> rfl
  · fin_cases i
    · exact map_neg f _
    all_goals rfl

lemma hopf_norm {u v : Octonion R} (h : Octonion.norm u + Octonion.norm v = 1) :
    Octonion.norm (Octonion.conj (u * v)) = - -Octonion.norm v * (1 + -Octonion.norm v) := by
  rw [Octonion.norm_conj, Octonion.norm_mul]
  linear_combination Octonion.norm v * h

lemma hopfQuadric_eq (u v : Octonion R) (h : Octonion.norm u + Octonion.norm v = 1) :
    hopfQuadric u v h = quadOf (Octonion.conj (u * v)) (-Octonion.norm v) (hopf_norm h) := rfl

/-- The octonion of `suspPt`. -/
def suspX (w : Octonion R) (s : R × R × R) : Octonion R :=
  Octonion.conj (w * (diagOct (sP₁ s) (sP₂ s) * diagOct (sQ₁ s) (sQ₂ s)))

lemma norm_suspX {w : Octonion R} (hw : Octonion.norm w = 1) (s : R × R × R) :
    Octonion.norm (suspX w s) = - -(sQ₁ s * sQ₂ s) * (1 + -(sQ₁ s * sQ₂ s)) := by
  rw [suspX, Octonion.norm_conj, Octonion.norm_mul, Octonion.norm_mul, hw, norm_diagOct,
    norm_diagOct]
  linear_combination (sQ₁ s * sQ₂ s) * s_det s

/-- The point of `Q₈` with the parameters `w`, `s`. -/
def suspPt (w : Octonion R) (hw : Octonion.norm w = 1) (s : R × R × R) : Quadric R 4 :=
  quadOf (suspX w s) (-(sQ₁ s * sQ₂ s)) (norm_suspX hw s)

lemma map_suspPt (f : R →+* T) (w : Octonion R) (hw : Octonion.norm w = 1)
    (hw' : Octonion.norm (Octonion.map f w) = 1) (s : R × R × R) :
    quadricMap f (suspPt w hw s) = suspPt (Octonion.map f w) hw' (sMap f s) := by
  have e : Octonion.map f (suspX w s) = suspX (Octonion.map f w) (sMap f s) := by
    rw [suspX, suspX, ← conj_map, map_mul (Octonion.map f), map_mul (Octonion.map f),
      map_diagOct, map_diagOct, map_sP₁, map_sP₂,
      map_sQ₁, map_sQ₂]
  have e' : f (-(sQ₁ s * sQ₂ s)) = -(sQ₁ (sMap f s) * sQ₂ (sMap f s)) := by
    rw [map_neg, map_mul, map_sQ₁, map_sQ₂]
  refine (map_quadOf f _ _ _ ?_).trans (quadOf_congr e e' _ _)
  rw [e, e']
  exact norm_suspX hw' _

/-- *The Hopf map on the diagonal.* -/
theorem hopfQuadric_joinPt {u v : Octonion R} (hu : Octonion.norm u = 1) (hv : Octonion.norm v = 1)
    (huv : Octonion.norm (u * v) = 1) (t : R) :
    hopfQuadric (joinPt u v (t, t, t)).1 (joinPt u v (t, t, t)).2 (norm_join hu hv _) =
      suspPt (u * v) huv (t, t, t) := by
  have hP : diagOct (sP₁ (t, t, t)) (sP₂ (t, t, t)) = (1 - t * t) • (1 : Octonion R) :=
    diagOct_scalar _
  refine (hopfQuadric_eq _ _ _).trans
    (quadOf_congr (congrArg Octonion.conj ?_) (congrArg Neg.neg ?_) _ _)
  · change (u * _) * (Octonion.conj u * ((u * v) * _)) = (u * v) * (_ * _)
    rw [hP, mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc, one_mul, mul_smul_comm]
    congr 1
    have k := Octonion.conj_mul_mul (Octonion.conj u) ((u * v) * diagOct (sQ₁ (t, t, t))
      (sQ₂ (t, t, t)))
    rwa [Octonion.conj_conj, Octonion.norm_conj, hu, one_smul] at k
  · change Octonion.norm (Octonion.conj u * ((u * v) * _)) = _
    rw [Octonion.norm_mul, Octonion.norm_mul, Octonion.norm_conj, hu, huv, norm_diagOct, one_mul,
      one_mul]

/-- The first coordinates of `suspPt`. -/
lemma suspPt_x (w : Octonion R) (hw : Octonion.norm w = 1) (s : R × R × R) :
    (suspPt w hw s).1.1 = (sP₂ s * sQ₂ s) • halfCrd w := by
  have k (y : Octonion R) : ![(Octonion.conj y).a, (Octonion.conj y).v 0, (Octonion.conj y).v 1,
      (Octonion.conj y).v 2] = halfCrd y := by
    funext i
    fin_cases i <;> simp [halfCrd]
  rw [← halfCrd_mul_diag w (sP₁ s * sQ₁ s), ← diagOct_mul]
  exact k _

lemma suspPt_zero (w : Octonion R) (hw : Octonion.norm w = 1) :
    suspPt w hw (0, 0, 0) = ⟨(0, 0, 0), by simp⟩ := by
  refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_))
  · fin_cases i <;> simp [suspPt, quadOf, suspX, sQ₁, sQ₂, diagOct_scalar]
  · fin_cases i <;> simp [suspPt, quadOf, suspX, sQ₁, sQ₂, diagOct_scalar]
  · simp [suspPt, quadOf, sQ₁, sQ₂]

lemma suspPt_one (w : Octonion R) (hw : Octonion.norm w = 1) :
    suspPt w hw (1, 1, 1) = quadricPoint R 4 := by
  refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_))
  · fin_cases i <;> simp [suspPt, quadOf, suspX, sP₁, sP₂, diagOct_scalar, quadricPoint]
  · fin_cases i <;> simp [suspPt, quadOf, suspX, sP₁, sP₂, diagOct_scalar, quadricPoint]
  · simp [suspPt, quadOf, sQ₁, sQ₂, quadricPoint]

end Algebra

/-! ## The sphere -/

variable (S : Scheme.{u})

/-- The presheaf of octonions. -/
def octOne : Pts S where
  obj V := Octonion (Fun V.unop)
  map g := TypeCat.ofHom (Octonion.map (pull g.unop))
  map_id V := typ_ext fun p : Octonion (Fun V.unop) ↦ by
    have h : pull (𝟙 V.unop) = RingHom.id _ := RingHom.ext pull_id
    change Octonion.map (pull (𝟙 V.unop)) p = p
    rw [h, oct_map_id]
  map_comp {U _ _} g h := typ_ext fun p : Octonion (Fun U.unop) ↦ by
    have e : pull (h.unop ≫ g.unop) = (pull h.unop).comp (pull g.unop) :=
      RingHom.ext (pull_comp _ _)
    change Octonion.map (pull (h.unop ≫ g.unop)) p =
      Octonion.map (pull h.unop) (Octonion.map (pull g.unop) p)
    rw [e, oct_map_map]

/-- *The split octonions of norm one*, pointed at `1`. -/
def unitPre : (SmFtSite S)ᵒᵖ ⥤ Pointed.{u} where
  obj V := Pointed.of (⟨1, Octonion.norm_one⟩ :
    {c : Octonion (Fun V.unop) // Octonion.norm c = 1})
  map g := ⟨fun c ↦ ⟨(octOne S).map g c.1, by
      change Octonion.norm (Octonion.map _ _) = 1
      rw [norm_map', c.2, map_one]⟩, Subtype.ext (map_one (Octonion.map _))⟩
  map_id V := Pointed.Hom.ext (funext fun c ↦ Subtype.ext
    (Functor.map_id_apply (octOne S) V c.1))
  map_comp g h := Pointed.Hom.ext (funext fun c ↦ Subtype.ext
    (Functor.map_comp_apply (octOne S) g h c.1))

/-- The presheaf of sets of the octonions of norm one. -/
abbrev unitP : Pts S := unitPre S ⋙ CategoryTheory.forget Pointed.{u}

variable {S} in
/-- The octonion. -/
abbrev uo {V : (SmFtSite S)ᵒᵖ} (c : (unitP S).obj V) : Octonion (Fun V.unop) := c.1

variable {S} in
/-- Its norm is one. -/
lemma uo_norm {V : (SmFtSite S)ᵒᵖ} (c : (unitP S).obj V) : Octonion.norm (uo c) = 1 := c.2

/-- The projection of the octonions of norm one to `𝔸⁴ ∖ 0`, pointed. -/
def unitToAffPre : unitPre S ⟶ nz S 3 where
  app V := ⟨fun c : (unitP S).obj V ↦ ⟨halfCrd (uo c),
    nz_of_dot ((halfCrd_dot (uo c)).trans (uo_norm c))⟩, Subtype.ext halfCrd_one⟩
  naturality _ _ g := Pointed.Hom.ext (funext fun c : (unitP S).obj _ ↦ Subtype.ext
    (map_halfCrd (pull g.unop) (uo c)))

/-- The projection of the octonions of norm one to `𝔸⁴ ∖ 0`. -/
abbrev unitToAff : unitP S ⟶ nz S 3 ⋙ CategoryTheory.forget Pointed.{u} :=
  Functor.whiskerRight (unitToAffPre S) (CategoryTheory.forget Pointed.{u})

theorem isA1Equiv_unitToAff : IsA1Equiv (dis.map (unitToAff S)) := by
  refine isA1Equiv_of_pairing (m := 0) (unitToAff S) (𝟙 _) (fun V c ↦ halfDual (uo c))
    (fun _ _ ↦ Fin.elim0) (fun _ _ _ ↦ 1) (fun k c ↦ map_halfDual (pull k.unop) (uo c))
    (fun _ _ ↦ funext fun i ↦ i.elim0) (fun k _ _ ↦ (map_one (pull k.unop)).symm)
    (fun V c ↦ (halfCrd_dot (uo c)).trans (uo_norm c)) (fun V c d h h' _ ↦ ?_) fun V b y _ h ↦ ?_
  · exact Subtype.ext (half_ext (congrArg Subtype.val h) h')
  · exact ⟨⟨ofHalf (crd b) y, (norm_ofHalf _ _).trans h⟩, Subtype.ext (halfCrd_ofHalf _ _),
      halfDual_ofHalf _ _, funext fun i ↦ i.elim0⟩

/-- *The split octonions of norm one are the motivic sphere* `S^{7,4}`. -/
theorem ptA1Iso_unit : PtA1Iso (unitPre S ⋙ discretePointedSSet) (motSphereFt S 3 4) :=
  (PtA1Iso.of_equiv (Functor.whiskerRight (unitToAffPre S) discretePointedSSet)
    (isA1Equiv_unitToAff S)).trans (ptA1Iso_punctured S 3)

end AtlasOfSpheres.OP2.Symplectic

end
