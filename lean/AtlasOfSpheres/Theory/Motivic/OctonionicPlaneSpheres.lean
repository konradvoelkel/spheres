import AtlasOfSpheres.Theory.Motivic.QuadricSphere
import AtlasOfSpheres.Theory.Motivic.OctonionicPlaneCells
import AtlasOfSpheres.Theory.Motivic.SymplecticPlaneAlbert
import AtlasOfSpheres.Theory.Motivic.SplitCayleyPlaneSpaces

/-!
# The split octonionic plane is a cofibre of a map from `S^{15,8}` to `S^{8,4}`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Main result: `octonionicPlane_spheres`. Over every scheme `S`:

* `𝔸⁸ ∖ 0` is the motivic sphere `S^{15,8}`, and the split quadric `Q₈` is `S^{8,4}`, both by
  zigzags of pointed A¹-equivalences;
* `quadricToPole S` is an A¹-equivalence from `Q₈` to the complement `polePart S` of the pole;
* the plane is the pushout of `𝔸⁸ ⟵ 𝔸⁸ ∖ 0 ⟶ polePart S` up to an A¹-equivalence, where the second
  map is `attach S`; the first map is injective, so this is the homotopy pushout;
* `𝔸⁸` is A¹-equivalent to the point, so the plane is the homotopy cofibre of `attach S`.

`planeIsoOP2`: the plane `planeP S` is the motivic space `op2Space S` of the rank-one elements of
trace one in the split Albert algebra.

The file does not compare `attach S` with the Hopf map, and it does not say which base point of
`polePart S` it preserves: the cofibre is that of an unpointed map.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh

noncomputable section

namespace AtlasOfSpheres.OP2.Symplectic

open Punctured QuadricSphere

variable (S : Scheme.{u})

variable {S} in
/-- A map of presheaves of sets that is bijective on all points is an isomorphism. -/
lemma isIso_of_bijective {F G : Pts S} (f : F ⟶ G) (h : ∀ V, Function.Bijective (f.app V)) :
    IsIso f := by
  have (V : (SmFtSite S)ᵒᵖ) : IsIso (f.app V) := (isIso_iff_bijective _).2 (h V)
  exact NatIso.isIso_of_isIso_app f

/-! ## The plane in the Albert algebra -/

lemma map_toAlbert {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T) (y : Tri R) :
    toAlbert (y.map f).1 (y.map f).2.1 (y.map f).2.2 = OP2.map f (toAlbert y.1 y.2.1 y.2.2) := by
  refine TauCeti.AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · fin_cases i <;> rfl
  · fin_cases i <;> refine TauCeti.Octonion.ext ?_ ?_ (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;>
      first
        | (fin_cases j <;> simp [toAlbert, Tri.map, Biv.map, Vec.map])
        | simp [toAlbert, Tri.map, Biv.map, Vec.map]

/-- The points of the plane in symplectic coordinates and in the split Albert algebra. -/
def planeToOP2 : planeP S ⟶ pointsPre (op2Condition S) ⋙ CategoryTheory.forget Pointed.{u} where
  app V := TypeCat.ofHom fun y ↦
    ⟨toAlbert y.1.1 y.1.2.1 y.1.2.2, IsPlane.isRankOne (R := Fun V.unop) y.2⟩
  naturality _ _ g := typ_ext fun y ↦ Subtype.ext (map_toAlbert (pull g.unop) y.1)

/-- *The plane in symplectic coordinates is the plane `OP²` of rank-one elements of trace one in the
split Albert algebra.* -/
theorem isIso_planeToOP2 : IsIso (planeToOP2 S) := by
  refine isIso_of_bijective _ fun V ↦ ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
  · exact Subtype.ext (albertEquiv.injective (congrArg (fun t ↦ t.1) h))
  · have e : toAlbert (bivOf y.1) (nOf y.1) (wOf y.1) = y.1 := toAlbert_of y.1
    refine ⟨⟨(bivOf y.1, nOf y.1, wOf y.1), isPlane_of_isRankOne ?_⟩, Subtype.ext e⟩
    rw [e]
    exact y.2

/-- The plane, as the motivic space `op2Space S`. -/
def planeIsoOP2 : dis.obj (planeP S) ≅ (MotSpaceFtOn.forget S).obj (op2Space S) :=
  haveI := isIso_planeToOP2 S
  dis.mapIso (asIso (planeToOP2 S))

/-! ## The line is the quadric -/

/-- The equation of the quadric in the coordinates of the octonionic line. -/
lemma quadric_eq {R : Type*} [CommRing R] (p : Quadric R 4) :
    -p.1.2.2 * (1 + p.1.2.2) - p.1.1 1 * -p.1.2.1 1 + p.1.2.1 2 * p.1.1 2 =
      p.1.2.1 3 * -p.1.1 3 - -p.1.2.1 0 * -p.1.1 0 := by
  have h : p.1.1 ⬝ᵥ p.1.2.1 = p.1.2.2 * (1 + p.1.2.2) := p.2
  rw [dotProduct, Fin.sum_univ_four] at h
  linear_combination h

/-- The point of the octonionic line with given coordinates. In the split Albert algebra it is the
matrix with diagonal `(0, -z, 1 + z)` and the single octonion
`(x₀, -y₀, (x₁, x₂, x₃), (y₁, y₂, y₃))` (`toAlbert_lineOfQuadric`). -/
def lineOfQuadric {R : Type u} [CommRing R] (p : Quadric R 4) : Tri R :=
  (Biv.ofK (-p.1.2.2) (p.1.1 1) (p.1.2.1 2) (p.1.1 2) (-p.1.2.1 1) (1 + p.1.2.2),
    ⟨p.1.2.1 3, -p.1.2.1 0, 0, 0, 0, 0⟩, ⟨-p.1.1 0, -p.1.1 3, 0, 0, 0, 0⟩)

lemma toAlbert_lineOfQuadric {R : Type u} [CommRing R] (p : Quadric R 4) :
    toAlbert (lineOfQuadric p).1 (lineOfQuadric p).2.1 (lineOfQuadric p).2.2 =
      ⟨![0, -p.1.2.2, 1 + p.1.2.2], ![⟨p.1.1 0, -p.1.2.1 0, ![p.1.1 1, p.1.1 2, p.1.1 3],
        ![p.1.2.1 1, p.1.2.1 2, p.1.2.1 3]⟩, 0, 0]⟩ := by
  refine TauCeti.AlbertAlgebra.ext rfl (funext fun i ↦ ?_)
  fin_cases i <;> refine TauCeti.Octonion.ext ?_ ?_ (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;>
    first
      | (fin_cases j <;> simp [toAlbert, lineOfQuadric, Biv.ofK])
      | simp [toAlbert, lineOfQuadric, Biv.ofK]

lemma lineOfQuadric_mem {R : Type u} [CommRing R] (p : Quadric R 4) :
    IsPlane (lineOfQuadric p).1 (lineOfQuadric p).2.1 (lineOfQuadric p).2.2 ∧
      OnLine (lineOfQuadric p) :=
  line_of_eqs (by ring) (quadric_eq p)

lemma map_lineOfQuadric {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T) (p : Quadric R 4) :
    lineOfQuadric (quadricMap f p) = (lineOfQuadric p).map f := by
  refine Prod.ext (Biv.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    (Prod.ext (Vec.ext ?_ ?_ ?_ ?_ ?_ ?_) (Vec.ext ?_ ?_ ?_ ?_ ?_ ?_)) <;>
  simp [lineOfQuadric, quadricMap, Tri.map, Biv.map, Biv.ofK, Vec.map]

/-- The quadric `Q₈` as the octonionic line. -/
def quadricToLine : Qp S 3 ⟶ (linePart S).pts where
  app V := TypeCat.ofHom fun p ↦
    ⟨⟨lineOfQuadric (R := Fun V.unop) p, (lineOfQuadric_mem p).1⟩, (lineOfQuadric_mem p).2⟩
  naturality _ _ g := typ_ext fun p ↦ Subtype.ext (Subtype.ext (map_lineOfQuadric (pull g.unop) p))

theorem isIso_quadricToLine : IsIso (quadricToLine S) := by
  refine isIso_of_bijective _ fun V ↦ ⟨fun p q h ↦ ?_, fun y ↦ ?_⟩
  · have h' : lineOfQuadric (R := Fun V.unop) p = lineOfQuadric q := congrArg (fun t ↦ t.1.1) h
    refine q_ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) ?_
    · fin_cases i
      · exact neg_injective (congrArg (fun t ↦ t.2.2.x1) h')
      · exact congrArg (fun t ↦ t.1.a35) h'
      · exact congrArg (fun t ↦ t.1.a45) h'
      · exact neg_injective (congrArg (fun t ↦ t.2.2.x2) h')
    · fin_cases i
      · exact neg_injective (congrArg (fun t ↦ t.2.1.x2) h')
      · exact neg_injective (congrArg (fun t ↦ t.1.a46) h')
      · exact congrArg (fun t ↦ t.1.a36) h'
      · exact congrArg (fun t ↦ t.2.1.x1) h'
    · exact neg_injective (congrArg (fun t ↦ t.1.a34) h')
  · let z : Tri (Fun V.unop) := y.1.1
    have hl : OnLine z := y.2
    have hp : IsPlane z.1 z.2.1 z.2.2 := y.1.2
    obtain ⟨h₁, h₂⟩ := line_eqs hl hp
    have hn := eq_inH hl.hn
    have hw := eq_inH hl.hw
    have hA := eq_ofK hl.h₁ hl.h₂
    have h₃ : z.1.pfK = z.2.1.x1 * z.2.2.x2 - z.2.1.x2 * z.2.2.x1 := by
      rw [h₂, hn, hw]
      simp only [Vec.form]
      ring
    refine ⟨mkQ ![-z.2.2.x1, z.1.a35, z.1.a45, -z.2.2.x2] ![-z.2.1.x2, -z.1.a46, z.1.a36, z.2.1.x1]
      (-z.1.a34) ?_, Subtype.ext (Subtype.ext ?_)⟩
    · rw [Biv.pfK] at h₃
      rw [dotProduct, Fin.sum_univ_four]
      change -z.2.2.x1 * -z.2.1.x2 + z.1.a35 * -z.1.a46 + z.1.a45 * z.1.a36 +
        -z.2.2.x2 * z.2.1.x1 = _
      linear_combination h₃ - z.1.a34 * h₁
    · refine Prod.ext (Eq.trans ?_ hA.symm) (Prod.ext (Eq.trans ?_ hn.symm) (Eq.trans ?_ hw.symm))
      · change Biv.ofK (- -z.1.a34) z.1.a35 z.1.a36 z.1.a45 (- -z.1.a46) (1 + -z.1.a34) = _
        rw [neg_neg, neg_neg, show 1 + -z.1.a34 = z.1.a56 by linear_combination -h₁]
      · change (⟨z.2.1.x1, - -z.2.1.x2, 0, 0, 0, 0⟩ : Vec _) = _
        rw [neg_neg]
      · change (⟨- -z.2.2.x1, - -z.2.2.x2, 0, 0, 0, 0⟩ : Vec _) = _
        rw [neg_neg, neg_neg]

/-- The quadric `Q₈` in the complement of the pole. -/
def quadricToPole : Qp S 3 ⟶ (polePart S).pts := quadricToLine S ≫ lineToPole S

theorem isA1Equiv_quadricToPole : IsA1Equiv (dis.map (quadricToPole S)) := by
  have := isIso_quadricToLine S
  rw [quadricToPole, Functor.map_comp]
  exact (isA1Equiv_of_isIso _).comp (isA1Equiv_lineToPole (nisnevichLocal S))

/-! ## The cell -/

/-- The affine space `𝔸⁸`. -/
def aff8 : Pts S where
  obj V := Fin 8 → Fun V.unop
  map g := TypeCat.ofHom fun f i ↦ pull g.unop (f i)
  map_id V := typ_ext fun _ : Fin 8 → Fun V.unop ↦ funext fun _ ↦ pull_id (U := V.unop) _
  map_comp {U _ _} g h := typ_ext fun _ : Fin 8 → Fun U.unop ↦
    funext fun _ ↦ pull_comp h.unop g.unop _

/-- `𝔸⁸ ∖ 0` in `𝔸⁸`. -/
def puncturedIncl : nz S 7 ⋙ CategoryTheory.forget Pointed.{u} ⟶ aff8 S where
  app _ := TypeCat.ofHom fun x ↦ crd x
  naturality _ _ _ := rfl

/-- `𝔸⁸` is contractible. -/
theorem a1Contr_aff8 : A1Contr (aff8 S) := by
  let s : ptP S ⟶ aff8 S :=
    { app := fun V ↦ TypeCat.ofHom fun _ ↦ (0 : Fin 8 → Fun V.unop)
      naturality := fun _ _ g ↦ typ_ext fun _ ↦ funext fun _ ↦ (map_zero (pull g.unop)).symm }
  let K : timesLine (aff8 S) ⟶ aff8 S :=
    { app := fun V ↦ TypeCat.ofHom fun a i ↦ a.2 * (a.1 i : Fun V.unop)
      naturality := fun _ _ g ↦ typ_ext fun _ ↦ funext fun _ ↦ (map_mul (pull g.unop) _ _).symm }
  refine (isA1Equiv_of_lineRetract s (toPtP (aff8 S)) rfl K ?_ ?_).2
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun a ↦ funext fun i ↦ ?_)
    change ((0 : ℤ) : Fun V.unop) * _ = 0
    rw [Int.cast_zero, zero_mul]
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun a ↦ funext fun i ↦ ?_)
    change ((1 : ℤ) : Fun V.unop) * _ = _
    rw [Int.cast_one, one_mul]
    rfl

/-- The coordinates of the cell. In the split Albert algebra the point with coordinates `f` has the
diagonal `(1, 0, 0)` and in its first row the octonions `(f₄, 0, (f₅, f₆, f₇), 0)` and
`(f₀, 0, 0, (f₁, f₂, f₃))`. -/
def affToSlice : aff8 S ⟶ sliceP S where
  app V := TypeCat.ofHom fun f : Fin 8 → Fun V.unop ↦
    ⟨(Biv.zero, ⟨0, 0, -f 2, f 1, f 4, f 7⟩, ⟨0, 0, f 5, f 6, f 3, -f 0⟩), ⟨rfl, rfl, rfl⟩, rfl⟩
  naturality _ _ g := typ_ext fun _ ↦ Subtype.ext (Prod.ext (map_bzero (pull g.unop)).symm
    (Prod.ext (Vec.ext (map_zero (pull g.unop)).symm (map_zero (pull g.unop)).symm
      (map_neg (pull g.unop) _).symm rfl rfl rfl)
      (Vec.ext (map_zero (pull g.unop)).symm (map_zero (pull g.unop)).symm rfl rfl rfl
        (map_neg (pull g.unop) _).symm)))

theorem isIso_affToSlice : IsIso (affToSlice S) := by
  refine isIso_of_bijective _ fun V ↦ ⟨fun f f' h ↦ ?_, fun y ↦ ?_⟩
  · have h₁ := congrArg (fun t ↦ t.1.2.1) h
    have h₂ := congrArg (fun t ↦ t.1.2.2) h
    refine funext fun i ↦ ?_
    fin_cases i
    · exact neg_injective (congrArg Vec.x6 h₂)
    · exact congrArg Vec.x4 h₁
    · exact neg_injective (congrArg Vec.x3 h₁)
    · exact congrArg Vec.x5 h₂
    · exact congrArg Vec.x5 h₁
    · exact congrArg Vec.x3 h₂
    · exact congrArg Vec.x4 h₂
    · exact congrArg Vec.x6 h₁
  · let z : Tri (Fun V.unop) := y.1
    refine ⟨![-z.2.2.x6, z.2.1.x4, -z.2.1.x3, z.2.2.x5, z.2.1.x5, z.2.2.x3, z.2.2.x4, z.2.1.x6],
      Subtype.ext (Prod.ext y.2.2.symm (Prod.ext (Eq.trans ?_ y.2.1.hx.symm)
        (Eq.trans ?_ y.2.1.hk.symm)))⟩
    · exact Vec.ext rfl rfl (neg_neg _) rfl rfl rfl
    · exact Vec.ext rfl rfl rfl rfl rfl (neg_neg _)

/-- The cell in the plane. -/
def cell8 : aff8 S ⟶ planeP S := affToSlice S ≫ topCell S

variable {S} in
/-- The cell meets the complement of the pole in `𝔸⁸ ∖ 0`. -/
lemma cell8_mem_iff {V : (SmFtSite S)ᵒᵖ} (f : (aff8 S).obj V) :
    ((polePart S).comap (cell8 S)).mem V f ↔ Nz (V := V.unop) (n := 7) f := by
  refine (topCell_mem_iff ((affToSlice S).app V f)).trans (Iff.trans ?_ nz_iff.symm)
  refine forall_congr' fun x ↦ ?_
  have e : (∃ i, x ∈ V.unop.scheme.basicOpen (f i : Fun V.unop)) ↔
      ¬ ∀ i, valAt (V := V.unop) x (f i) = 0 := by
    simp only [mem_basicOpen_iff_valAt, ne_eq, not_forall]
  rw [e]
  have n (a : Fun V.unop) : valAt (V := V.unop) x (-a) = 0 ↔ valAt x a = 0 := by
    rw [map_neg, neg_eq_zero]
  refine not_congr ⟨fun ⟨h₁, h₂⟩ i ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · fin_cases i
    · exact (n _).1 (congrArg Vec.x6 h₂)
    · exact congrArg Vec.x4 h₁
    · exact (n _).1 (congrArg Vec.x3 h₁)
    · exact congrArg Vec.x5 h₂
    · exact congrArg Vec.x5 h₁
    · exact congrArg Vec.x3 h₂
    · exact congrArg Vec.x4 h₂
    · exact congrArg Vec.x6 h₁
  · exact Vec.ext (map_zero _) (map_zero _) ((n _).2 (h 2)) (h 1) (h 4) (h 7)
  · exact Vec.ext (map_zero _) (map_zero _) (h 5) (h 6) (h 3) ((n _).2 (h 0))

/-- *The attaching map* `𝔸⁸ ∖ 0 ⟶ polePart S`: the cell, away from the origin. -/
def attach : nz S 7 ⋙ CategoryTheory.forget Pointed.{u} ⟶ (polePart S).pts :=
  Part.lift (puncturedIncl S ≫ cell8 S) (polePart S) fun _ x ↦ (cell8_mem_iff _).2 x.2

lemma attach_w : puncturedIncl S ≫ cell8 S = attach S ≫ (polePart S).ι := rfl

/-- `𝔸⁸ ∖ 0` as the part of the cell over the complement of the pole. -/
def puncturedToPart : nz S 7 ⋙ CategoryTheory.forget Pointed.{u} ⟶
    ((polePart S).comap (topCell S)).pts :=
  Part.lift (puncturedIncl S ≫ affToSlice S) _ fun _ x ↦ (cell8_mem_iff _).2 x.2

theorem isIso_puncturedToPart : IsIso (puncturedToPart S) := by
  have hi := isIso_affToSlice S
  have hb (V) : Function.Bijective ((affToSlice S).app V) := (isIso_iff_bijective _).1 inferInstance
  refine isIso_of_bijective _ fun V ↦ ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
  · exact Subtype.ext ((hb V).1 (congrArg (fun t ↦ t.1) h))
  · obtain ⟨f, hf⟩ := (hb V).2 y.1
    refine ⟨⟨f, (cell8_mem_iff f).1 ?_⟩, Subtype.ext hf⟩
    change ((polePart S).comap (topCell S)).mem V ((affToSlice S).app V f)
    rw [hf]
    exact y.2

lemma puncturedToPart_ι : puncturedIncl S ≫ affToSlice S =
    puncturedToPart S ≫ ((polePart S).comap (topCell S)).ι := rfl

lemma puncturedToPart_restr : attach S ≫ 𝟙 _ =
    puncturedToPart S ≫ Part.restr (topCell S) (polePart S) := rfl

/-- *The plane is the pushout of `𝔸⁸ ⟵ 𝔸⁸ ∖ 0 ⟶ polePart S`.* -/
theorem isA1Equiv_plane :
    IsA1Equiv (dis.map (pushout.desc (cell8 S) (polePart S).ι (attach_w S))) := by
  have hi := isIso_affToSlice S
  have ha := isIso_puncturedToPart S
  have m := isA1Equiv_pushoutMap (fun _ _ _ h ↦ Subtype.ext h)
    ((polePart S).comap (topCell S)).ι_injective
    (isA1Equiv_of_isIso (dis.map (puncturedToPart S)))
    (isA1Equiv_of_isIso (dis.map (affToSlice S)))
    (isA1Equiv_of_isIso (dis.map (𝟙 (polePart S).pts)))
    (puncturedToPart_ι S) (puncturedToPart_restr S)
  exact (isA1Equiv_desc_iff (e₁ := puncturedToPart_ι S) (e₂ := puncturedToPart_restr S) m
    (attach_w S) (Part.restr_w (topCell S) (polePart S)) rfl
    (Category.id_comp _).symm).2 (hoCart_topCell (nisnevichLocal S))

/-- *The cells of the split octonionic plane*, over every scheme `S`: the plane is the homotopy
cofibre of a map from `𝔸⁸ ∖ 0 ≃ S^{15,8}` to a space A¹-equivalent to `Q₈ ≃ S^{8,4}`. -/
theorem octonionicPlane_spheres :
    PtA1Iso (puncturedSpace S (0 : Fin 8)) (motSphereFt S 7 8) ∧
    PtA1Iso (OP2.quadricSpace S 4) (motSphereFt S 4 4) ∧
    IsA1Equiv (dis.map (quadricToPole S)) ∧
    (∀ V, Function.Injective ((puncturedIncl S).app V)) ∧ A1Contr (aff8 S) ∧
    IsA1Equiv (dis.map (pushout.desc (cell8 S) (polePart S).ι (attach_w S))) :=
  ⟨ptA1Iso_punctured S 7, ptA1Iso_quadric S 3, isA1Equiv_quadricToPole S,
    fun _ _ _ h ↦ Subtype.ext h, a1Contr_aff8 S, isA1Equiv_plane S⟩

end AtlasOfSpheres.OP2.Symplectic

end
