import AtlasOfSpheres.Theory.Motivic.OctonionUnitSphere
import AtlasOfSpheres.Theory.Motivic.HopfConstruction

/-!
# The octonionic Hopf map is the Hopf construction

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Main results, over every scheme `S`:

* `hopfConstruction_iso_hopf`: the Hopf construction on the product of the split octonions of norm
  one and the explicit map `hopf S : {N u + N v = 1} ⟶ Q₈` are joined by a zigzag of commutative
  squares of pointed maps in which the maps between the sources and between the targets are
  A¹-equivalences.
* `octonionicPlane_hopfConstruction`: the split octonionic plane is the homotopy cofibre of this
  Hopf construction.

D. Dugger and D. Isaksen, *Motivic Hopf elements and relations* (arXiv:1307.6596), define the third
Hopf map `σ` in `π_{7,4}` as the class of the Hopf construction on the product of the split
octonions of norm one (Definition 4.7). Their split octonions are those used here (`doubleEquiv` in
`OctonionDoubling.lean`), and their Hopf construction is `hopfConstruction`.

## The proof

The Hopf map takes the path from `(u, 0)` to `(0, v)` in the quadric to a path in `Q₈` that depends
only on `u v`, if the path is the diagonal of a cube of points (`hopfQuadric_joinPt`). The cube is
used to show that the two maps out of the join and the suspension are equivalences
(`isA1Equiv_joinToSph`, `isA1Equiv_suspToQuad`): its broken path first stays in one part of a cover
of the quadric, then in the other (`isA1Equiv_pathDesc`).

## What is not proved

The statements are about maps of pointed spaces. There is no stable homotopy category here, so no
statement about a class in `π_{7,4}`: for it one has to choose identifications of the norm-one
octonions, the join and the suspension with spheres, and no orientation is compared with theirs. The
join is not compared with `S¹ ∧ X ∧ Y`. The equivalence with the plane is not pointed.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh TauCeti Matrix

noncomputable section

namespace AtlasOfSpheres.OP2.Symplectic

open Punctured QuadricSphere

variable (S : Scheme.{u})

/-- *The product of the split octonions of norm one*. -/
def unitMul : prodP (unitP S) (unitP S) ⟶ unitP S where
  app V := TypeCat.ofHom fun p ↦ ⟨uo p.1 * uo p.2, by
    rw [Octonion.norm_mul, uo_norm, uo_norm, one_mul]⟩
  naturality _ _ g := typ_ext fun p ↦ Subtype.ext
    (map_mul (Octonion.map (pull g.unop)) (uo p.1) (uo p.2)).symm

variable {S}

/-! ## The join -/

/-- The parameters of a point of the cube. -/
abbrev cubeS {D : Pts S} {V : (SmFtSite S)ᵒᵖ}
    (x : (cube D).obj V) : Fun V.unop × Fun V.unop × Fun V.unop := (x.1.1.2, x.1.2, x.2)

variable (S)

/-- The path from `(u, 0)` to `(0, v)` in the quadric `N u + N v = 1`, with parameters in `𝔸³`. -/
def joinCube : cube (prodP (unitP S) (unitP S)) ⟶ sphP S where
  app _ := TypeCat.ofHom fun x ↦ ⟨joinPt (uo x.1.1.1.1) (uo x.1.1.1.2) (cubeS x),
    norm_join (uo_norm _) (uo_norm _) _⟩
  naturality _ _ g := typ_ext fun x ↦ Subtype.ext
    (map_joinPt (pull g.unop) (uo x.1.1.1.1) (uo x.1.1.1.2) (cubeS x)).symm

/-- The points `(u, 0)`. -/
def sphLeft : unitP S ⟶ sphP S where
  app V := TypeCat.ofHom fun u ↦ ⟨(uo u, 0), by simp [uo_norm]⟩
  naturality _ _ g := typ_ext fun _ ↦ Subtype.ext
    (Prod.ext rfl (map_zero (Octonion.map (pull g.unop))).symm)

/-- The points `(0, v)`. -/
def sphRight : unitP S ⟶ sphP S where
  app V := TypeCat.ofHom fun u ↦ ⟨(0, uo u), by simp [uo_norm]⟩
  naturality _ _ g := typ_ext fun _ ↦ Subtype.ext
    (Prod.ext (map_zero (Octonion.map (pull g.unop))).symm rfl)

/-- The part of the quadric where the coordinates `halfCrd u` have no common zero. -/
def partU : Part (sphP S) := ⟨fun _ p ↦ Nz (halfCrd (su p)), fun g p h ↦ by
  have k := nz_map g.unop h
  rwa [← map_halfCrd] at k⟩

/-- The part of the quadric where the coordinates `halfCrd v` have no common zero. -/
def partV : Part (sphP S) := ⟨fun _ p ↦ Nz (halfCrd (sv p)), fun g p h ↦ by
  have k := nz_map g.unop h
  rwa [← map_halfCrd] at k⟩

variable {S}

/-- The two parts cover the quadric. -/
lemma cover_sph (V : SmFtSite S) (p : (sphP S).obj (op V)) :
    ∃ T : Sieve V, NisCover T ∧ ∀ ⦃W⦄ (g : W ⟶ V), T g →
      (partU S).mem _ ((sphP S).map g.op p) ∨ (partV S).mem _ ((sphP S).map g.op p) := by
  let f : Fin 4 ⊕ Fin 4 → Fun V := Sum.elim (halfCrd (su p)) (halfCrd (sv p))
  let T : Sieve V :=
    { arrows := fun W g ↦ ∃ i, IsUnit (pull g (f i))
      downward_closed := fun ⟨i, hi⟩ g ↦ ⟨i, by rw [pull_comp]; exact hi.map _⟩ }
  refine ⟨T, nisCover_of_isUnit f (fun b ↦ ?_) T fun W g i h ↦ ⟨i, h⟩, fun W g ⟨i, hi⟩ ↦ ?_⟩
  · by_contra hx
    push Not at hx
    have hx' (i) : valAt b (f i) = 0 := by
      by_contra k
      exact hx i ((mem_basicOpen_iff_valAt _ _).2 k)
    have z {c : Octonion (Fun V)} (h : ∀ i, valAt b (halfCrd c i) = 0) :
        valAt b (Octonion.norm c) = 0 := by
      rw [← halfCrd_dot]
      refine (map_sum (valAt b) _ _).trans (Finset.sum_eq_zero fun i _ ↦ ?_)
      rw [map_mul, h i, zero_mul]
    have e := congrArg (valAt b) (s_eq p)
    rw [map_add, z fun i ↦ hx' (.inl i), z fun i ↦ hx' (.inr i), map_one, add_zero] at e
    exact zero_ne_one e
  · rcases i with i | i
    · refine .inl (nz_of_isUnit i ?_)
      change IsUnit (halfCrd (Octonion.map (pull g) (su p)) i)
      rw [map_halfCrd]
      exact hi
    · refine .inr (nz_of_isUnit i ?_)
      change IsUnit (halfCrd (Octonion.map (pull g) (sv p)) i)
      rw [map_halfCrd]
      exact hi

/-! ### The parts are `𝔸⁴ ∖ 0` and its square -/

/-- The presheaf of sets of `𝔸⁴ ∖ 0`. -/
abbrev nz₄ (S : Scheme.{u}) : Pts S := nz S 3 ⋙ CategoryTheory.forget Pointed.{u}

section Algebra

variable {R T : Type u} [CommRing R] [CommRing T]

lemma hopfQuadric_left (u : Octonion R) (h : Octonion.norm u + Octonion.norm (0 : Octonion R) = 1) :
    hopfQuadric u 0 h = ⟨(0, 0, 0), by simp⟩ := by
  refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_))
  · fin_cases i <;> simp [hopfQuadric]
  · fin_cases i <;> simp [hopfQuadric]
  · simp [hopfQuadric]

lemma hopfQuadric_right (v : Octonion R)
    (h : Octonion.norm (0 : Octonion R) + Octonion.norm v = 1) :
    hopfQuadric 0 v h = quadricPoint R 4 := by
  have hv : Octonion.norm v = 1 := by simpa using h
  refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_))
  · fin_cases i <;> simp [hopfQuadric, quadricPoint]
  · fin_cases i <;> simp [hopfQuadric, quadricPoint]
  · simp [hopfQuadric, quadricPoint, hv]

/-- All eight coordinates. -/
def allCrd (c : Octonion R) : Fin (4 + 4) → R := Fin.append (halfCrd c) (halfDual c)

/-- The octonion with given coordinates. -/
def ofAll (z : Fin (4 + 4) → R) : Octonion R :=
  ofHalf (fun i ↦ z (Fin.castAdd 4 i)) fun i ↦ z (Fin.natAdd 4 i)

lemma allCrd_ofAll (z : Fin (4 + 4) → R) : allCrd (ofAll z) = z := by
  rw [allCrd, ofAll, halfCrd_ofHalf, halfDual_ofHalf]
  exact Fin.append_castAdd_natAdd

lemma ofAll_allCrd (c : Octonion R) : ofAll (allCrd c) = c := by
  refine half_ext ?_ ?_
  · rw [ofAll, halfCrd_ofHalf]
    exact funext fun i ↦ Fin.append_left _ _ i
  · rw [ofAll, halfDual_ofHalf]
    exact funext fun i ↦ Fin.append_right _ _ i

lemma map_allCrd (f : R →+* T) (c : Octonion R) :
    allCrd (Octonion.map f c) = fun i ↦ f (allCrd c i) := by
  rw [allCrd, map_halfCrd, map_halfDual]
  funext i
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · rw [Fin.append_left, allCrd, Fin.append_left]
  · rw [Fin.append_right, allCrd, Fin.append_right]

lemma map_ofAll (f : R →+* T) (z : Fin (4 + 4) → R) :
    Octonion.map f (ofAll z) = ofAll fun i ↦ f (z i) := by
  rw [← ofAll_allCrd (Octonion.map f (ofAll z)), map_allCrd, allCrd_ofAll]

end Algebra

variable (S)

/-- The coordinates of `u`, on the part `partU`. -/
def partUMap : (partU S).pts ⟶ nz₄ S where
  app _ := TypeCat.ofHom fun p ↦ ⟨halfCrd (su p.1), p.2⟩
  naturality _ _ g := typ_ext fun p ↦ Subtype.ext (map_halfCrd (pull g.unop) (su p.1))

/-- The coordinates of `v`, on the part `partV`. -/
def partVMap : (partV S).pts ⟶ nz₄ S where
  app _ := TypeCat.ofHom fun p ↦ ⟨halfCrd (sv p.1), p.2⟩
  naturality _ _ g := typ_ext fun p ↦ Subtype.ext (map_halfCrd (pull g.unop) (sv p.1))

/-- The coordinates of `u` and `v`, on the intersection. -/
def partUVMap : ((partU S).inter (partV S)).pts ⟶ prodP (nz₄ S) (nz₄ S) where
  app _ := TypeCat.ofHom fun p ↦ (⟨halfCrd (su p.1), p.2.1⟩, ⟨halfCrd (sv p.1), p.2.2⟩)
  naturality _ _ g := typ_ext fun p ↦ Prod.ext
    (Subtype.ext (map_halfCrd (pull g.unop) (su p.1)))
    (Subtype.ext (map_halfCrd (pull g.unop) (sv p.1)))

theorem isA1Equiv_partUMap : IsA1Equiv (dis.map (partUMap S)) := by
  refine isA1Equiv_of_pairing (partUMap S) (𝟙 _) (fun V p ↦ halfDual (su p.1))
    (fun V p ↦ allCrd (sv p.1)) (fun V _ z ↦ 1 - Octonion.norm (ofAll z))
    (fun k p ↦ map_halfDual (pull k.unop) (su p.1)) (fun k p ↦ map_allCrd (pull k.unop) (sv p.1))
    (fun k _ z ↦ ?_) (fun V p ↦ ?_) (fun V p q h h' h'' ↦ ?_) fun V b y z h ↦ ?_
  · rw [map_sub, map_one, ← norm_map', map_ofAll]
  · refine (halfCrd_dot (su p.1)).trans ?_
    rw [ofAll_allCrd]
    exact eq_sub_of_add_eq (s_eq p.1)
  · refine Subtype.ext (Subtype.ext (Prod.ext (half_ext (congrArg Subtype.val h) h') ?_))
    exact (ofAll_allCrd _).symm.trans ((congrArg ofAll h'').trans (ofAll_allCrd _))
  · refine ⟨⟨⟨(ofHalf (crd b) y, ofAll z), ?_⟩, ?_⟩, Subtype.ext (halfCrd_ofHalf _ _),
      halfDual_ofHalf _ _, allCrd_ofAll z⟩
    · change Octonion.norm (ofHalf (crd b) y) + Octonion.norm (ofAll z) = 1
      rw [norm_ofHalf]
      exact add_eq_of_eq_sub h
    · change Nz (halfCrd (ofHalf (crd b) y))
      rw [halfCrd_ofHalf]
      exact b.2

theorem isA1Equiv_partVMap : IsA1Equiv (dis.map (partVMap S)) := by
  refine isA1Equiv_of_pairing (partVMap S) (𝟙 _) (fun V p ↦ halfDual (sv p.1))
    (fun V p ↦ allCrd (su p.1)) (fun V _ z ↦ 1 - Octonion.norm (ofAll z))
    (fun k p ↦ map_halfDual (pull k.unop) (sv p.1)) (fun k p ↦ map_allCrd (pull k.unop) (su p.1))
    (fun k _ z ↦ ?_) (fun V p ↦ ?_) (fun V p q h h' h'' ↦ ?_) fun V b y z h ↦ ?_
  · rw [map_sub, map_one, ← norm_map', map_ofAll]
  · refine (halfCrd_dot (sv p.1)).trans ?_
    rw [ofAll_allCrd]
    exact eq_sub_of_add_eq' (s_eq p.1)
  · refine Subtype.ext (Subtype.ext (Prod.ext ?_ (half_ext (congrArg Subtype.val h) h')))
    exact (ofAll_allCrd _).symm.trans ((congrArg ofAll h'').trans (ofAll_allCrd _))
  · refine ⟨⟨⟨(ofAll z, ofHalf (crd b) y), ?_⟩, ?_⟩, Subtype.ext (halfCrd_ofHalf _ _),
      halfDual_ofHalf _ _, allCrd_ofAll z⟩
    · change Octonion.norm (ofAll z) + Octonion.norm (ofHalf (crd b) y) = 1
      rw [norm_ofHalf]
      exact add_eq_of_eq_sub' h
    · change Nz (halfCrd (ofHalf (crd b) y))
      rw [halfCrd_ofHalf]
      exact b.2

theorem isA1Equiv_partUVMap : IsA1Equiv (dis.map (partUVMap S)) := by
  refine isA1Equiv_of_pairing (partUVMap S) (prodFst _ _) (fun V p ↦ halfDual (su p.1))
    (fun V p ↦ halfDual (sv p.1)) (fun V b z ↦ 1 - crd b.2 ⬝ᵥ z)
    (fun k p ↦ map_halfDual (pull k.unop) (su p.1)) (fun k p ↦ map_halfDual (pull k.unop) (sv p.1))
    (fun k b z ↦ ?_) (fun V p ↦ ?_) (fun V p q h h' h'' ↦ ?_) fun V b y z h ↦ ?_
  · rw [map_sub, map_one, pull_dot]
    rfl
  · refine (halfCrd_dot (su p.1)).trans ?_
    refine (eq_sub_of_add_eq (s_eq p.1)).trans (congrArg (1 - ·) ?_)
    exact (halfCrd_dot (sv p.1)).symm
  · exact Subtype.ext (Subtype.ext (Prod.ext
      (half_ext (congrArg (fun t ↦ t.1.1) h) h') (half_ext (congrArg (fun t ↦ t.2.1) h) h'')))
  · refine ⟨⟨⟨(ofHalf (crd b.1) y, ofHalf (crd b.2) z), ?_⟩, ?_, ?_⟩,
      Prod.ext (Subtype.ext (halfCrd_ofHalf _ _)) (Subtype.ext (halfCrd_ofHalf _ _)),
      halfDual_ofHalf _ _, halfDual_ofHalf _ _⟩
    · change Octonion.norm (ofHalf (crd b.1) y) + Octonion.norm (ofHalf (crd b.2) z) = 1
      rw [norm_ofHalf, norm_ofHalf]
      exact add_eq_of_eq_sub h
    · change Nz (halfCrd (ofHalf (crd b.1) y))
      rw [halfCrd_ofHalf]
      exact b.1.2
    · change Nz (halfCrd (ofHalf (crd b.2) z))
      rw [halfCrd_ofHalf]
      exact b.2.2

/-- The coordinates of two octonions of norm one. -/
def unitToAff₂ : prodP (unitP S) (unitP S) ⟶ prodP (nz₄ S) (nz₄ S) where
  app V := TypeCat.ofHom fun p ↦ ((unitToAff S).app V p.1, (unitToAff S).app V p.2)
  naturality _ _ g := typ_ext fun p ↦ Prod.ext
    (Subtype.ext (map_halfCrd (pull g.unop) (uo p.1)))
    (Subtype.ext (map_halfCrd (pull g.unop) (uo p.2)))

theorem isA1Equiv_unitToAff₂ : IsA1Equiv (dis.map (unitToAff₂ S)) := by
  let a : prodP (unitP S) (unitP S) ⟶ prodP (unitP S) (nz₄ S) :=
    { app := fun V ↦ TypeCat.ofHom fun p ↦ (p.1, (unitToAff S).app V p.2)
      naturality := fun _ _ g ↦ typ_ext fun p ↦ Prod.ext rfl
        (Subtype.ext (map_halfCrd (pull g.unop) (uo p.2))) }
  let b : prodP (unitP S) (nz₄ S) ⟶ prodP (nz₄ S) (nz₄ S) :=
    { app := fun V ↦ TypeCat.ofHom fun p ↦ ((unitToAff S).app V p.1, p.2)
      naturality := fun _ _ g ↦ typ_ext fun p ↦ Prod.ext
        (Subtype.ext (map_halfCrd (pull g.unop) (uo p.1))) rfl }
  have ha : IsA1Equiv (dis.map a) := by
    refine isA1Equiv_of_pairing (m := 0) a (prodSnd _ _) (fun V c ↦ halfDual (uo c.2))
      (fun _ _ ↦ Fin.elim0) (fun _ _ _ ↦ 1) (fun k c ↦ map_halfDual (pull k.unop) (uo c.2))
      (fun _ _ ↦ funext fun i ↦ i.elim0) (fun k _ _ ↦ (map_one (pull k.unop)).symm)
      (fun V c ↦ (halfCrd_dot (uo c.2)).trans (uo_norm c.2)) (fun V c d h h' _ ↦ ?_)
      fun V b y _ h ↦ ?_
    · exact Prod.ext (congrArg (fun t ↦ t.1) h)
        (Subtype.ext (half_ext (congrArg (fun t ↦ t.2.1) h) h'))
    · exact ⟨(b.1, ⟨ofHalf (crd b.2) y, (norm_ofHalf _ _).trans h⟩),
        Prod.ext rfl (Subtype.ext (halfCrd_ofHalf _ _)), halfDual_ofHalf _ _,
        funext fun i ↦ i.elim0⟩
  have hb : IsA1Equiv (dis.map b) := by
    refine isA1Equiv_of_pairing (m := 0) b (prodFst _ _) (fun V c ↦ halfDual (uo c.1))
      (fun _ _ ↦ Fin.elim0) (fun _ _ _ ↦ 1) (fun k c ↦ map_halfDual (pull k.unop) (uo c.1))
      (fun _ _ ↦ funext fun i ↦ i.elim0) (fun k _ _ ↦ (map_one (pull k.unop)).symm)
      (fun V c ↦ (halfCrd_dot (uo c.1)).trans (uo_norm c.1)) (fun V c d h h' _ ↦ ?_)
      fun V b y _ h ↦ ?_
    · exact Prod.ext (Subtype.ext (half_ext (congrArg (fun t ↦ t.1.1) h) h'))
        (congrArg (fun t ↦ t.2) h)
    · exact ⟨(⟨ofHalf (crd b.1) y, (norm_ofHalf _ _).trans h⟩, b.2),
        Prod.ext (Subtype.ext (halfCrd_ofHalf _ _)) rfl, halfDual_ofHalf _ _,
        funext fun i ↦ i.elim0⟩
  have h := ha.comp hb
  rw [← Functor.map_comp] at h
  exact h

/-! ### The equivalence of the join with the quadric -/

lemma joinCube_zero : at₃ _ 0 0 0 ≫ joinCube S = prodFst _ _ ≫ sphLeft S := by
  refine NatTrans.ext (funext fun V ↦ typ_ext fun p ↦ Subtype.ext ?_)
  change joinPt (uo p.1) (uo p.2) (((0 : ℤ) : Fun V.unop), ((0 : ℤ) : Fun V.unop),
    ((0 : ℤ) : Fun V.unop)) = (uo p.1, 0)
  rw [Int.cast_zero, joinPt_zero]

lemma joinCube_one : at₃ _ 1 1 1 ≫ joinCube S = prodSnd _ _ ≫ sphRight S := by
  refine NatTrans.ext (funext fun V ↦ typ_ext fun p ↦ Subtype.ext ?_)
  change joinPt (uo p.1) (uo p.2) (((1 : ℤ) : Fun V.unop), ((1 : ℤ) : Fun V.unop),
    ((1 : ℤ) : Fun V.unop)) = (0, uo p.2)
  rw [Int.cast_one, joinPt_one (uo_norm _)]

/-- The map of the join, with an affine line in the cylinder, to the quadric `N u + N v = 1`. -/
def joinToSph : pathDbl (prodFst (unitP S) (unitP S)) (prodSnd (unitP S) (unitP S)) ⟶
    dis.obj (sphP S) :=
  pathDesc (diagCube _ ≫ joinCube S) (sphLeft S) (sphRight S) (diag_zero (joinCube_zero S))
    (diag_one (joinCube_one S))

variable {S}

lemma halfCrd_joinU {V : SmFtSite S} (u : Octonion (Fun V)) (s : Fun V × Fun V × Fun V)
    (h : sP₂ s = 1) : halfCrd (joinU u s) = halfCrd u := by
  rw [joinU, halfCrd_mul_diag, h, one_smul]

lemma nz_halfCrd {V : (SmFtSite S)ᵒᵖ} (u : (unitP S).obj V) : Nz (V := V.unop) (halfCrd (uo u)) :=
  nz_of_dot ((halfCrd_dot (uo u)).trans (uo_norm u))

variable (S)

/-- *The join of two copies of the norm-one octonions is the quadric* `N u + N v = 1`. -/
theorem isA1Equiv_joinToSph : IsA1Equiv (joinToSph S) := by
  have hP (V) (x : (timesLine (timesLine (prodP (unitP S) (unitP S)))).obj V) :
      halfCrd (joinU (uo x.1.1.1) (x.1.2, x.2, ((0 : ℤ) : Fun V.unop))) = halfCrd (uo x.1.1.1) :=
    halfCrd_joinU (V := V.unop) _ _ (by simp [sP₂])
  have hQ (V) (x : (timesLine (prodP (unitP S) (unitP S))).obj V) :
      joinV (uo x.1.1) (uo x.1.2) (((1 : ℤ) : Fun V.unop), ((1 : ℤ) : Fun V.unop), x.2) =
        uo x.1.2 :=
    joinV_of_one (uo_norm _) (by simp [sQ₁]) (by simp [sQ₂])
  refine isA1Equiv_pathDesc (nisnevichLocal S) (joinCube S) (sphLeft S) (sphRight S)
    (joinCube_zero S) (joinCube_one S) (partU S) (partV S) cover_sph (fun V x ↦ ?_) (fun V x ↦ ?_)
    (fun V u ↦ nz_halfCrd u) (fun V u ↦ nz_halfCrd u) ?_ ?_ ?_
  · change Nz (V := V.unop) (halfCrd (joinU _ _))
    exact (hP V x).symm ▸ nz_halfCrd x.1.1.1
  · change Nz (V := V.unop) (halfCrd (joinV _ _ _))
    exact (congrArg halfCrd (hQ V x)).symm ▸ nz_halfCrd x.1.2
  · refine .of_postcomp (isA1Equiv_partUMap S) ?_
    rw [← Functor.map_comp]
    exact isA1Equiv_unitToAff S
  · refine .of_postcomp (isA1Equiv_partVMap S) ?_
    rw [← Functor.map_comp]
    exact isA1Equiv_unitToAff S
  · refine .of_postcomp (isA1Equiv_partUVMap S) ?_
    rw [← Functor.map_comp]
    convert isA1Equiv_unitToAff₂ S using 2
    refine NatTrans.ext (funext fun V ↦ typ_ext fun p ↦ Prod.ext (Subtype.ext ?_)
      (Subtype.ext ?_))
    · exact hP V ((p, ((1 : ℤ) : Fun V.unop)), ((1 : ℤ) : Fun V.unop))
    · exact congrArg halfCrd (hQ V (p, ((0 : ℤ) : Fun V.unop)))

/-! ## The suspension -/

/-- The path from `(0, 0, 0)` to `(0, 0, -1)` in `Q₈`, with parameters in `𝔸³`. -/
def suspCube : cube (unitP S) ⟶ Qp S 3 where
  app _ := TypeCat.ofHom fun x ↦ suspPt (uo x.1.1.1) (uo_norm _) (cubeS x)
  naturality _ _ g := typ_ext fun x ↦
    (map_suspPt (pull g.unop) (uo x.1.1.1) (uo_norm _)
      (uo_norm ((unitP S).map g x.1.1.1)) (cubeS x)).symm

/-- The point `(0, 0, 0)` of `Q₈`. -/
def quadLeft : ptP S ⟶ Qp S 3 where
  app V := TypeCat.ofHom fun _ ↦ mkQ 0 0 0 (by simp)
  naturality _ _ g := typ_ext fun _ ↦ q_ext (funext fun _ ↦ (map_zero (pull g.unop)).symm)
    (funext fun _ ↦ (map_zero (pull g.unop)).symm) (map_zero (pull g.unop)).symm

/-- The point `(0, 0, -1)` of `Q₈`. -/
def quadRight : ptP S ⟶ Qp S 3 where
  app V := TypeCat.ofHom fun _ ↦ quadricPoint (Fun V.unop) 4
  naturality _ _ g := typ_ext fun _ ↦ (((quadricPre S 4).map g).map_point).symm

lemma suspCube_zero : at₃ _ 0 0 0 ≫ suspCube S = toPtP _ ≫ quadLeft S := by
  refine NatTrans.ext (funext fun V ↦ typ_ext fun p ↦ ?_)
  change suspPt (uo p) (uo_norm p) (((0 : ℤ) : Fun V.unop), ((0 : ℤ) : Fun V.unop),
    ((0 : ℤ) : Fun V.unop)) = _
  rw [Int.cast_zero, suspPt_zero]
  rfl

lemma suspCube_one : at₃ _ 1 1 1 ≫ suspCube S = toPtP _ ≫ quadRight S := by
  refine NatTrans.ext (funext fun V ↦ typ_ext fun p ↦ ?_)
  change suspPt (uo p) (uo_norm p) (((1 : ℤ) : Fun V.unop), ((1 : ℤ) : Fun V.unop),
    ((1 : ℤ) : Fun V.unop)) = _
  rw [Int.cast_one, suspPt_one]
  rfl

/-- The map of the suspension, with an affine line in the cylinder, to `Q₈`. -/
def suspToQuad : pathDbl (toPtP (unitP S)) (toPtP (unitP S)) ⟶ dis.obj (Qp S 3) :=
  pathDesc (diagCube _ ≫ suspCube S) (quadLeft S) (quadRight S) (diag_zero (suspCube_zero S))
    (diag_one (suspCube_one S))

variable {S} in
/-- Where `p₂ = 1`, the path stays in the part `(x, 1 + z) ≠ 0`. -/
lemma nz_suspPt {V : SmFtSite S} (w : Octonion (Fun V)) (hw : Octonion.norm w = 1)
    (s : Fun V × Fun V × Fun V) (h : sP₂ s = 1) :
    Nz (sn (suspPt w hw s).1.1 (1 + (suspPt w hw s).1.2.2)) := by
  have hd {x y : Fin 4 → Fun V} (t t' : Fun V) : sn x t ⬝ᵥ sn y t' = x ⬝ᵥ y + t * t' := by
    rw [dotProduct, Fin.sum_univ_castSucc]
    simp only [sn, Fin.snoc_castSucc, Fin.snoc_last]
    rfl
  refine nz_of_dot (y := sn (s.1 • halfDual w) 1) ?_
  rw [hd, suspPt_x, h, one_mul, smul_dotProduct, dotProduct_smul, halfCrd_dot, hw]
  change sQ₂ s • s.1 • 1 + (1 + -(sQ₁ s * sQ₂ s)) * 1 = 1
  have k := s_det s
  rw [h, mul_one] at k
  simp only [smul_eq_mul]
  have e : sP₁ s = 1 - s.1 * sQ₂ s := rfl
  rw [e] at k
  linear_combination -k

/-- *The suspension of the norm-one octonions is the quadric* `Q₈`. -/
theorem isA1Equiv_suspToQuad : IsA1Equiv (suspToQuad S) := by
  have key {P : Part (Qp S 3)} (hP : A1Contr P.pts) (f : ptP S ⟶ P.pts) :
      IsA1Equiv (dis.map f) := by
    refine .of_postcomp hP ?_
    rw [← Functor.map_comp]
    exact isA1Equiv_of_isIso (dis.map (𝟙 (ptP S)))
  refine isA1Equiv_pathDesc (nisnevichLocal S) (suspCube S) (quadLeft S) (quadRight S)
    (suspCube_zero S) (suspCube_one S) (partZ' S 3) (partZ S 3) (fun V y ↦ ?_) (fun V x ↦ ?_)
    (fun V x ↦ ?_) (fun V _ ↦ nz_of_isUnit (Fin.last _) ?_)
    (fun V _ ↦ nz_of_isUnit (Fin.last _) ?_) (key a1Contr_partZ' _) (key a1Contr_partZ _) ?_
  · obtain ⟨T, hT, h⟩ := cover_quadric V y
    exact ⟨T, hT, fun W g hg ↦ (h g hg).symm⟩
  · exact nz_suspPt (V := V.unop) (uo x.1.1) (uo_norm x.1.1)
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
  · let e : ((partZ' S 3).inter (partZ S 3)).pts ⟶ ((partZ S 3).inter (partZ' S 3)).pts :=
      Part.incl fun _ _ h ↦ ⟨h.2, h.1⟩
    have : IsIso e := ⟨Part.incl fun _ _ h ↦ ⟨h.2, h.1⟩, rfl, rfl⟩
    have h := (isA1Equiv_of_isIso (dis.map e)).comp (isA1Equiv_interMap S 3)
    refine .of_postcomp h ?_
    rw [← Functor.map_comp, ← Functor.map_comp]
    convert isA1Equiv_unitToAff S using 2
    refine NatTrans.ext (funext fun V ↦ typ_ext fun p ↦ Subtype.ext ?_)
    refine (suspPt_x (uo p) (uo_norm p) (((1 : ℤ) : Fun V.unop), ((1 : ℤ) : Fun V.unop),
      ((0 : ℤ) : Fun V.unop))).trans ?_
    simp only [sP₂, sQ₂, Int.cast_one, Int.cast_zero, mul_zero, sub_zero, mul_one, one_smul]
    rfl

/-! ## The comparison -/

lemma joinCube_hopf_app {V : (SmFtSite S)ᵒᵖ} (x : (cube (prodP (unitP S) (unitP S))).obj V) :
    (hopf S).app V ((joinCube S).app V x) =
      hopfQuadric (joinPt (uo x.1.1.1.1) (uo x.1.1.1.2) (cubeS x)).1
        (joinPt (uo x.1.1.1.1) (uo x.1.1.1.2) (cubeS x)).2 (norm_join (uo_norm _) (uo_norm _) _) :=
  rfl

/-- On the diagonal, the Hopf map is the product. -/
lemma joinCube_hopf : (diagCube _ ≫ joinCube S) ≫ hopf S =
    timesLineMap (unitMul S) ≫ diagCube _ ≫ suspCube S :=
  NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ (joinCube_hopf_app S (((x.1, x.2), x.2), x.2)).trans
    (hopfQuadric_joinPt (uo_norm x.1.1) (uo_norm x.1.2) (uo_norm ((unitMul S).app V x.1)) x.2))

lemma sphLeft_hopf : sphLeft S ≫ hopf S = toPtP (unitP S) ≫ quadLeft S :=
  NatTrans.ext (funext fun V ↦ typ_ext fun u ↦ hopfQuadric_left (uo u)
    (by simp [uo_norm]))

lemma sphRight_hopf : sphRight S ≫ hopf S = toPtP (unitP S) ≫ quadRight S :=
  NatTrans.ext (funext fun V ↦ typ_ext fun u ↦ hopfQuadric_right (uo u)
    (by simp [uo_norm]))

/-- *The square*: on the join with an affine line in the cylinder, the explicit Hopf map is the Hopf
construction. -/
theorem joinToSph_hopf : joinToSph S ≫ dis.map (hopf S) =
    pathMap (unitMul S) (toPtP (unitP S)) (toPtP (unitP S)) (comp_toPtP _ _)
      (comp_toPtP _ _) ≫ suspToQuad S := by
  exact pathDesc_naturality (diag_zero (joinCube_zero S)) (diag_one (joinCube_one S))
    (diag_zero (suspCube_zero S)) (diag_one (suspCube_one S)) (unitMul S) (toPtP (unitP S))
    (toPtP (unitP S)) (comp_toPtP _ _) (comp_toPtP _ _) (hopf S) (joinCube_hopf S)
    (sphLeft_hopf S) (sphRight_hopf S)

/-- The base point of the join: the octonion `1` in the second end. -/
def joinPoint : (unredJoin (unitP S) (unitP S)).BasePoint := (setPoint (unitPre S)).map (dblInr _ _)

/-- The base point of the suspension: the second end. -/
def suspPoint : (unredSusp (unitP S)).BasePoint :=
  ((setPoint (unitPre S)).map (dis.map (toPtP (unitP S)))).map (dblInr _ _)

/-- *The Hopf construction on the product of the split octonions of norm one*, a map of pointed
spaces. -/
def octonionicHopf : (joinPoint S).toPointed ⟶ (suspPoint S).toPointed :=
  ptHom _ _ (hopfConstruction (unitMul S)) (by
    rw [joinPoint, suspPoint, basePoint_map_comp, basePoint_map_comp, hopfConstruction, dblInr_map])

/-- The explicit Hopf map, as a map of pointed spaces. -/
def hopfPtd : sphPre S ⋙ discretePointedSSet ⟶ quadricSpace S 4 :=
  Functor.whiskerRight (hopfPre S) discretePointedSSet

/-- *The Hopf construction on the product of the split octonions of norm one is the explicit Hopf
map* `(u, v) ↦ (conj (u v), -N v)`, up to pointed A¹-equivalences of source and target, over every
scheme. -/
theorem hopfConstruction_iso_hopf :
    PtA1ArrowIso (Arrow.mk (octonionicHopf S)) (Arrow.mk (hopfPtd S)) := by
  -- the middle map
  let x : (pathDbl (prodFst (unitP S) (unitP S)) (prodSnd (unitP S) (unitP S))).BasePoint :=
    (setPoint (unitPre S)).map (dblInr _ _)
  let y : (pathDbl (toPtP (unitP S)) (toPtP (unitP S))).BasePoint :=
    ((setPoint (unitPre S)).map (dis.map (toPtP (unitP S)))).map (dblInr _ _)
  let m : x.toPointed ⟶ y.toPointed :=
    ptHom _ _ (pathMap (unitMul S) (toPtP (unitP S)) (toPtP (unitP S)) (comp_toPtP _ _)
      (comp_toPtP _ _)) (congrArg (setPoint (unitPre S)).map (dblInr_map _ _))
  have h₁ : PtA1ArrowIso (Arrow.mk m) (Arrow.mk (octonionicHopf S)) := by
    refine .of_square _ _ (pathProj _ _) (pathProj _ _) ?_ ?_ (pathMap_proj _ _ _ (comp_toPtP _ _)
      (comp_toPtP _ _)).symm
      (isA1Equiv_pathProj _ _) (isA1Equiv_pathProj _ _)
    · rw [BasePoint.basePoint_toPointed, BasePoint.basePoint_toPointed]
      exact congrArg (setPoint (unitPre S)).map (dblInr_proj _ _)
    · rw [BasePoint.basePoint_toPointed, BasePoint.basePoint_toPointed]
      exact congrArg ((setPoint (unitPre S)).map (dis.map (toPtP (unitP S)))).map (dblInr_proj _ _)
  have h₂ : PtA1ArrowIso (Arrow.mk m) (Arrow.mk (hopfPtd S)) := by
    refine .of_square _ _ (joinToSph S) (suspToQuad S) ?_ ?_ (joinToSph_hopf S)
      (isA1Equiv_joinToSph S) (isA1Equiv_suspToQuad S)
    · rw [BasePoint.basePoint_toPointed]
      exact congrArg (setPoint (unitPre S)).map (dblInr_pathDesc (diag_zero (joinCube_zero S))
        (diag_one (joinCube_one S)))
    · rw [BasePoint.basePoint_toPointed]
      exact congrArg ((setPoint (unitPre S)).map (dis.map (toPtP (unitP S)))).map
        (dblInr_pathDesc (diag_zero (suspCube_zero S)) (diag_one (suspCube_one S)))
  exact .trans _ _ _ (.symm _ _ h₁) h₂

/-- *The split octonionic plane is the homotopy cofibre of the Hopf construction on the product of
the split octonions of norm one*, over every scheme. -/
theorem octonionicPlane_hopfConstruction :
    A1Iso (homotopyCofibre (hopfConstruction (unitMul S)))
      ((MotSpaceFtOn.forget S).obj (op2Space S)) :=
  (hopfConstruction_iso_hopf S).cofibre.trans
    ((a1Iso_homotopyCofibre_dis (sphIncl S) (sphIncl_injective S) (a1Contr_octP S) (hopf S)).trans
      (octonionicPlane_hopf S))

end AtlasOfSpheres.OP2.Symplectic

end
