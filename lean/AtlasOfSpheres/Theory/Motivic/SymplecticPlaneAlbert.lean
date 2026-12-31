import AtlasOfSpheres.Theory.Motivic.SplitCayleyPlane
import AtlasOfSpheres.Theory.Motivic.SymplecticPlane

/-!
# The symplectic coordinates of the split Cayley plane

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The free module of the split Albert algebra is the sum of the bivectors of a symplectic module of
rank six and two copies of the module itself. In these coordinates the points of rank one and
trace one are the triples `(A, n, w)` with $`\operatorname{tr} A = 1`, $`A^\sharp = n \wedge w`,
$`An = Aw = 0`.

Main results:

* `albertEquiv`: the bijection of coordinates, linear over the integers.
* `isRankOne_toAlbert_iff`: it carries `IsPlane` to `IsRankOne`, over every commutative ring.
-/

namespace AtlasOfSpheres.OP2.Symplectic

open TauCeti

variable {R : Type*} [CommRing R]

/-- The element of the Albert algebra with the symplectic coordinates `(A, n, w)`. -/
def toAlbert (A : Biv R) (n w : Vec R) : AlbertAlgebra R :=
  ⟨![A.a12, A.a34, A.a56],
    ![⟨-w.x1, n.x2, ![A.a35, A.a45, -w.x2], ![-A.a46, A.a36, n.x1]⟩,
      ⟨-A.a25, A.a16, ![n.x3, n.x4, -A.a26], ![-w.x4, w.x3, A.a15]⟩,
      ⟨-n.x6, w.x5, ![A.a13, A.a14, -w.x6], ![-A.a24, A.a23, n.x5]⟩]⟩

/-- The symplectic coordinates of an element of the Albert algebra: the bivector. -/
def bivOf (x : AlbertAlgebra R) : Biv R where
  a12 := x.diag 0
  a34 := x.diag 1
  a56 := x.diag 2
  a13 := (x.offDiag 2).v 0
  a14 := (x.offDiag 2).v 1
  a15 := (x.offDiag 1).w 2
  a16 := (x.offDiag 1).b
  a23 := (x.offDiag 2).w 1
  a24 := -(x.offDiag 2).w 0
  a25 := -(x.offDiag 1).a
  a26 := -(x.offDiag 1).v 2
  a35 := (x.offDiag 0).v 0
  a36 := (x.offDiag 0).w 1
  a45 := (x.offDiag 0).v 1
  a46 := -(x.offDiag 0).w 0

/-- The symplectic coordinates of an element of the Albert algebra: the vector `n`. -/
def nOf (x : AlbertAlgebra R) : Vec R :=
  ⟨(x.offDiag 0).w 2, (x.offDiag 0).b, (x.offDiag 1).v 0, (x.offDiag 1).v 1, (x.offDiag 2).w 2,
    -(x.offDiag 2).a⟩

/-- The symplectic coordinates of an element of the Albert algebra: the vector `w`. -/
def wOf (x : AlbertAlgebra R) : Vec R :=
  ⟨-(x.offDiag 0).a, -(x.offDiag 0).v 2, (x.offDiag 1).w 1, -(x.offDiag 1).w 0, (x.offDiag 2).b,
    -(x.offDiag 2).v 2⟩

/-- The coordinates of an element determine it. -/
lemma toAlbert_of (x : AlbertAlgebra R) : toAlbert (bivOf x) (nOf x) (wOf x) = x := by
  refine AlbertAlgebra.ext ?_ ?_
  · ext i; fin_cases i <;> rfl
  · ext1 i
    fin_cases i <;> refine Octonion.ext ?_ ?_ ?_ ?_ <;>
      first
        | (ext j; fin_cases j <;> simp [toAlbert, bivOf, nOf, wOf])
        | simp [toAlbert, bivOf, nOf, wOf]

/-- *Symplectic coordinates on the split Albert algebra.* -/
def albertEquiv : Biv R × Vec R × Vec R ≃ AlbertAlgebra R where
  toFun p := toAlbert p.1 p.2.1 p.2.2
  invFun x := (bivOf x, nOf x, wOf x)
  left_inv p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext <;> simp [toAlbert, bivOf, nOf, wOf]
  right_inv := toAlbert_of

/-- *The plane in symplectic coordinates*, one direction. -/
theorem isPlane_of_isRankOne {A : Biv R} {n w : Vec R} (h : IsRankOne (toAlbert A n w)) :
    IsPlane A n w := by
  have t := h.trace
  have d0 := h.diag 0
  have d1 := h.diag 1
  have d2 := h.diag 2
  have o0 := h.off 0
  have o1 := h.off 1
  have o2 := h.off 2
  clear h
  simp [toAlbert, Octonion.ext_iff, funext_iff, Fin.forall_fin_succ, Octonion.norm_def,
    dotProduct, Fin.sum_univ_succ, crossProduct] at t d0 d1 d2 o0 o1 o2
  obtain ⟨p1, p2, ⟨p3, p4, p5⟩, p6, p7, p8⟩ := o0
  obtain ⟨q1, q2, ⟨q3, q4, q5⟩, q6, q7, q8⟩ := o1
  obtain ⟨r1, r2, ⟨r3, r4, r5⟩, r6, r7, r8⟩ := o2
  refine ⟨t, ?_, ?_, ?_⟩ <;> ext <;> simp only [Biv.sharp, Biv.wedge, Biv.act, Vec.zero]
  · linear_combination d0
  · linear_combination r3
  · linear_combination r4
  · linear_combination q8
  · linear_combination q2
  · linear_combination r7
  · linear_combination -r6
  · linear_combination -q1
  · linear_combination -q5
  · linear_combination d1
  · linear_combination p3
  · linear_combination p7
  · linear_combination p4
  · linear_combination -p6
  · linear_combination d2
  · linear_combination -p8
  · linear_combination -p2
  · linear_combination -q3
  · linear_combination -q4
  · linear_combination -r8
  · linear_combination r1
  · linear_combination p1
  · linear_combination p5
  · linear_combination -q7
  · linear_combination q6
  · linear_combination -r2
  · linear_combination r5

/-- *The plane in symplectic coordinates*, the other direction. -/
theorem IsPlane.isRankOne {A : Biv R} {n w : Vec R} (h : IsPlane A n w) :
    IsRankOne (toAlbert A n w) := by
  obtain ⟨t, hs, hn, hw⟩ := h
  simp only [Biv.sharp, Biv.wedge, Biv.ext_iff] at hs
  simp only [Biv.act, Vec.zero, Vec.ext_iff] at hn hw
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15⟩ := hs
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hn
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hw
  refine ⟨t, ?_, ?_⟩ <;> refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · simp [toAlbert, Octonion.norm_def, dotProduct, Fin.sum_univ_succ]
    linear_combination s1
  · simp [toAlbert, Octonion.norm_def, dotProduct, Fin.sum_univ_succ]
    linear_combination s10
  · simp [toAlbert, Octonion.norm_def, dotProduct, Fin.sum_univ_succ]
    linear_combination s15
  · simp [toAlbert, Octonion.ext_iff, funext_iff, Fin.forall_fin_succ,
      dotProduct, Fin.sum_univ_succ, crossProduct]
    refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · linear_combination l1
    · linear_combination -m2
    · linear_combination s11
    · linear_combination s13
    · linear_combination l2
    · linear_combination -s14
    · linear_combination s12
    · linear_combination -m1
  · simp [toAlbert, Octonion.ext_iff, funext_iff, Fin.forall_fin_succ,
      dotProduct, Fin.sum_univ_succ, crossProduct]
    refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · linear_combination -s8
    · linear_combination s5
    · linear_combination -m3
    · linear_combination -m4
    · linear_combination -s9
    · linear_combination l4
    · linear_combination -l3
    · linear_combination s4
  · simp [toAlbert, Octonion.ext_iff, funext_iff, Fin.forall_fin_succ,
      dotProduct, Fin.sum_univ_succ, crossProduct]
    refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · linear_combination m6
    · linear_combination -l5
    · linear_combination s2
    · linear_combination s3
    · linear_combination l6
    · linear_combination -s7
    · linear_combination s6
    · linear_combination -m5

/-- *The plane in symplectic coordinates*: rank one and trace one are the equations of `IsPlane`. -/
theorem isRankOne_toAlbert_iff (A : Biv R) (n w : Vec R) :
    IsRankOne (toAlbert A n w) ↔ IsPlane A n w :=
  ⟨isPlane_of_isRankOne, IsPlane.isRankOne⟩

end AtlasOfSpheres.OP2.Symplectic
