import AtlasOfSpheres.Theory.Motivic.NisnevichSieves
import AtlasOfSpheres.Theory.Motivic.PoleCell

/-!
# The cells of the split octonionic plane

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Main result: `octonionicPlane_cells`. Over every scheme `S`, so over `Spec ℤ` and in every
characteristic, without any suspension and without a hypothesis,

* the inclusion of the octonionic line `linePart S`, a split affine quadric of dimension eight, in
  the complement `polePart S` of the pole is an A¹-equivalence;
* the affine space `sliceP S` of dimension eight contracts to its origin;
* the plane `planeP S` is the homotopy pushout of `sliceP S` and `polePart S` along the preimage of
  `polePart S` in `sliceP S`, which is the complement of the origin (`topCell_mem_iff`).

So the plane is the homotopy cofibre of a map from `𝔸⁸ ∖ 0` to a space that is A¹-equivalent to the
line. That the line and `𝔸⁸ ∖ 0` are motivic spheres is proved in `OctonionicPlaneSpheres.lean`, and
that the map is the octonionic Hopf map in `OctonionicHopf.lean`. `OctonionicPlaneSheaf.lean` shows
that the plane is a quotient of the automorphisms of the split Albert algebra by the stabilizer of a
point, and `SpinNineGroup.lean` that this stabilizer is `Spin₉`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh

noncomputable section

namespace AtlasOfSpheres.OP2.Symplectic

/-- The scaling of all three entries. -/
def scaleAll {R : Type u} [CommRing R] (y : Tri R) (t : R) : Tri R :=
  (Biv.comb t y.1 0 y.1 0 y.1, Vec.smul t y.2.1, Vec.smul t y.2.2)

lemma scaleAll_zero {R : Type u} [CommRing R] (y : Tri R) :
    scaleAll y 0 = (Biv.zero, Vec.zero, Vec.zero) :=
  Prod.ext (scaleG_zero y) (Prod.ext (smul_zero_left _) (smul_zero_left _))

lemma smul_eq_inK {R : Type u} [CommRing R] {x : Vec R} (h : x = x.inK) (t : R) :
    Vec.smul t x = (Vec.smul t x).inK :=
  (congrArg (Vec.smul t) h).trans (inK_smul t x).symm

variable (S : Scheme.{u})

/-- The origin of the cell. -/
def originP : Pts S := triPts (fun _ y ↦ y = (Biv.zero, Vec.zero, Vec.zero)) fun g y h ↦ by
  rw [h]
  exact Prod.ext (map_bzero _) (Prod.ext (map_vzero _) (map_vzero _))

/-- Its inclusion. -/
def originIncl : originP S ⟶ sliceP S := triIncl fun _ y h ↦ by
  rw [h]
  exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩

variable {S}

/-- *The affine space `sliceP S` contracts to its origin.* -/
theorem isA1Equiv_originIncl : IsA1Equiv (dis.map (originIncl S)) := by
  refine isA1Equiv_triIncl_of_scale _ scaleAll (fun f y t ↦ ?_) (fun V y t l ↦ ?_) (fun y ↦ ?_)
    (fun V y _ ↦ scaleAll_zero y) fun V y l ↦ (scaleAll_zero y).trans l.symm
  · exact Prod.ext (congrArg (fun z : Tri _ ↦ z.1) (scaleG_map f y t) :)
      (Prod.ext (map_smul' _ _ _).symm (map_smul' _ _ _).symm)
  · refine ⟨⟨(scaleG_isCell l.1 t).hg, smul_eq_inK l.1.hx t, smul_eq_inK l.1.hk t⟩, ?_⟩
    change Biv.comb t y.1 0 y.1 0 y.1 = Biv.zero
    rw [l.2]
    ext <;> simp only [Biv.comb, Biv.zero] <;> ring
  · exact Prod.ext (congrArg (fun z : Tri _ ↦ z.1) (scaleG_one y) :)
      (Prod.ext (smul_one' _) (smul_one' _))

variable (S) in
/-- *The cells of the split octonionic plane*, over every scheme `S`. -/
theorem octonionicPlane_cells :
    IsA1Equiv (dis.map (lineToPole S)) ∧ IsA1Equiv (dis.map (originIncl S)) ∧
      HoCart (topCell S) (polePart S) :=
  ⟨isA1Equiv_lineToPole (nisnevichLocal S), isA1Equiv_originIncl,
    hoCart_topCell (nisnevichLocal S)⟩

end AtlasOfSpheres.OP2.Symplectic

end
