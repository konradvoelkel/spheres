import AtlasOfSpheres.Theory.Motivic.OctonionicHopfElement
import AtlasOfSpheres.Theory.Motivic.QuaternionicHopfElement

/-!
# The equivalence of the plane with the cofibre of the Hopf map respects the line

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`octonionicPlane_hopf` says that the split octonionic plane and the homotopy cofibre of the
octonionic Hopf map `hopf S` are joined by a zigzag of A¹-equivalences. Both contain the line `Q₈`:
the cofibre as the target of the Hopf map, the plane as the octonionic line. Here they are joined by
a zigzag of spaces under `Q₈` (`A1IsoUnder`): every space in it has a map from `Q₈`, and every map in
it respects these.

The cofibre is again the strict pushout of the Hopf map and the injective map `sphIncl S` to a
contractible presheaf; `a1IsoUnder_homotopyCofibre_dis` compares it, under `Q₈`, with the mapping
cone.

* `lineIncl S`: the inclusion of the line `Q₈` in the plane; `lineIncl_toAlbert` gives its
  coordinates in the split Albert algebra.
* `octonionicPlane_hopf_under`: the plane is the homotopy cofibre of the Hopf map, under `Q₈`.
* `octonionicPlane_hopfConstruction_line`: the inclusion of the line corresponds to the inclusion of
  the suspension in the homotopy cofibre of the Hopf construction, by a zigzag of commutative
  squares.
* `quaternionicPlane_hopf_under`, `quaternionicPlane_hopfConstruction_line`: the same for the
  quaternionic projective plane and its line `Q₄`.

In the statements on the Hopf construction the identification of the suspension with the line is
part of the zigzag. By construction it is the one of `hopfConstruction_iso_hopf`; the statement
does not say so.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

namespace OP2.Symplectic

open Punctured QuadricSphere

/-- Equivalent pushouts of presheaves of sets along injective maps, as spaces under the third
corner. -/
lemma a1IsoUnder_pushoutMap {A B C A' B' C' : Pts S} {i : A ⟶ B} {q : A ⟶ C} {i' : A' ⟶ B'}
    {q' : A' ⟶ C'} (hi : ∀ V, Function.Injective (i.app V))
    (hi' : ∀ V, Function.Injective (i'.app V)) {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'}
    (ha : IsA1Equiv (dis.map a)) (hb : IsA1Equiv (dis.map b)) (hc : IsA1Equiv (dis.map c))
    (wi : i ≫ b = a ≫ i') (wq : q ≫ c = a ≫ q') :
    A1IsoUnder (dis.map (pushout.inr i q)) (dis.map (c ≫ pushout.inr i' q')) :=
  .of_equiv _ ((dis.map_comp _ _).symm.trans (congrArg dis.map (pushout.inr_desc _ _ _)))
    (isA1Equiv_pushoutMap hi hi' ha hb hc wi wq)

/-- The pushouts along homotopic maps to `Y`, as spaces under `Y`. -/
lemma a1IsoUnder_pushout_atInt {A B Y : Pts S} {i : A ⟶ B}
    (hi : ∀ V, Function.Injective (i.app V)) (H : timesLine A ⟶ Y) (a : ℤ) {q : A ⟶ Y}
    (h : atInt A a ≫ H = q) :
    A1IsoUnder (dis.map (pushout.inr i q)) (dis.map (pushout.inr (timesLineMap i) H)) := by
  subst h
  have k := a1IsoUnder_pushoutMap hi
    (fun V _ _ h ↦ Prod.ext (hi V (congrArg (fun t ↦ t.1) h)) (congrArg (fun t ↦ t.2) h))
    (isA1Equiv_atInt A a) (isA1Equiv_atInt B a) (c := 𝟙 Y)
    (isA1Equiv_of_isIso (dis.map (𝟙 Y))) (i' := timesLineMap i) (q' := H) rfl (Category.comp_id _)
  rwa [Category.id_comp] at k

variable (S)

/-! ## The octonionic plane -/

/-- *The inclusion of the octonionic line `Q₈` in the plane.* -/
def lineIncl : Qp S 3 ⟶ planeP S := quadricToPole S ≫ (polePart S).ι

/-- In the split Albert algebra the line consists of the matrices with diagonal `(0, -z, 1 + z)` and
a single octonion, in the first place. -/
lemma lineIncl_toAlbert {V : (SmFtSite S)ᵒᵖ} (p : (Qp S 3).obj V) :
    toAlbert ((lineIncl S).app V p).1.1 ((lineIncl S).app V p).1.2.1
        ((lineIncl S).app V p).1.2.2 =
      ⟨![0, -p.1.2.2, 1 + p.1.2.2], ![⟨p.1.1 0, -p.1.2.1 0, ![p.1.1 1, p.1.1 2, p.1.1 3],
        ![p.1.2.1 1, p.1.2.1 2, p.1.2.1 3]⟩, 0, 0]⟩ :=
  toAlbert_lineOfQuadric (R := Fun V.unop) p

/-- *The split octonionic plane is the homotopy cofibre of the octonionic Hopf map, as a space under
the line `Q₈`*, over every scheme: the inclusion of the target of the Hopf map in its cofibre
corresponds to the inclusion of the octonionic line in the plane. -/
theorem octonionicPlane_hopf_under :
    A1IsoUnder (dis.map (pushout.inr (sphIncl S) (hopf S)) : dis.obj (Qp S 3) ⟶ _)
      (dis.map (lineIncl S) ≫ (planeIsoOP2 S).hom) := by
  have h₁ := a1IsoUnder_pushoutMap (sphIncl_injective S) (sphIncl_injective S)
    (a := 𝟙 _) (b := 𝟙 _) (isA1Equiv_of_isIso (dis.map (𝟙 _)))
    (isA1Equiv_of_isIso (dis.map (𝟙 _))) (isA1Equiv_quadricToPole S)
    (i' := sphIncl S) (q' := hopf S ≫ quadricToPole S)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.id_comp _).symm
  have h₂ := a1IsoUnder_pushout_atInt (sphIncl_injective S) (hopfHomotopy S) 0
    (atInt_zero_hopfHomotopy S)
  have h₃ := a1IsoUnder_pushout_atInt (sphIncl_injective S) (hopfHomotopy S) 1
    (atInt_one_hopfHomotopy S)
  have hb : IsA1Equiv (dis.map (octToAff S)) := by
    have e : octToAff S ≫ toPtP (aff8 S) = toPtP (octP S) := rfl
    refine .of_postcomp (a1Contr_aff8 S) ?_
    rw [← Functor.map_comp, e]
    exact a1Contr_octP S
  have h₄ := a1IsoUnder_pushoutMap (sphIncl_injective S) (fun _ _ _ h ↦ Subtype.ext h)
    (isA1Equiv_sphToAff S) hb (c := 𝟙 _) (isA1Equiv_of_isIso (dis.map (𝟙 _)))
    (i' := puncturedIncl S) (q' := attach S) rfl (Category.comp_id (sphToAff S ≫ attach S))
  rw [Category.id_comp] at h₄
  have h₅ : A1IsoUnder (dis.map (pushout.inr (puncturedIncl S) (attach S)))
      (dis.map (polePart S).ι) :=
    .of_equiv _ ((dis.map_comp _ _).symm.trans (congrArg dis.map (pushout.inr_desc _ _ _)))
      (isA1Equiv_plane S)
  have h₆ : A1IsoUnder (dis.map (polePart S).ι) (dis.map (polePart S).ι ≫ (planeIsoOP2 S).hom) :=
    .of_equiv _ rfl (isA1Equiv_of_isIso (planeIsoOP2 S).hom)
  have h := (h₂.trans (h₃.symm.trans (h₄.trans (h₅.trans h₆)))).precomp (dis.map (quadricToPole S))
  rw [← Functor.map_comp, ← Category.assoc, ← Functor.map_comp] at h
  exact h₁.trans h

/-- *The Hopf construction and the line*, over every scheme: up to A¹-equivalences, the inclusion of
the suspension in the homotopy cofibre of the Hopf construction on the product of the split
octonions of norm one is the inclusion of the octonionic line in the plane. -/
theorem octonionicPlane_hopfConstruction_line :
    A1ArrowIso (Arrow.mk (cofibreIncl (hopfConstruction (unitMul S))))
      (Arrow.mk (dis.map (lineIncl S) ≫ (planeIsoOP2 S).hom)) :=
  (hopfConstruction_iso_hopf S).cofibreIncl.trans
    ((a1IsoUnder_homotopyCofibre_dis (sphIncl S) (sphIncl_injective S) (a1Contr_octP S)
      (hopf S)).trans (octonionicPlane_hopf_under S)).arrow

/-! ## The quaternionic plane -/

/-- *The inclusion of the quaternionic line `Q₄` in the plane* `hp2P S`. The line lies in the
complement of the pole, whose points are written as triples `(e, 0, 0)`. -/
def lineIncl₄ : Qp S 1 ⟶ hp2P S :=
  haveI := isIso_hpToTri S
  quadricToHPole S ≫ (hpPole S).ι ≫ inv (hpToTri S)

/-- *The quaternionic projective plane is the homotopy cofibre of the quaternionic Hopf map, as a
space under the line `Q₄`*, over every scheme. -/
theorem quaternionicPlane_hopf_under :
    A1IsoUnder (dis.map (pushout.inr (sphIncl₄ S) (hopf₄ S)) : dis.obj (Qp S 1) ⟶ _)
      (dis.map (lineIncl₄ S)) := by
  have h₁ := a1IsoUnder_pushoutMap (sphIncl₄_injective S) (sphIncl₄_injective S)
    (a := 𝟙 _) (b := 𝟙 _) (isA1Equiv_of_isIso (dis.map (𝟙 _)))
    (isA1Equiv_of_isIso (dis.map (𝟙 _))) (isA1Equiv_quadricToHPole S)
    (i' := sphIncl₄ S) (q' := hopf₄ S ≫ quadricToHPole S)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.id_comp _).symm
  have h₂ := a1IsoUnder_pushout_atInt (sphIncl₄_injective S) (hopfHomotopy₄ S) 0
    (atInt_zero_hopfHomotopy₄ S)
  have h₃ := a1IsoUnder_pushout_atInt (sphIncl₄_injective S) (hopfHomotopy₄ S) 1
    (atInt_one_hopfHomotopy₄ S)
  have hb : IsA1Equiv (dis.map (quatToAff S)) := by
    have e : quatToAff S ≫ toPtP (aff4 S) = toPtP (quatP₂ S) := rfl
    refine .of_postcomp (a1Contr_aff4 S) ?_
    rw [← Functor.map_comp, e]
    exact a1Contr_quatP₂ S
  have h₄ := a1IsoUnder_pushoutMap (sphIncl₄_injective S) (puncturedIncl₄_injective S)
    (isA1Equiv_sphToAff₄ S) hb (c := 𝟙 _) (isA1Equiv_of_isIso (dis.map (𝟙 _)))
    (i' := puncturedIncl₄ S) (q' := attach₄ S) rfl (Category.comp_id (sphToAff₄ S ≫ attach₄ S))
  rw [Category.id_comp] at h₄
  have h₅ : A1IsoUnder (dis.map (pushout.inr (puncturedIncl₄ S) (attach₄ S)))
      (dis.map (hpPole S).ι) :=
    .of_equiv _ ((dis.map_comp _ _).symm.trans (congrArg dis.map (pushout.inr_desc _ _ _)))
      (isA1Equiv_hp2 S)
  have hi := isIso_hpToTri S
  have h₆ : A1IsoUnder (dis.map (hpPole S).ι) (dis.map ((hpPole S).ι ≫ inv (hpToTri S))) :=
    .of_equiv _ (dis.map_comp _ _).symm (isA1Equiv_of_isIso (dis.map (inv (hpToTri S))))
  have h := (h₂.trans (h₃.symm.trans (h₄.trans (h₅.trans h₆)))).precomp
    (dis.map (quadricToHPole S))
  rw [← Functor.map_comp, ← Functor.map_comp] at h
  exact h₁.trans h

/-- *The Hopf construction and the line*, over every scheme: up to A¹-equivalences, the inclusion of
the suspension in the homotopy cofibre of the Hopf construction on the product of the group `SL₂`
is the inclusion of the quaternionic line in the plane. -/
theorem quaternionicPlane_hopfConstruction_line :
    A1ArrowIso (Arrow.mk (cofibreIncl (hopfConstruction (sl₂Mul S))))
      (Arrow.mk (dis.map (lineIncl₄ S))) :=
  (hopfConstruction_iso_hopf₄ S).cofibreIncl.trans
    ((a1IsoUnder_homotopyCofibre_dis (sphIncl₄ S) (sphIncl₄_injective S) (a1Contr_quatP₂ S)
      (hopf₄ S)).trans (quaternionicPlane_hopf_under S)).arrow

end OP2.Symplectic

end AtlasOfSpheres

end
