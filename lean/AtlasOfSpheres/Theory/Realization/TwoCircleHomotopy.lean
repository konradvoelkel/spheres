import AtlasOfSpheres.Theory.Realization.SpectrumRealization
import AtlasOfSpheres.Theory.Realization.StableC2Realization

/-!
# The homotopy groups of spectra suspended by two circles, and of their motivic spectra

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A `CircleSpectrum true` (`SpectrumRealization.lean`) is a `C₂`-spectrum of spaces, suspended by
`S¹` and `S^σ` in turn. Its homotopy groups are

`π_{s,w}(Z) = colim_n π^{C₂}_{m+1+n}(Ω^{(w'+n)σ} Z_{2(N+n)})`

with `N`, `m`, `w'` the start, degree and weight of the motivic sequence of `π_{s,w}`. The `n`-th
term of `π_{s,w}(G(Z))(U)` maps to the `n`-th term here, at a fixed point of `T(U)`, and the two
suspensions correspond: this gives `π_{s,w}(G(Z))(ℝ) ⟶ π_{s,w}(Z)`.

## Main definitions

* `CircleSpectrum.Hom Z Z'`: the maps of spectra.
* `CircleSpectrum.Pi Z s w`, `CircleSpectrum.piMap`: the homotopy groups and the maps on them.
* `CircleSpectrum.c2Sphere`: the sphere, `S^{nρ}` in the even levels.
* `CircleSpectrum.realize`: `π_{s,w}(G(Z))(Spec k) →+ π_{s,w}(Z)`.

## What is not proved

That `Pi c2Sphere s w` is the `C₂`-stem `C2StablePi s w` of `EquivariantStable.lean`. The terms are
those from which `C2StablePi` is built, up to `c2Val`, and the suspensions correspond
(`c2Val_circle`, `c2Val_sign`); the isomorphism of the colimits is not stated here. That the maps of
spectra that induce isomorphisms of all `Pi` are the stable equivalences of `C₂`-spectra.
-/

open CategoryTheory Limits Opposite TauCeti AlgebraicGeometry unitInterval
open scoped Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

open Realization EqSpace MotSpaceFtOn MotSpectrumOn

namespace EqSpace

/-- A point of the iterated loop space is fixed by its values on the cube. -/
lemma loopsIter_ext (ε : Bool) (w : ℕ) (K : EqSpace.{0}) (p p' : ((EqSpace.loopsIter ε w) K).X)
    (h : ∀ s, cubeEval ε w K (s, p) = cubeEval ε w K (s, p')) : p = p' := by
  induction w generalizing K with
  | zero => exact h Fin.elim0
  | succ w ih =>
    refine ih (K.loops ε) p p' fun s ↦ Subtype.ext (ContinuousMap.ext fun r ↦ ?_)
    have := h (Fin.snoc s r)
    rw [cubeEval_succ, cubeEval_succ] at this
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at this
    exact this

/-- A commuting square of families stays one on the iterated loops. -/
lemma Family.loopsIter_comm (ε : Bool) (w : ℕ) {C : TopCat.{0}} {A B A' B' : EqSpace.{0}}
    (Φ : Family C A B) (Ψ : Family C A' B') (f : Family (TopCat.of I) A A')
    (g : Family (TopCat.of I) B B') (h : ∀ c a, g.ν ((0 : I), Φ.ν (c, a)) =
      Ψ.ν (c, f.ν ((0 : I), a))) (c : C) (p : ((EqSpace.loopsIter ε w) A).X) :
    (g.loopsIter ε w).ν ((0 : I), (Φ.loopsIter ε w).ν (c, p)) =
      (Ψ.loopsIter ε w).ν (c, (f.loopsIter ε w).ν ((0 : I), p)) := by
  refine loopsIter_ext ε w B' _ _ fun s ↦ ?_
  rw [Family.cubeEval_loopsIter, Family.cubeEval_loopsIter, Family.cubeEval_loopsIter,
    Family.cubeEval_loopsIter]
  exact h c _

/-- The fixed points of the `w`-fold loops of `K`. -/
abbrev fixLoops (K : EqSpace.{0}) (ε : Bool) (w : ℕ) : Type := ((EqSpace.loopsIter ε w) K).Fix

/-- The base point of `fixLoops`. -/
abbrev fixBase (K : EqSpace.{0}) (ε : Bool) (w : ℕ) : K.fixLoops ε w :=
  ((EqSpace.loopsIter ε w) K).fixPt

/-- A pointed equivariant map. -/
structure Hom (K K' : EqSpace.{0}) where
  /-- The map. -/
  map : C(K.X, K'.X)
  map_pt : map K.pt = K'.pt
  map_act (x) : map (K.act x) = K'.act (map x)

variable {K K' : EqSpace.{0}} (f : EqSpace.Hom K K')

/-- A pointed equivariant map, as a family. -/
def Hom.family : Family (TopCat.of I) K K' where
  ν := f.map.comp ContinuousMap.snd
  right _ := f.map_pt
  act _ x := f.map_act x

/-- The map that it induces on the fixed points of the iterated loops. -/
def Hom.fixMap (ε : Bool) (w : ℕ) : C(K.fixLoops ε w, K'.fixLoops ε w) :=
  (f.family.loopsIter ε w).fix.comp ⟨fun k ↦ ((0 : I), k), by fun_prop⟩

/-- The homomorphism of homotopy groups that it induces. -/
def Hom.piHom (ε : Bool) (n w : ℕ) :
    HomotopyGroup (Fin (n + 1)) (K.fixLoops ε w) (K.fixBase ε w) →*
      HomotopyGroup (Fin (n + 1)) (K'.fixLoops ε w) (K'.fixBase ε w) :=
  HomotopyGroup.mapHom (x := K.fixBase ε w) (y := K'.fixBase ε w) (f.fixMap ε w)
    ((f.family.loopsIter ε w).fix_pt (0 : I))

end EqSpace

namespace CircleSpectrum

variable {c : Bool}

/-! ### Maps of spectra -/

/-- A map of spectra: pointed equivariant maps of the levels that commute with the bonding maps. -/
structure Hom (Z Z' : CircleSpectrum c) where
  /-- The map of level `2n`. -/
  even (n : ℕ) : EqSpace.Hom (Z.even n) (Z'.even n)
  /-- The map of level `2n + 1`. -/
  odd (n : ℕ) : EqSpace.Hom (Z.odd n) (Z'.odd n)
  circ (n : ℕ) (z) (x) : (odd n).map ((Z.circ n).ν (z, x)) = (Z'.circ n).ν (z, (even n).map x)
  sign (n : ℕ) (y) (x) :
    (even (n + 1)).map (Z.sign n (y, x)) = Z'.sign n (y, (odd n).map x)

/-! ### The homotopy groups -/

/-- The `n`-th term of the sequence of `π_{s,w}(Z)`, at start `N`, degree `m` and weight `w`. -/
abbrev term (Z : CircleSpectrum c) (N m w n : ℕ) : Type :=
  HomotopyGroup (Fin (m + n + 1)) ((Z.even (N + n)).fixLoops c (w + n)) ((Z.even (N +
      n)).fixBase c _)

variable {S : Scheme.{0}} {R : Realization S Unit} {l : R.GmLoop c} (G : GmSphere l c)

/-- The step of the sequence: the suspension by the first circle, then by the second. -/
def step (R : Realization S Unit) (l : R.GmLoop c) (G : GmSphere l c) (Z : CircleSpectrum c)
    (N m w n : ℕ) : Z.term N m w n →* Z.term N m w (n + 1) :=
  (Z.signStep l G (N + n) (m + n + 1) (w + n)).comp (Z.circleStep (N + n) (m + n) (w + n))

/-- The terms of the sequence are commutative groups if the first degree `m + 1` is at least `2`. -/
instance (Z : CircleSpectrum c) (N m w n : ℕ) [NeZero m] :
    CommGroup (Z.term N m w n) :=
  have : Nontrivial (Fin (m + n + 1)) := Fin.nontrivial_iff_two_le.2
    (by have := NeZero.pos m; omega)
  HomotopyGroup.commGroup

/-- The sequence whose colimit is `π_{s,w}(Z)`. -/
def sequence (R : Realization S Unit) (l : R.GmLoop c) (G : GmSphere l c) (Z : CircleSpectrum c)
    (N m w : ℕ) [NeZero m] : ℕ ⥤ AddCommGrpCat.{0} :=
  Functor.ofSequence (X := fun n ↦ AddCommGrpCat.of (Additive (Z.term N m w n)))
    fun n ↦ AddCommGrpCat.ofHom (Z.step R l G N m w n).toAdditive

/-- The step of the sequence, as the functor's map. -/
lemma sequence_map_succ {S : Scheme.{0}} (R : Realization S Unit) (l : R.GmLoop c)
    (G : GmSphere l c) (Z : CircleSpectrum c) (N m w n : ℕ) [NeZero m] :
    (Z.sequence R l G N m w).map (homOfLE (n.le_add_right 1)) =
      AddCommGrpCat.ofHom (Z.step R l G N m w n).toAdditive :=
  Functor.ofSequence_map_homOfLE_succ _ n

/-! ### The groups over the complex points of `ℝ` -/

instance (s w : ℤ) : NeZero (stablePiDegree s w) :=
  ⟨Nat.one_le_iff_ne_zero.1 (one_le_stablePiDegree s w)⟩

/-- The sequence of `π_{s,w}(Z)` for a `C₂`-spectrum of spaces `Z`. -/
abbrev c2Sequence (Z : CircleSpectrum true) (s w : ℤ) : ℕ ⥤ AddCommGrpCat.{0} :=
  Z.sequence c2Realization c2GmLoop c2GmSphere (stablePiStart s w) (stablePiDegree s w)
    (stablePiWeight s w)

/-- *The homotopy group `π_{s,w}(Z)`* of a `C₂`-spectrum of spaces suspended by `S¹` and `S^σ` in
turn, for all integers `s`, `w`. -/
def Pi (Z : CircleSpectrum true) (s w : ℤ) : Type := ↑(colimit (Z.c2Sequence s w))

instance (Z : CircleSpectrum true) (s w : ℤ) : AddCommGroup (Z.Pi s w) :=
  inferInstanceAs (AddCommGroup ↑(colimit (Z.c2Sequence s w)))

/-! ### The maps on homotopy groups -/

/-- The map of the `n`-th terms that a map of spectra induces. -/
def Hom.termMap {Z Z' : CircleSpectrum c} (f : Hom Z Z') (N m w n : ℕ) :
    Z.term N m w n →* Z'.term N m w n :=
  (f.even (N + n)).piHom c (m + n) (w + n)

/-- A map of spectra commutes with the suspension by the first circle. -/
lemma Hom.circleStep_termMap {Z Z' : CircleSpectrum c} (f : Hom Z Z') (m n w : ℕ)
    (x : HomotopyGroup (Fin (n + 1)) ((Z.even m).fixLoops c w) ((Z.even m).fixBase c w)) :
    (f.odd m).piHom c (n + 1) w (Z.circleStep m n w x) =
      Z'.circleStep m n w ((f.even m).piHom c n w x) := by
  have h (z : TopCat.of (RepSphere 1 0)) (k : (Z.even m).fixLoops c w) :
      (f.odd m).fixMap c w (((Z.circ m).loopsIter c w).fix (z, k)) =
        ((Z'.circ m).loopsIter c w).fix (z, (f.even m).fixMap c w k) := by
    refine Subtype.ext ?_
    have := Family.loopsIter_comm c w (Z.circ m).toFamily (Z'.circ m).toFamily (f.even m).family
      (f.odd m).family (fun z x ↦ f.circ m z x) z k.val
    rw [← Pairing.loopsIter_toFamily, ← Pairing.loopsIter_toFamily] at this
    exact this
  induction x using Quotient.inductionOn with | h γ
  refine (congrArg _ (HomotopyGroup.congrEquiv_mk _ _)).trans ?_
  refine (HomotopyGroup.map_mk _ _ _).trans (Eq.trans ?_ (HomotopyGroup.congrEquiv_mk _ _).symm)
  refine congrArg _ (GenLoop.ext _ _ fun t ↦ ?_)
  exact h _ _

/-- A map of spectra commutes with the suspension by the second circle. -/
lemma Hom.signStep_termMap {Z Z' : CircleSpectrum c} (f : Hom Z Z') {S : Scheme.{0}}
    {R : Realization S Unit} {l : R.GmLoop c} (G : GmSphere l c) (m n w : ℕ)
    (x : HomotopyGroup (Fin (n + 1)) ((Z.odd m).fixLoops c w) ((Z.odd m).fixBase c w)) :
    (f.even (m + 1)).piHom c n (w + 1) (Z.signStep l G m n w x) =
      Z'.signStep l G m n w ((f.odd m).piHom c n w x) := by
  have h (k : (Z.odd m).fixLoops c w) :
      (f.even (m + 1)).fixMap c (w + 1) (((Z.gmFam R l G m).loopsIter c w).fix ((1 : I), k)) =
        ((Z'.gmFam R l G m).loopsIter c w).fix ((1 : I), (f.odd m).fixMap c w k) := by
    refine Subtype.ext ?_
    exact Family.loopsIter_comm c w (Z.gmFam R l G m) (Z'.gmFam R l G m) (f.odd m).family
      ((f.even (m + 1)).family.loops c)
      (fun r x ↦ Subtype.ext (ContinuousMap.ext fun _ ↦ f.sign m _ x)) (1 : I) k.val
  induction x using Quotient.inductionOn with | h γ
  refine (congrArg _ (HomotopyGroup.map_mk _ _ _)).trans ?_
  refine (HomotopyGroup.map_mk _ _ _).trans (Eq.trans ?_ (HomotopyGroup.map_mk _ _ _).symm)
  refine congrArg _ (GenLoop.ext _ _ fun t ↦ ?_)
  exact h _

/-- *The homomorphism `π_{s,w}(Z) →+ π_{s,w}(Z')` of a map of `C₂`-spectra of spaces.* -/
def piMap {Z Z' : CircleSpectrum true} (f : Hom Z Z') (s w : ℤ) : Z.Pi s w →+ Z'.Pi s w :=
  (colimMap (NatTrans.ofSequence (F := Z.c2Sequence s w) (G := Z'.c2Sequence s w)
    (fun n ↦ AddCommGrpCat.ofHom (f.termMap (stablePiStart s w) (stablePiDegree s w)
      (stablePiWeight s w) n).toAdditive)
    fun n ↦ by
      refine (congrArg (· ≫ _) (Z.sequence_map_succ _ _ _ _ _ _ n)).trans
        (Eq.trans ?_ (congrArg (_ ≫ ·) (Z'.sequence_map_succ _ _ _ _ _ _ n)).symm)
      refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ ?_)
      change HomotopyGroup.map _ _ (Z.signStep _ _ _ _ _ (Z.circleStep _ _ _ x.toMul)) =
        Z'.signStep _ _ _ _ _ (Z'.circleStep _ _ _ (HomotopyGroup.map _ _ x.toMul))
      refine (f.signStep_termMap c2GmSphere _ _ _ _).trans (congrArg _ ?_)
      exact f.circleStep_termMap _ _ _ _)).hom

/-! ### The sphere -/

/-- *The `C₂`-equivariant sphere*: `S^{nρ} = S^{n+nσ}` in level `2n` and `S^{(n+1)+nσ}` in level
`2n + 1`, with the smash maps. -/
def c2Sphere : CircleSpectrum true where
  even n := rep true n n
  odd n := rep true (n + 1) n
  circ n := circlePairing true n n
  sign n := (RepSphere.smash (n + 1) n 0 1).comp ContinuousMap.prodSwap
  sign_right n y := (RepSphere.isSmash (n + 1) n 0 1).apply_left y
  sign_left n k := (RepSphere.isSmash (n + 1) n 0 1).apply_right k
  sign_act n y k := rep_act_smash true (RepSphere.isSmash (n + 1) n 0 1) k y

/-! ### From the motivic spectrum to the homotopy groups of the spectrum -/

section Realize

variable {S : Scheme.{0}} {R : Realization S Unit} {l : R.GmLoop c} (G : GmSphere l c)
  {U : SmFtSite S} (x : R.T.obj U) (hx : R.actOn U () x = x) (Z : CircleSpectrum c)
  (N m w : ℕ) [NeZero m]

omit [NeZero m] in
/-- The levels of the two sequences correspond: a step of the sequence of `π_{s,w}(G(Z))` is a
step of the sequence of `π_{s,w}(Z)` at a fixed point of `T(U)`. -/
lemma levelPi_step (n : ℕ)
    (a : (((Z.motivic R l G).piSequence N m w).obj n).obj (op U)) :
    levelPi l x hx (Z.even (N + n + 1)) (m + n + 1) (w + n + 1)
        (((((Z.motivic R l G).piSequence N m w).map
          (homOfLE (n.le_add_right 1))).app (op U)).hom a) =
      Z.step R l G N m w n (levelPi l x hx (Z.even (N + n)) (m + n) (w + n) a) := by
  have h₁ : ((Z.motivic R l G).piSequence N m w).map (homOfLE (n.le_add_right 1)) =
      motivicSuspension ((Z.motivic R l G).σ (N + n)) (m + n) (w + n) :=
    (MotSpectrumOn.homotopyData S).piSequence_map_succ (Z.motivic R l G) N m w n
  have h₂ := motivicSuspension_eq_circle_comp_gm (Z.circleBond R (N + n))
    (Z.gmBond R l G (N + n)) (m + n) (w + n)
  have h := congrArg (fun φ ↦ (φ.app (op U)).hom a) (h₁.trans h₂)
  refine (congrArg (levelPi l x hx (Z.even (N + n + 1)) (m + n + 1) (w + n + 1)) h).trans ?_
  refine (levelPi_gm l x hx G Z (N + n) (m + n + 1) (w + n) _).trans ?_
  exact congrArg (Z.signStep l G (N + n) (m + n + 1) (w + n))
    (levelPi_circle l x hx Z (N + n) (m + n) (w + n) a)

/-- The term `n` of the sequence of `π_{s,w}(G(Z))(U)` to the colimit of the sequence of `Z`. -/
def realizeLeg (n : ℕ) :
    (((Z.motivic R l G).piSequence N m w).obj n).obj (op U) →*
      Multiplicative ↑(colimit (Z.sequence R l G N m w)) :=
  (AddMonoidHom.toMultiplicativeRight
    (show Additive (Z.term N m w n) →+ ↑(colimit (Z.sequence R l G N m w)) from
      (colimit.ι (Z.sequence R l G N m w) n).hom)).comp
    (levelPi l x hx (Z.even (N + n)) (m + n) (w + n))

lemma realizeLeg_step (n : ℕ)
    (a : (((Z.motivic R l G).piSequence N m w).obj n).obj (op U)) :
    realizeLeg G x hx Z N m w (n + 1)
        (((((Z.motivic R l G).piSequence N m w).map
          (homOfLE (n.le_add_right 1))).app (op U)).hom a) =
      realizeLeg G x hx Z N m w n a := by
  refine (congrArg (fun y ↦ Multiplicative.ofAdd
    ((colimit.ι (Z.sequence R l G N m w) (n + 1)).hom (Additive.ofMul y)))
      (levelPi_step G x hx Z N m w n a)).trans (congrArg Multiplicative.ofAdd ?_)
  have h := (congrArg (· ≫ colimit.ι (Z.sequence R l G N m w) (n + 1))
    (Z.sequence_map_succ R l G N m w n)).symm.trans
      (colimit.w (Z.sequence R l G N m w) (homOfLE (n.le_add_right 1)))
  exact ConcreteCategory.congr_hom h _

end Realize

/-- *The homomorphism `π_{s,w}(G(Z))(ℝ) →+ π_{s,w}(Z)`* for a `C₂`-spectrum of spaces `Z`: what
`C₂`-equivariant Betti realization does to a class that comes through `G(Z)`. -/
def c2Realize (Z : CircleSpectrum true) (s w : ℤ) :
    (baseSections (.of ℝ) AddCommGrpCat.{0}).obj
      ((Z.motivic c2Realization c2GmLoop c2GmSphere).stablePi s w) →+ Z.Pi s w :=
  colimSectionsHom (.of ℝ) _
    (realizeLeg c2GmSphere (basePt .complex) (basePt_fixed _) Z (stablePiStart s w)
      (stablePiDegree s w) (stablePiWeight s w))
    (realizeLeg_step c2GmSphere (basePt .complex) (basePt_fixed _) Z (stablePiStart s w)
      (stablePiDegree s w) (stablePiWeight s w))

end CircleSpectrum

end AtlasOfSpheres

end
