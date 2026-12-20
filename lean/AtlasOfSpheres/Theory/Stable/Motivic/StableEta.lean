import AtlasOfSpheres.Theory.Stable.Motivic.MotivicSpectrum
import AtlasOfSpheres.Theory.Motivic.EtaMotivic
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Multiplication by `η` on the homotopy sheaves of a motivic spectrum

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For a motivic spectrum `E` over a scheme `S` and integers `s`, `w`, the map

`η : π_{s,w}(E) ⟶ π_{s+1,w+1}(E)`

of homotopy sheaves, natural in `E` and defined on `SH(S)`. With it "`η` acts invertibly on `E`" is
a property of the objects of `SH(S)`, as "`ℓ` acts invertibly" is, and the completion at `η` is
stated in `MotivicCompletion.lean`.

## The route

`π_{s,w}(E)` is the colimit over `n` of the sheaves of `π_{s+2M,w+M}(E_M)`, `M = N + n`, along the
suspension maps. The unstable `η` (`MotSpaceFtOn.motivicEta`, `EtaMotivic.lean`) needs a weight at
least `1`, so a term is first suspended once and then multiplied by `η`
(`MotSpectrumOn.etaStep`). The result is a term of the sequence of `π_{s+1,w+1}(E)`, `k` places
further (the two sequences may start at different spheres), up to an equality of indices
(`MotSpectrumOn.piCast`). These maps commute with the suspension maps because the unstable `η`
does (`motivicSuspension_motivicEta`), so they are a map of sequences into the shifted sequence
(`MotSpectrumOn.etaSeq`) and induce a map of the colimits (`MotSpectrumOn.stablePiEta`). It is
natural in the spectrum, so it descends to `SH(S)` (`MotSpectrumOn.SH.stablePiEta`).

## Main definitions and results

* `MotSpectrumOn.stablePiEta s w`: the natural transformation `η : π_{s,w} ⟶ π_{s+1,w+1}` of
  functors on spectra.
* `MotSpectrumOn.ι_stablePiEtaApp`: **on the `n`-th term of the sequence, `η` is the suspension
  followed by the unstable `η`**, as a map to the term `k + n` of the sequence of `π_{s+1,w+1}`.
* `MotSpectrumOn.SH.stablePiEta s w`: the same natural transformation on `SH(S)`, and
  `MotSpectrumOn.SH.stablePiEta_app_toSH`: on a spectrum it is the map above.
* `MotSpectrumOn.SH.IsEtaPeriodic`: **`η` acts invertibly on all homotopy sheaves of an object of
  `SH(S)`**.

## What is and is not proved

What the unstable `η` rests on is inherited (`EtaMotivic.lean`): that it is the multiplication by
the Hopf map `S^{3,2} ⟶ S^{2,1}`, up to a sign, is not formalized. A sign does not change whether
the map is invertible. Not formalized either: that `η` on the homotopy sheaves is induced by a map
`Σ^{1,1} E ⟶ E` in `SH(S)` (there is no suspension on our `SH(S)`), so that "`η` acts invertibly on
the homotopy sheaves" is `E/η = 0`.

## Generality

Any base scheme and any `S¹ ∧ 𝔾ₘ`-spectrum of pointed motivic spaces; nothing is special to the
sphere. `MotSpectrumOn.etaSeq` is stated for any two sequences of homotopy presheaves of the same
spectrum whose indices differ as those of `π_{s,w}` and `π_{s+1,w+1}` do; `stablePiEta` is its
case for the starts chosen in `MotivicStable.lean`.

## References

No source was read for this file; the construction of `η` on the colimit is ours.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TauCeti

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

open MotSpaceFtOn

namespace MotSpectrumOn

/-! ### Equal indices -/

/-- The homotopy presheaves of the spaces of a spectrum along equalities of the three indices: the
index of the space, the simplicial degree and the weight. -/
def piCast (E : MotSpectrumOn S) {M M' d d' v v' : ℕ} (hM : M = M') (hd : d = d') (hv : v = v') :
    motivicPiPresheaf (E.obj M) d v ⟶ motivicPiPresheaf (E.obj M') d' v' :=
  eqToHom (by subst hM hd hv; rfl)

/-- The suspension map commutes with the identification along equal indices. -/
lemma piCast_motivicSuspension (E : MotSpectrumOn S) {M M' d d' v v' : ℕ} (hM : M = M')
    (hd : d = d') (hv : v = v') :
    E.piCast hM hd hv ≫ motivicSuspension (E.σ M') d' v' =
      motivicSuspension (E.σ M) d v ≫
        E.piCast (congrArg (· + 1) hM) (congrArg (· + 1) hd) (congrArg (· + 1) hv) := by
  subst hM hd hv
  simp [piCast]

/-- A map of spectra commutes with the identification along equal indices. -/
lemma motivicPiPresheafMap_piCast {E F : MotSpectrumOn S} (f : E ⟶ F) {M M' d d' v v' : ℕ}
    (hM : M = M') (hd : d = d') (hv : v = v') :
    motivicPiPresheafMap (f.app M) d v ≫ F.piCast hM hd hv =
      E.piCast hM hd hv ≫ motivicPiPresheafMap (f.app M') d' v' := by
  subst hM hd hv
  simp [piCast]

/-! ### Suspension followed by `η` -/

/-- The suspension map of the `n`-th term of the sequence `π_{a,b}(E_N) ⟶ π_{a+2,b+1}(E_{N+1}) ⟶ ⋯`
followed by `η`: the map `π_{a,b}(E_M) ⟶ π_{a+3,b+2}(E_{M+1})` for `M = N + n`. After the suspension
the weight is at least `1`, as the unstable `η` needs. -/
def etaStep (E : MotSpectrumOn S) (N m w n : ℕ) :
    motivicPiPresheaf (E.obj (N + n)) (m + n) (w + n) ⟶
      motivicPiPresheaf (E.obj (N + n + 1)) (m + n + 1) (w + n + 2) :=
  motivicSuspension (E.σ (N + n)) (m + n) (w + n) ≫
    motivicEta (E.obj (N + n + 1)) (Nat.le_add_left 1 (m + n)) (w + n)

/-- **Suspension followed by `η` commutes with the suspension maps**, because the unstable `η`
does (`motivicSuspension_motivicEta`). -/
theorem etaStep_motivicSuspension (E : MotSpectrumOn S) (N m w n : ℕ) :
    E.etaStep N m w n ≫ motivicSuspension (E.σ (N + n + 1)) (m + n + 1) (w + n + 2) =
      motivicSuspension (E.σ (N + n)) (m + n) (w + n) ≫ E.etaStep N m w (n + 1) :=
  (Category.assoc _ _ _).trans (congrArg (motivicSuspension (E.σ (N + n)) (m + n) (w + n) ≫ ·)
    (motivicSuspension_motivicEta (E.σ (N + n + 1)) (Nat.le_add_left 1 (m + n)) (w + n)).symm)

/-- Suspension followed by `η` is natural in the spectrum. -/
lemma motivicPiPresheafMap_etaStep {E F : MotSpectrumOn S} (f : E ⟶ F) (N m w n : ℕ) :
    motivicPiPresheafMap (f.app (N + n)) (m + n) (w + n) ≫ F.etaStep N m w n =
      E.etaStep N m w n ≫ motivicPiPresheafMap (f.app (N + n + 1)) (m + n + 1) (w + n + 2) := by
  unfold etaStep
  rw [← Category.assoc, ← motivicSuspension_natural (f.comm (N + n)) (m + n) (w + n),
    Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (motivicPiPresheafMap_motivicEta (f.app (N + n + 1)) _ (w + n))

/-! ### The map of sequences -/

/-- The sequence `n ↦ k + n` of natural numbers, as a functor. -/
def shiftBy (k : ℕ) : ℕ ⥤ ℕ :=
  Monotone.functor (f := fun n ↦ k + n) fun _ _ h ↦ Nat.add_le_add_left h k

section Seq

variable (N m w N' m' w' k : ℕ) (hN : N + 1 = N' + k) (hm : m + 1 = m' + k)
  (hw : w + 2 = w' + k)

/-- The map of the sequence of `π_{a,b}(E_N)` of a spectrum `E` into the sequence of
`π_{a+1,b+1}(E_{N'})`, shifted by `k`: on the `n`-th term the suspension followed by `η`
(`etaStep`), which is the term `k + n` of the second sequence when their indices differ as the
hypotheses say. -/
def etaSeqApp (E : MotSpectrumOn S) : E.piSequence N m w ⟶ shiftBy k ⋙ E.piSequence N' m' w' :=
  NatTrans.ofSequence (G := shiftBy k ⋙ E.piSequence N' m' w')
    (fun n ↦ E.etaStep N m w n ≫
      E.piCast (M' := N' + (k + n)) (d' := m' + (k + n)) (v' := w' + (k + n))
        (by omega) (by omega) (by omega))
    fun n ↦ by
      have hR : (shiftBy k ⋙ E.piSequence N' m' w').map (homOfLE (n.le_add_right 1)) =
          motivicSuspension (E.σ (N' + (k + n))) (m' + (k + n)) (w' + (k + n)) :=
        Functor.ofSequence_map_homOfLE_succ _ (k + n)
      have hL : (E.piSequence N m w).map (homOfLE (n.le_add_right 1)) =
          motivicSuspension (E.σ (N + n)) (m + n) (w + n) :=
        Functor.ofSequence_map_homOfLE_succ _ n
      rw [hR, hL]
      exact ((Category.assoc _ _ _).trans
        ((congrArg (E.etaStep N m w n ≫ ·) (E.piCast_motivicSuspension _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ E.piCast _ _ _) (E.etaStep_motivicSuspension N m w n)).trans
              (Category.assoc _ _ _))))).symm

/-- The `n`-th component of the map of sequences. -/
lemma etaSeqApp_app (E : MotSpectrumOn S) (n : ℕ) :
    (etaSeqApp N m w N' m' w' k hN hm hw E).app n = E.etaStep N m w n ≫
      E.piCast (M' := N' + (k + n)) (d' := m' + (k + n)) (v' := w' + (k + n))
        (by omega) (by omega) (by omega) :=
  rfl

/-- **Suspension followed by `η`, as a map of the sequences of homotopy presheaves**, natural in
the spectrum. -/
def etaSeq : piSequenceFunctor (S := S) N m w ⟶
    piSequenceFunctor N' m' w' ⋙ (Functor.whiskeringLeft ℕ ℕ _).obj (shiftBy k) where
  app E := etaSeqApp N m w N' m' w' k hN hm hw E
  naturality E F f := by
    ext n : 2
    change motivicPiPresheafMap (f.app (N + n)) (m + n) (w + n) ≫
        (F.etaStep N m w n ≫ F.piCast _ _ _) =
      (E.etaStep N m w n ≫ E.piCast _ _ _) ≫
        motivicPiPresheafMap (f.app (N' + (k + n))) (m' + (k + n)) (w' + (k + n))
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ F.piCast _ _ _) (motivicPiPresheafMap_etaStep f N m w n)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (E.etaStep N m w n ≫ ·) (motivicPiPresheafMap_piCast f _ _ _)).trans
            (Category.assoc _ _ _).symm)))

end Seq

/-! ### `η` on the homotopy sheaves -/

/-- The number of places by which the sequence of `π_{s+1,w+1}` is ahead of the one of `π_{s,w}`
after one suspension: the difference of their starts, plus one. -/
def etaShift (s w : ℤ) : ℕ := stablePiStart s w - stablePiStart (s + 1) (w + 1) + 1

/-- The start of the stable sequence moves by `etaShift` under `(s, w) ↦ (s + 1, w + 1)`. -/
lemma stablePiStart_add_one (s w : ℤ) :
    stablePiStart s w + 1 = stablePiStart (s + 1) (w + 1) + etaShift s w := by
  unfold etaShift stablePiStart; omega

/-- The simplicial degree at the start moves by `etaShift` under `(s, w) ↦ (s + 1, w + 1)`. -/
lemma stablePiDegree_add_one (s w : ℤ) :
    stablePiDegree s w + 1 = stablePiDegree (s + 1) (w + 1) + etaShift s w := by
  unfold etaShift stablePiDegree stablePiStart; omega

/-- The weight at the start moves by `etaShift` under `(s, w) ↦ (s + 1, w + 1)`. -/
lemma stablePiWeight_add_two (s w : ℤ) :
    stablePiWeight s w + 2 = stablePiWeight (s + 1) (w + 1) + etaShift s w := by
  unfold etaShift stablePiWeight stablePiStart; omega

/-- **Multiplication by `η` on the homotopy sheaves of a spectrum**, `π_{s,w}(E) ⟶ π_{s+1,w+1}(E)`:
the map of colimits induced by the suspension followed by the unstable `η` on the terms
(`etaSeq`). -/
def stablePiEtaApp (E : MotSpectrumOn S) (s w : ℤ) : E.stablePi s w ⟶ E.stablePi (s + 1) (w + 1) :=
  colimMap (Functor.whiskerRight ((etaSeq _ _ _ _ _ _ _ (stablePiStart_add_one s w)
      (stablePiDegree_add_one s w) (stablePiWeight_add_two s w)).app E) (abSheafifyFunctor S)) ≫
    colimit.pre (E.piSequence (stablePiStart (s + 1) (w + 1)) (stablePiDegree (s + 1) (w + 1))
      (stablePiWeight (s + 1) (w + 1)) ⋙ abSheafifyFunctor S) (shiftBy (etaShift s w))

/-- **On the `n`-th term of the sequence, `η` is the suspension followed by the unstable `η`**, a
map to the term `etaShift s w + n` of the sequence of `π_{s+1,w+1}(E)`. -/
theorem ι_stablePiEtaApp (E : MotSpectrumOn S) (s w : ℤ) (n : ℕ) :
    stablePi.ι E s w n ≫ E.stablePiEtaApp s w =
      (abSheafifyFunctor S).map ((etaSeqApp _ _ _ _ _ _ _ (stablePiStart_add_one s w)
        (stablePiDegree_add_one s w) (stablePiWeight_add_two s w) E).app n) ≫
        stablePi.ι E (s + 1) (w + 1) (etaShift s w + n) :=
  (ι_colimMap_assoc _ n _).trans
    (congrArg (_ ≫ ·) (colimit.ι_pre (E.piSequence (stablePiStart (s + 1) (w + 1))
      (stablePiDegree (s + 1) (w + 1)) (stablePiWeight (s + 1) (w + 1)) ⋙ abSheafifyFunctor S)
      (shiftBy (etaShift s w)) n))

/-- The map that a map of spectra induces on `π_{s,w}`, on the `n`-th term of the sequence. -/
lemma ι_stablePiFunctor_map {E F : MotSpectrumOn S} (f : E ⟶ F) (s w : ℤ) (n : ℕ) :
    stablePi.ι E s w n ≫ (stablePiFunctor s w).map f =
      (abSheafifyFunctor S).map (motivicPiPresheafMap (f.app (stablePiStart s w + n))
        (stablePiDegree s w + n) (stablePiWeight s w + n)) ≫ stablePi.ι F s w n :=
  ι_colimMap _ n

/-- **Multiplication by `η`, as a natural transformation** `π_{s,w} ⟶ π_{s+1,w+1}` of functors on
the spectra. -/
def stablePiEta (s w : ℤ) : stablePiFunctor (S := S) s w ⟶ stablePiFunctor (s + 1) (w + 1) where
  app E := E.stablePiEtaApp s w
  naturality E F f := colimit.hom_ext fun n ↦ by
    have h := congrArg (abSheafifyFunctor S).map (NatTrans.congr_app
      ((etaSeq _ _ _ _ _ _ _ (stablePiStart_add_one s w) (stablePiDegree_add_one s w)
        (stablePiWeight_add_two s w)).naturality f) n)
    have hAB := ((abSheafifyFunctor S).map_comp _ _).symm.trans
      (h.trans ((abSheafifyFunctor S).map_comp _ _))
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ F.stablePiEtaApp s w) (ι_stablePiFunctor_map f s w n)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (ι_stablePiEtaApp F s w n)).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ stablePi.ι F (s + 1) (w + 1) (etaShift s w + n)) hAB).trans
                ((Category.assoc _ _ _).trans
                  ((congrArg (_ ≫ ·)
                    (ι_stablePiFunctor_map f (s + 1) (w + 1) (etaShift s w + n)).symm).trans
                    ((Category.assoc _ _ _).symm.trans
                      ((congrArg (· ≫ (stablePiFunctor (s + 1) (w + 1)).map f)
                        (ι_stablePiEtaApp E s w n).symm).trans (Category.assoc _ _ _))))))))))

/-! ### `η` on `SH(S)` -/

/-- The homotopy sheaf `π_{s,w}` on `SH(S)` is the functor induced by `π_{s,w}` on spectra. -/
instance (s w : ℤ) : Localization.Lifting (toSH S) (piIsomorphisms S) (stablePiFunctor s w)
    (SH.stablePi s w) :=
  ⟨eqToIso ((homotopyData S).toStable_comp_stablePiLocalized s w)⟩

namespace SH

/-- **Multiplication by `η` on `SH(S)`**: the natural transformation
`η : π_{s,w} ⟶ π_{s+1,w+1}` of the homotopy sheaves, induced by the one on spectra
(`MotSpectrumOn.stablePiEta`). -/
def stablePiEta (s w : ℤ) : stablePi (S := S) s w ⟶ stablePi (s + 1) (w + 1) :=
  Localization.liftNatTrans (toSH S) (piIsomorphisms S) (stablePiFunctor s w)
    (stablePiFunctor (s + 1) (w + 1)) _ _ (MotSpectrumOn.stablePiEta s w)

/-- On a spectrum, `η` on `SH(S)` is `η` on the homotopy sheaves of the spectrum. -/
lemma stablePiEta_app_toSH (s w : ℤ) (E : MotSpectrumOn S) :
    (stablePiEta s w).app ((toSH S).obj E) =
      (eqToHom ((homotopyData S).toStable_comp_stablePiLocalized s w)).app E ≫
        E.stablePiEtaApp s w ≫
        (eqToHom ((homotopyData S).toStable_comp_stablePiLocalized (s + 1) (w + 1)).symm).app E :=
  Localization.liftNatTrans_app (toSH S) (piIsomorphisms S) (stablePiFunctor s w)
    (stablePiFunctor (s + 1) (w + 1)) _ _ (MotSpectrumOn.stablePiEta s w) E

/-- **`η` acts invertibly on all homotopy sheaves of `Z`**: the maps
`η : π_{s,w}(Z) ⟶ π_{s+1,w+1}(Z)` are isomorphisms for all `s`, `w`. A property of the objects of
`SH(S)`. It is meant to be the class of the `η`-periodic objects of the literature, the ones with
`Z/η = 0` (not formalized: there is no cofibre in our `SH(S)`, and the map `η` here is the
multiplication by the Hopf map only as far as `EtaMotivic.lean` says). -/
def IsEtaPeriodic : ObjectProperty (SH S) :=
  fun Z ↦ ∀ s w : ℤ, IsIso ((stablePiEta s w).app Z)

/-- Being `η`-periodic is invariant under isomorphism. -/
instance : (IsEtaPeriodic (S := S)).IsClosedUnderIsomorphisms where
  of_iso e h s w :=
    have := h s w
    (NatTrans.isIso_app_iff_of_iso (stablePiEta s w) e).1 inferInstance

end SH

end MotSpectrumOn

end AtlasOfSpheres
