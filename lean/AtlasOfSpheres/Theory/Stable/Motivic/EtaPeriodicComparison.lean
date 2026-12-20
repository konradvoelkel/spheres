import AtlasOfSpheres.Theory.Stable.Motivic.StableEta
import Mathlib.CategoryTheory.Limits.Fubini
import Mathlib.CategoryTheory.Filtered.Final

/-!
# The `η`-periodic homotopy sheaves: the colimit along `η` on `SH(S)` and the diagonal

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Two descriptions of the homotopy sheaf `π_m(𝟙[η⁻¹])` of the `η`-periodic motivic sphere, and **a
proof that they agree**.

* `MotSpectrumOn.SH.etaColimPi E s w`: for an object `E` of `SH(S)`, the colimit
  `colim_j π_{s+j,w+j}(E)` along `η` (`MotSpectrumOn.SH.stablePiEta`, `StableEta.lean`).
* `etaPeriodicPi S m` (`EtaMotivic.lean`): the colimit of the *unstable* sheaves
  `π_{m+M+1+2j,1+2j}(S^{2M,M})`, `M = N + j`, along the suspension followed by the unstable `η`.

Its `j`-th term is a term of the sequence of `π_{s_j,w_j}(𝟙)` with `w_j = j + 1 - N` and
`s_j = m + w_j`, and its step is the step of `η` on that sequence (`MotSpectrumOn.etaStepAt`). So
the inclusions of the terms into `π_{s_j,w_j}(𝟙)` form a cocone, and `etaPeriodicPiToEtaColimPi` is
the induced map
$$\pi_m(\mathbb 1[\eta^{-1}]) \longrightarrow \operatorname{colim}_j \pi_{s_0+j,w_0+j}(\mathbb 1).$$

## The route: cofinality

Let `D(p, q)` be the sheaf of `π(E_{M+p})` reached from a first term by `p` suspensions and `q`
unstable `η`s, the latter without a suspension (`MotSpaceFtOn.motivicEta`). The squares commute
(`motivicSuspension_motivicEta`), so `D` is a functor `ℕ ⥤ ℕ ⥤ _`
(`MotSpectrumOn.etaDouble`). For the sphere and the indices of `etaPeriodicPi`, every row starts at
the same sphere `S^{2N,N}`, so

* the colimit of row `q` is `π_{s_0+q,w_0+q}(𝟙)`, and the map induced by one unstable `η` is `η`
  on `π_{*,*}`: on a term, `η` (a suspension followed by the unstable `η`) is the unstable `η`
  followed by a suspension, which the colimit identifies (`ιAt_stablePiEtaApp_motivicEta`). So the
  colimit of the colimits of the rows is `etaColimPi` (`etaDoubleColimToEtaSequence`);
* the diagonal `j ↦ D(j, j)` is the sequence of `etaPeriodicPi` (`etaPeriodicToDiag`);
* the diagonal of `ℕ` is final, so the colimit of the diagonal is the colimit of the colimits of
  the rows (`colimitDiagUncurryIso`: `Functor.final_diag_of_isFiltered` and Fubini).

## Main definitions and results

* `MotSpectrumOn.stablePi.ιAt`: the inclusion of a term of the sequence of `π_{s,w}(E)` into
  `π_{s,w}(E)`, given by its three indices; `ιAt_stablePiEtaApp`: **`η` on the term is the
  suspension followed by the unstable `η`**, at any indices; `ιAt_stablePiEtaApp_motivicEta`:
  **it is also the unstable `η` alone**, into the term of the same sphere.
* `MotSpectrumOn.SH.etaSequence`, `MotSpectrumOn.SH.etaColimPi`: the sequence along `η` on
  `SH(S)` and its colimit.
* `MotSpectrumOn.etaDouble`: the double sequence of suspensions and unstable `η`s of a spectrum;
  `MotSpectrumOn.etaDoubleColimToEtaSequence`: its rows and the sequence along `η`.
* `colimitDiagUncurryIso`: for a filtered `J` and `F : J ⥤ J ⥤ C`, the colimit of the diagonal is
  the colimit of the colimits of the rows.
* `etaPeriodicPiToEtaColimPi S m`, `ι_etaPeriodicPiToEtaColimPi`: the comparison; on the `j`-th
  term it is the inclusion into `π_{s_j,w_j}(𝟙)` followed by the one into the colimit.
* `isIso_etaPeriodicPiToEtaColimPi`: **the comparison is an isomorphism.**

What `η` rests on is inherited (`EtaMotivic.lean`, `StableEta.lean`): that the unstable `η` is
the multiplication by the Hopf map is not formalized. The isomorphism holds for the maps as they
are defined, whatever they are.

## Generality

`ιAt`, `ιAt_stablePiEtaApp`, `ιAt_stablePiEtaApp_motivicEta`, the double sequence and
`etaDoubleColimToEtaSequence` hold for every spectrum, `etaColimPi` for every object of `SH(S)`,
and `colimitDiagUncurryIso` for every filtered category (a candidate for mathlib). Only the
comparison is about the sphere, because `etaPeriodicPi` is.

## References

No source was read for this file; the comparison is ours.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

namespace MotSpectrumOn

/-- The suspension followed by the unstable `η`, `π_{a,b}(E_M) ⟶ π_{a+3,b+2}(E_{M+1})`, at any
indices; `etaStep` is the case of the `n`-th term of a sequence. -/
def etaStepAt (E : MotSpectrumOn S) (M d v : ℕ) :
    motivicPiPresheaf (E.obj M) d v ⟶ motivicPiPresheaf (E.obj (M + 1)) (d + 1) (v + 2) :=
  MotSpaceFtOn.motivicSuspension (E.σ M) d v ≫
    MotSpaceFtOn.motivicEta (E.obj (M + 1)) (Nat.le_add_left 1 d) v

/-- `etaStep` is `etaStepAt` at the indices of the `n`-th term. -/
lemma etaStep_eq_etaStepAt (E : MotSpectrumOn S) (N m w n : ℕ) :
    E.etaStep N m w n = E.etaStepAt (N + n) (m + n) (w + n) :=
  rfl

/-- The inclusion of the term `π_{d+1+v,v}(E_M)` of the sequence of `π_{s,w}(E)`, the term number
`i`, into `π_{s,w}(E)`. -/
def stablePi.ιAt (E : MotSpectrumOn S) (s w : ℤ) (i M d v : ℕ) (hM : stablePiStart s w + i = M)
    (hd : stablePiDegree s w + i = d) (hv : stablePiWeight s w + i = v) :
    motivicPiAb (E.obj M) d v ⟶ E.stablePi s w :=
  (abSheafifyFunctor S).map (E.piCast hM.symm hd.symm hv.symm) ≫ stablePi.ι E s w i

/-- The inclusion of a term does not depend on how its integers are written. -/
lemma stablePi.ιAt_comp_eqToHom (E : MotSpectrumOn S) {s s' w w' : ℤ} (hs : s = s') (hw : w = w')
    {X : AbSheafOn S} (h : E.stablePi s w = X) (h' : E.stablePi s' w' = X) {i i' M d v : ℕ}
    (hM : stablePiStart s w + i = M) (hd : stablePiDegree s w + i = d)
    (hv : stablePiWeight s w + i = v) (hM' : stablePiStart s' w' + i' = M)
    (hd' : stablePiDegree s' w' + i' = d) (hv' : stablePiWeight s' w' + i' = v) :
    stablePi.ιAt E s w i M d v hM hd hv ≫ eqToHom h =
      stablePi.ιAt E s' w' i' M d v hM' hd' hv' ≫ eqToHom h' := by
  subst hs hw
  obtain rfl : i = i' := by omega
  rfl

/-- **On a term, `η` is the suspension followed by the unstable `η`**: the term `π_{d+1+v,v}(E_M)`
of the sequence of `π_{s,w}(E)` goes to the term `π_{d+4+v,v+2}(E_{M+1})` of the sequence of
`π_{s+1,w+1}(E)`.

Proof: after the indices are put in place, this is `ι_stablePiEtaApp`. -/
theorem stablePi.ιAt_stablePiEtaApp (E : MotSpectrumOn S) (s w : ℤ) {i i' M d v : ℕ}
    (hM : stablePiStart s w + i = M) (hd : stablePiDegree s w + i = d)
    (hv : stablePiWeight s w + i = v) (hM' : stablePiStart (s + 1) (w + 1) + i' = M + 1)
    (hd' : stablePiDegree (s + 1) (w + 1) + i' = d + 1)
    (hv' : stablePiWeight (s + 1) (w + 1) + i' = v + 2) :
    stablePi.ιAt E s w i M d v hM hd hv ≫ E.stablePiEtaApp s w =
      (abSheafifyFunctor S).map (E.etaStepAt M d v) ≫
        stablePi.ιAt E (s + 1) (w + 1) i' (M + 1) (d + 1) (v + 2) hM' hd' hv' := by
  subst hM hd hv
  obtain rfl : i' = etaShift s w + i := by
    have := stablePiStart_add_one s w
    omega
  exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (ι_stablePiEtaApp E s w i)).trans <|
    ((congrArg (· ≫ _) ((abSheafifyFunctor S).map_id _)).trans (Category.id_comp _)).trans <|
      (congrArg (· ≫ _) ((abSheafifyFunctor S).map_comp _ _)).trans (Category.assoc _ _ _)

/-- The identification along equal indices is an isomorphism. -/
instance isIso_piCast (E : MotSpectrumOn S) {M M' d d' v v' : ℕ} (hM : M = M') (hd : d = d')
    (hv : v = v') : IsIso (E.piCast hM hd hv) := by
  unfold piCast
  infer_instance

/-- The inclusion of a term does not see an identification of its indices. -/
lemma stablePi.piCast_ιAt (E : MotSpectrumOn S) (s w : ℤ) {i M M' d d' v v' : ℕ} (hM : M = M')
    (hd : d = d') (hv : v = v') (hM' : stablePiStart s w + i = M')
    (hd' : stablePiDegree s w + i = d') (hv' : stablePiWeight s w + i = v') :
    (abSheafifyFunctor S).map (E.piCast hM hd hv) ≫ stablePi.ιAt E s w i M' d' v' hM' hd' hv' =
      stablePi.ιAt E s w i M d v (hM'.trans hM.symm) (hd'.trans hd.symm) (hv'.trans hv.symm) := by
  subst hM hd hv
  simp only [piCast, eqToHom_refl]
  exact (congrArg (· ≫ _) ((abSheafifyFunctor S).map_id _)).trans (Category.id_comp _)

/-- At the indices of the `i`-th term, `ιAt` is the inclusion `stablePi.ι`. -/
lemma stablePi.ιAt_self (E : MotSpectrumOn S) (s w : ℤ) (i : ℕ) :
    stablePi.ιAt E s w i _ _ _ rfl rfl rfl = stablePi.ι E s w i := by
  simp only [stablePi.ιAt, piCast, eqToHom_refl]
  exact (congrArg (· ≫ stablePi.ι E s w i) ((abSheafifyFunctor S).map_id _)).trans
    (Category.id_comp _)

/-- The inclusion of a term does not depend on how its place in the sequence is written. -/
lemma stablePi.ιAt_congr (E : MotSpectrumOn S) (s w : ℤ) {i i' M d v : ℕ}
    (hM : stablePiStart s w + i = M) (hd : stablePiDegree s w + i = d)
    (hv : stablePiWeight s w + i = v) (hM' : stablePiStart s w + i' = M)
    (hd' : stablePiDegree s w + i' = d) (hv' : stablePiWeight s w + i' = v) :
    stablePi.ιAt E s w i M d v hM hd hv = stablePi.ιAt E s w i' M d v hM' hd' hv' := by
  obtain rfl : i = i' := by omega
  rfl

/-- The inclusion of a term is the inclusion of its suspension, the next term. -/
lemma stablePi.ιAt_motivicSuspension (E : MotSpectrumOn S) (s w : ℤ) {i M d v : ℕ}
    (hM : stablePiStart s w + i = M) (hd : stablePiDegree s w + i = d)
    (hv : stablePiWeight s w + i = v) (hM' : stablePiStart s w + (i + 1) = M + 1)
    (hd' : stablePiDegree s w + (i + 1) = d + 1) (hv' : stablePiWeight s w + (i + 1) = v + 1) :
    (abSheafifyFunctor S).map (MotSpaceFtOn.motivicSuspension (E.σ M) d v) ≫
        stablePi.ιAt E s w (i + 1) (M + 1) (d + 1) (v + 1) hM' hd' hv' =
      stablePi.ιAt E s w i M d v hM hd hv := by
  have hσ : (E.piSequence (stablePiStart s w) (stablePiDegree s w) (stablePiWeight s w)).map
      (homOfLE (i.le_add_right 1)) = MotSpaceFtOn.motivicSuspension (E.σ (stablePiStart s w + i))
        (stablePiDegree s w + i) (stablePiWeight s w + i) :=
    Functor.ofSequence_map_homOfLE_succ _ i
  have h := colimit.w (E.piSequence (stablePiStart s w) (stablePiDegree s w)
    (stablePiWeight s w) ⋙ abSheafifyFunctor S) (homOfLE (i.le_add_right 1))
  rw [Functor.comp_map, hσ] at h
  unfold stablePi.ιAt stablePi.ι SequentialSpectrum.HomotopyData.stablePi.ι
  refine Eq.trans ?_ (congrArg (_ ≫ ·) h)
  exact ((Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _)
    (((abSheafifyFunctor S).map_comp _ _).symm.trans <| (congrArg (abSheafifyFunctor S).map
      (E.piCast_motivicSuspension hM.symm hd.symm hv.symm)).trans
        ((abSheafifyFunctor S).map_comp _ _))).trans (Category.assoc _ _ _)).symm

/-- **On a term, `η` is the unstable `η`, without a suspension**: the term `π_{d+2+u,u+1}(E_M)` of
the sequence of `π_{s,w}(E)` goes to the term `π_{d+3+u,u+2}(E_M)` of the sequence of
`π_{s+1,w+1}(E)`.

Proof: `ιAt_stablePiEtaApp` writes `η` as the suspension followed by the unstable `η`; the two
commute (`motivicSuspension_motivicEta`), and the suspension of a term is the next term
(`ιAt_motivicSuspension`). -/
theorem stablePi.ιAt_stablePiEtaApp_motivicEta (E : MotSpectrumOn S) (s w : ℤ) {i i' M d u : ℕ}
    (hpos : 1 ≤ d) (hM : stablePiStart s w + i = M) (hd : stablePiDegree s w + i = d)
    (hv : stablePiWeight s w + i = u + 1) (hM' : stablePiStart (s + 1) (w + 1) + i' = M)
    (hd' : stablePiDegree (s + 1) (w + 1) + i' = d)
    (hv' : stablePiWeight (s + 1) (w + 1) + i' = u + 2) :
    stablePi.ιAt E s w i M d (u + 1) hM hd hv ≫ E.stablePiEtaApp s w =
      (abSheafifyFunctor S).map (MotSpaceFtOn.motivicEta (E.obj M) hpos u) ≫
        stablePi.ιAt E (s + 1) (w + 1) i' M d (u + 2) hM' hd' hv' := by
  have h1 := stablePi.ιAt_stablePiEtaApp E s w hM hd hv (i' := i' + 1) (by omega) (by omega)
    (by omega)
  have h2 := stablePi.ιAt_motivicSuspension E (s + 1) (w + 1) hM' hd' hv' (by omega) (by omega)
    (by omega)
  have h3 := congrArg (abSheafifyFunctor S).map
    (MotSpaceFtOn.motivicSuspension_motivicEta (E.σ M) hpos u)
  rw [h1, ← h2]
  exact (congrArg (· ≫ _) h3).trans
    ((congrArg (· ≫ _) ((abSheafifyFunctor S).map_comp _ _)).trans (Category.assoc _ _ _))

/-- `ιAt_stablePiEtaApp_motivicEta` with the weights given up to an equality. -/
lemma stablePi.ιAt_stablePiEtaApp_motivicEta' (E : MotSpectrumOn S) (s w : ℤ)
    {i i' M d u x y : ℕ} (hpos : 1 ≤ d) (hx : x = u + 1) (hy : u + 2 = y)
    (hM : stablePiStart s w + i = M) (hd : stablePiDegree s w + i = d)
    (hv : stablePiWeight s w + i = x) (hM' : stablePiStart (s + 1) (w + 1) + i' = M)
    (hd' : stablePiDegree (s + 1) (w + 1) + i' = d)
    (hv' : stablePiWeight (s + 1) (w + 1) + i' = y) :
    stablePi.ιAt E s w i M d x hM hd hv ≫ E.stablePiEtaApp s w =
      (abSheafifyFunctor S).map (E.piCast rfl rfl hx ≫
          MotSpaceFtOn.motivicEta (E.obj M) hpos u ≫ E.piCast rfl rfl hy) ≫
        stablePi.ιAt E (s + 1) (w + 1) i' M d y hM' hd' hv' := by
  subst hx hy
  simpa [piCast] using stablePi.ιAt_stablePiEtaApp_motivicEta E s w hpos hM hd hv hM' hd' hv'

/-! ### The double sequence of suspensions and unstable `η`s -/

/-- The unstable `η` on the `p`-th term of the sequence of `π_{a,b}(E_M)` whose weights start at
`v + 1 + q`: the map to the `p`-th term of the sequence whose weights start at `v + 1 + (q + 1)`. -/
def etaRowApp (E : MotSpectrumOn S) (M d v q : ℕ) (hd : 1 ≤ d) (p : ℕ) :
    (E.piSequence M d (v + 1 + q)).obj p ⟶ (E.piSequence M d (v + 1 + (q + 1))).obj p :=
  E.piCast (M := M + p) (d := d + p) rfl rfl (show v + 1 + q + p = v + q + p + 1 by omega) ≫
    MotSpaceFtOn.motivicEta (E.obj (M + p)) (Nat.le_add_right_of_le hd) (v + q + p) ≫
      E.piCast rfl rfl (show v + q + p + 2 = v + 1 + (q + 1) + p by omega)

/-- The bookkeeping of `etaRow`: the suspension commutes with the unstable `η`
(`motivicSuspension_motivicEta`), up to identifications of the weight. -/
private lemma motivicSuspension_etaCast (E : MotSpectrumOn S) (M d w x y : ℕ) (hd : 1 ≤ d)
    (hx : x = w + 1) (hy : w + 2 = y) (hx' : x + 1 = w + 1 + 1) (hy' : w + 1 + 2 = y + 1) :
    MotSpaceFtOn.motivicSuspension (E.σ M) d x ≫ E.piCast rfl rfl hx' ≫
        MotSpaceFtOn.motivicEta (E.obj (M + 1)) (Nat.le_succ_of_le hd) (w + 1) ≫
          E.piCast rfl rfl hy' =
      (E.piCast rfl rfl hx ≫ MotSpaceFtOn.motivicEta (E.obj M) hd w ≫ E.piCast rfl rfl hy) ≫
        MotSpaceFtOn.motivicSuspension (E.σ M) d y := by
  subst hx hy
  simpa [piCast] using MotSpaceFtOn.motivicSuspension_motivicEta (E.σ M) hd w

/-- The unstable `η` (without a suspension), as a map from the sequence of `π_{a,b}(E_M)` whose
weights start at `v + 1 + q` to the one whose weights start one higher. -/
def etaRow (E : MotSpectrumOn S) (M d v q : ℕ) (hd : 1 ≤ d) :
    E.piSequence M d (v + 1 + q) ⟶ E.piSequence M d (v + 1 + (q + 1)) :=
  NatTrans.ofSequence (E.etaRowApp M d v q hd) fun p ↦ by
    have hL : (E.piSequence M d (v + 1 + q)).map (homOfLE (p.le_add_right 1)) =
        MotSpaceFtOn.motivicSuspension (E.σ (M + p)) (d + p) (v + 1 + q + p) :=
      Functor.ofSequence_map_homOfLE_succ _ p
    have hR : (E.piSequence M d (v + 1 + (q + 1))).map (homOfLE (p.le_add_right 1)) =
        MotSpaceFtOn.motivicSuspension (E.σ (M + p)) (d + p) (v + 1 + (q + 1) + p) :=
      Functor.ofSequence_map_homOfLE_succ _ p
    rw [hL, hR]
    exact motivicSuspension_etaCast E (M + p) (d + p) (v + q + p) (v + 1 + q + p)
      (v + 1 + (q + 1) + p) (Nat.le_add_right_of_le hd) (by omega) (by omega) (by omega)
      (by omega)

/-- **The double sequence of suspensions and unstable `η`s** of a spectrum, sheafified: row `q`
is the sequence of `π_{a,b}(E_{M+p})`, `b = v + 1 + q + p`, along the suspensions, and the map from
row `q` to row `q + 1` is the unstable `η`. When the rows have the indices of `π_{s+q,w+q}`, the
colimit of row `q` is `π_{s+q,w+q}(E)` (`etaDoubleColimToEtaSequence`); the step of its diagonal
is the suspension followed by the unstable `η`. -/
def etaDouble (E : MotSpectrumOn S) (M d v : ℕ) (hd : 1 ≤ d) : ℕ ⥤ ℕ ⥤ AbSheafOn S :=
  Functor.ofSequence (X := fun q ↦ E.piSequence M d (v + 1 + q) ⋙ abSheafifyFunctor S) fun q ↦
    Functor.whiskerRight (E.etaRow M d v q hd) (abSheafifyFunctor S)

/-- The map from row `q` to row `q + 1` of the double sequence, on the `p`-th term. -/
lemma etaDouble_map_app (E : MotSpectrumOn S) (M d v : ℕ) (hd : 1 ≤ d) (q p : ℕ) :
    ((E.etaDouble M d v hd).map (homOfLE (q.le_add_right 1))).app p =
      (abSheafifyFunctor S).map (E.etaRowApp M d v q hd p) := by
  simp [etaDouble, etaRow]

/-- `π_{s,w}(E)` of a spectrum is `π_{s,w}` of its object in `SH(S)`. -/
lemma stablePi_toSH_eq (E : MotSpectrumOn S) (s w : ℤ) :
    E.stablePi s w = (SH.stablePi s w).obj ((toSH S).obj E) :=
  ((homotopyData S).stablePiLocalized_obj_toStable E s w).symm

/-- The colimit of the sequence of `π_{a,b}(E_M)` is `π_{s,w}` of `E` in `SH(S)` when the indices
are the ones of `π_{s,w}`. -/
lemma colimit_piSequence_eq (E : MotSpectrumOn S) {s w : ℤ} {M d v : ℕ}
    (hM : stablePiStart s w = M) (hd : stablePiDegree s w = d) (hv : stablePiWeight s w = v) :
    colimit (E.piSequence M d v ⋙ abSheafifyFunctor S) =
      (SH.stablePi s w).obj ((toSH S).obj E) := by
  subst hM hd hv
  exact stablePi_toSH_eq E s w

/-- Under `colimit_piSequence_eq`, the inclusion of the `p`-th term is `ιAt`. -/
lemma ι_colimit_piSequence_eq (E : MotSpectrumOn S) {s w : ℤ} {M d v : ℕ}
    (hM : stablePiStart s w = M) (hd : stablePiDegree s w = d) (hv : stablePiWeight s w = v)
    (p : ℕ) :
    colimit.ι (E.piSequence M d v ⋙ abSheafifyFunctor S) p ≫
        eqToHom (colimit_piSequence_eq E hM hd hv) =
      stablePi.ιAt E s w p (M + p) (d + p) (v + p) (by omega) (by omega) (by omega) ≫
        eqToHom (stablePi_toSH_eq E s w) := by
  subst hM hd hv
  exact congrArg (· ≫ eqToHom (stablePi_toSH_eq E s w)) (stablePi.ιAt_self E s w p).symm

namespace SH

/-- The objects `π_{s+j+1,w+j+1}(E)` and `π_{s+(j+1),w+(j+1)}(E)` agree. -/
lemma stablePi_obj_succ (E : SH S) (s w : ℤ) (j : ℕ) :
    (stablePi (s + j + 1) (w + j + 1)).obj E =
      (stablePi (s + (j + 1 : ℕ)) (w + (j + 1 : ℕ))).obj E := by
  rw [Nat.cast_succ, ← add_assoc, ← add_assoc]

/-- The sequence `π_{s,w}(E) ⟶ π_{s+1,w+1}(E) ⟶ ⋯` along `η`, for an object `E` of `SH(S)`. -/
def etaSequence (E : SH S) (s w : ℤ) : ℕ ⥤ AbSheafOn S :=
  Functor.ofSequence (X := fun j : ℕ ↦ (stablePi (s + j) (w + j)).obj E) fun j ↦
    (stablePiEta (s + j) (w + j)).app E ≫
      eqToHom (stablePi_obj_succ E s w j)

/-- **`π_{s,w}(E[η⁻¹])`, the colimit `colim_j π_{s+j,w+j}(E)` along `η`**, for an object `E` of
`SH(S)`. It is meant to be the homotopy sheaf of `E` with `η` inverted (not formalized: there is no
telescope in our `SH(S)`). -/
def etaColimPi (E : SH S) (s w : ℤ) : AbSheafOn S :=
  colimit (etaSequence E s w)

/-- The step of the sequence along `η` is `η`, followed by an identification of indices. -/
lemma etaSequence_map_succ (E : SH S) (s w : ℤ) (j : ℕ) :
    (etaSequence E s w).map (homOfLE (j.le_add_right 1)) =
      (stablePiEta (s + j) (w + j)).app E ≫
        eqToHom (stablePi_obj_succ E s w j) :=
  Functor.ofSequence_map_homOfLE_succ _ j

end SH

/-- The bookkeeping of the step of `etaDoubleColimToEtaSequence`, in any category: the
identifications `eqToHom` cancel, and the square `hA` remains. -/
private lemma eqToHom_step_aux {C : Type*} [Category C] {P P' Cq Cq1 Sq Sq1 Sq1' Xq Xq1 Xq1' : C}
    (ιp : P ⟶ Cq) (e0 : Cq = Sq) (A : P ⟶ Xq) (t0 : Xq = Sq)
    (k0 : ιp ≫ eqToHom e0 = A ≫ eqToHom t0) (ι' : P' ⟶ Cq1) (e1 : Cq1 = Sq1) (B' : P' ⟶ Xq1')
    (t1 : Xq1' = Sq1) (k1 : ι' ≫ eqToHom e1 = B' ≫ eqToHom t1) (η : Xq ⟶ Xq1) (ηSH : Sq ⟶ Sq1')
    (c1 : Sq = Xq) (c2 : Xq1 = Sq1') (hη : ηSH = eqToHom c1 ≫ η ≫ eqToHom c2) (R : P ⟶ P')
    (B : P' ⟶ Xq1) (hA : A ≫ η = R ≫ B) (o : Sq1' = Sq1) (hB : Xq1 = Sq1)
    (hcast : B ≫ eqToHom hB = B' ≫ eqToHom t1) :
    R ≫ ι' ≫ eqToHom e1 = ιp ≫ eqToHom e0 ≫ ηSH ≫ eqToHom o := by
  subst hη
  rw [k1, ← hcast, reassoc_of% k0]
  simp [reassoc_of% hA]

section EtaDoubleColim

variable (E : MotSpectrumOn S) (s w : ℤ) {M d v : ℕ} (hd : 1 ≤ d)
  (hM : ∀ q : ℕ, stablePiStart (s + q) (w + q) = M)
  (hdeg : ∀ q : ℕ, stablePiDegree (s + q) (w + q) = d)
  (hv : ∀ q : ℕ, stablePiWeight (s + q) (w + q) = v + 1 + q)

/-- The step of `etaDoubleColimToEtaSequence` on the `p`-th term of row `q`: the unstable `η`
followed by the inclusion is the inclusion followed by `η`.

Proof: on a term, `η` is the unstable `η` (`ιAt_stablePiEtaApp_motivicEta'`), and the rest is
the bookkeeping of the indices. -/
theorem etaDoubleColimToEtaSequence_step (q p : ℕ) :
    colimit.ι ((E.etaDouble M d v hd).obj q) p ≫
        colimMap ((E.etaDouble M d v hd).map (homOfLE (q.le_add_right 1))) ≫
          eqToHom (colimit_piSequence_eq E (hM (q + 1)) (hdeg (q + 1)) (hv (q + 1))) =
      colimit.ι ((E.etaDouble M d v hd).obj q) p ≫
        eqToHom (colimit_piSequence_eq E (hM q) (hdeg q) (hv q)) ≫
          (SH.stablePiEta (s + q) (w + q)).app ((toSH S).obj E) ≫
            eqToHom (SH.stablePi_obj_succ ((toSH S).obj E) s w q) := by
  have hR := ι_colimMap ((E.etaDouble M d v hd).map (homOfLE (q.le_add_right 1))) p
  rw [etaDouble_map_app] at hR
  have hη := SH.stablePiEta_app_toSH (s + q) (w + q) E
  simp only [eqToHom_app] at hη
  have hM1 := hM (q + 1)
  have hd1 := hdeg (q + 1)
  have hv1 := hv (q + 1)
  rw [Nat.cast_succ, ← add_assoc, ← add_assoc] at hM1 hd1 hv1
  have hA := stablePi.ιAt_stablePiEtaApp_motivicEta' E (s + q) (w + q) (i := p) (i' := p)
    (M := M + p) (d := d + p) (u := v + q + p) (x := v + 1 + q + p)
    (y := v + 1 + (q + 1) + p) (Nat.le_add_right_of_le hd) (by omega) (by omega)
    (by rw [hM q]) (by rw [hdeg q]) (by rw [hv q]) (by rw [hM1]) (by rw [hd1])
    (by rw [hv1])
  have hcast := stablePi.ιAt_comp_eqToHom E (s := s + q + 1) (s' := s + (q + 1 : ℕ))
    (w := w + q + 1) (w' := w + (q + 1 : ℕ)) (by rw [Nat.cast_succ, ← add_assoc])
    (by rw [Nat.cast_succ, ← add_assoc])
    ((stablePi_toSH_eq E _ _).trans (SH.stablePi_obj_succ ((toSH S).obj E) s w q))
    (stablePi_toSH_eq E _ _) (i := p) (i' := p) (M := M + p) (d := d + p)
    (v := v + 1 + (q + 1) + p) (by rw [hM1]) (by rw [hd1]) (by rw [hv1])
    (by rw [hM (q + 1)]) (by rw [hdeg (q + 1)]) (by rw [hv (q + 1)])
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hR).trans <|
    (Category.assoc _ _ _).trans <| eqToHom_step_aux _ _ _ _
      (ι_colimit_piSequence_eq E (hM q) (hdeg q) (hv q) p) _ _ _ _
      (ι_colimit_piSequence_eq E (hM (q + 1)) (hdeg (q + 1)) (hv (q + 1)) p) _ _ _ _ hη _ _ hA
      _ _ hcast

/-- **The colimit of row `q` of the double sequence is `π_{s+q,w+q}(E)`, and the unstable `η`
between the rows induces `η`**: a map, with identities as components, from the colimits of the
rows to the sequence along `η` on `SH(S)`, when the rows have the indices of `π_{s+q,w+q}`. -/
def etaDoubleColimToEtaSequence :
    E.etaDouble M d v hd ⋙ colim ⟶ SH.etaSequence ((toSH S).obj E) s w :=
  NatTrans.ofSequence (fun q ↦ eqToHom (colimit_piSequence_eq E (hM q) (hdeg q) (hv q)))
    fun q ↦ colimit.hom_ext fun p ↦ by
      rw [Functor.comp_map, colim_map, SH.etaSequence_map_succ]
      exact E.etaDoubleColimToEtaSequence_step s w hd hM hdeg hv q p

/-- The components of `etaDoubleColimToEtaSequence` are isomorphisms. -/
instance : IsIso (E.etaDoubleColimToEtaSequence s w hd hM hdeg hv) := by
  have (q : ℕ) : IsIso ((E.etaDoubleColimToEtaSequence s w hd hM hdeg hv).app q) := by
    exact (eqToIso (colimit_piSequence_eq E (hM q) (hdeg q) (hv q))).isIso_hom
  exact NatIso.isIso_of_isIso_app _

end EtaDoubleColim

end MotSpectrumOn

open MotSpectrumOn

/-- The bookkeeping of the step of the cocone in `etaPeriodicCoconeApp_succ`, in any category:
the identifications `eqToHom` cancel, and the square `h` remains. -/
private lemma comp_eqToHom_ι_aux {C : Type*} [Category C] {P Q X Y W Wm W' Z : C}
    (a : P ⟶ X) (b : Q ⟶ Y) (st : P ⟶ Q) (e : X ⟶ Y) (h : a ≫ e = st ≫ b) (hX : X = W)
    (hC : W = X) (hD : Y = Wm) (hB : Wm = W') (η' : W ⟶ Wm)
    (hη : η' = eqToHom hC ≫ e ≫ eqToHom hD) (g : W ⟶ W') (hg : g = η' ≫ eqToHom hB)
    (ι₀ : W ⟶ Z) (ι₁ : W' ⟶ Z) (hι : g ≫ ι₁ = ι₀) :
    st ≫ (b ≫ eqToHom (hD.trans hB)) ≫ ι₁ = a ≫ eqToHom hX ≫ ι₀ := by
  subst hg hη hι
  simp [reassoc_of% h]

/-! ### The diagonal -/

section Diagonal

variable (m : ℤ)

/-- The weight `w_0 = 1 - N` of the first term of `etaPeriodicPi`, as a stable bidegree. -/
def etaPeriodicWeight : ℤ := 1 - etaPeriodicStart m

/-- The place of the `j`-th term of `etaPeriodicPi` in the sequence of `π_{s_j,w_j}(𝟙)`. -/
def etaPeriodicIndex (j : ℕ) : ℕ :=
  etaPeriodicStart m + j - stablePiStart (m + etaPeriodicWeight m + j) (etaPeriodicWeight m + j)

/-- The start of the `j`-th stable sequence plus the place in it is the start of the `η`-periodic
sequence plus `j`. -/
lemma etaPeriodicIndex_start (j : ℕ) :
    stablePiStart (m + etaPeriodicWeight m + j) (etaPeriodicWeight m + j) +
      etaPeriodicIndex m j = etaPeriodicStart m + j := by
  unfold etaPeriodicIndex etaPeriodicWeight stablePiStart etaPeriodicStart; omega

/-- The simplicial degree of the `j`-th stable sequence at the place of the `η`-periodic sequence is
its degree plus `j`. -/
lemma etaPeriodicIndex_degree (j : ℕ) :
    stablePiDegree (m + etaPeriodicWeight m + j) (etaPeriodicWeight m + j) +
      etaPeriodicIndex m j = etaPeriodicDegree m + j := by
  unfold etaPeriodicIndex etaPeriodicWeight stablePiDegree stablePiStart etaPeriodicDegree
    etaPeriodicStart
  omega

/-- The weight of the `j`-th stable sequence at the place of the `η`-periodic sequence is `2j + 1`.
-/
lemma etaPeriodicIndex_weight (j : ℕ) :
    stablePiWeight (m + etaPeriodicWeight m + j) (etaPeriodicWeight m + j) +
      etaPeriodicIndex m j = 2 * j + 1 := by
  unfold etaPeriodicIndex etaPeriodicWeight stablePiWeight stablePiStart etaPeriodicStart; omega

variable (S)

/-- `π_{s,w}(𝟙)` of the spectrum is `π_{s,w}` of the unit object of `SH(S)`. -/
lemma stablePi_sphere_eq (s w : ℤ) :
    (MotSpectrumOn.sphere S).stablePi s w = (SH.stablePi s w).obj (SH.sphere S) :=
  ((homotopyData S).stablePiLocalized_obj_toStable (MotSpectrumOn.sphere S) s w).symm

/-- The `j`-th term of `etaPeriodicPi`, into `π_{s_j,w_j}(𝟙)` and then into the colimit along
`η`. -/
def etaPeriodicCoconeApp (j : ℕ) :
    (etaPeriodicSequence S (etaPeriodicStart m) (etaPeriodicDegree m)
        (one_le_etaPeriodicDegree m) ⋙ abSheafifyFunctor S).obj j ⟶
      SH.etaColimPi (SH.sphere S) (m + etaPeriodicWeight m) (etaPeriodicWeight m) :=
  stablePi.ιAt (MotSpectrumOn.sphere S) _ _ _ _ _ _ (etaPeriodicIndex_start m j)
      (etaPeriodicIndex_degree m j) (etaPeriodicIndex_weight m j) ≫
    eqToHom (stablePi_sphere_eq S _ _) ≫
      colimit.ι (SH.etaSequence (SH.sphere S) (m + etaPeriodicWeight m) (etaPeriodicWeight m)) j

/-- The terms of `etaPeriodicPi` map compatibly into the colimit along `η`: the step of the
diagonal is the step of `η` on the sequence of `π_{s_j,w_j}(𝟙)`.

Proof: `SH.etaSequence_map_succ` and `SH.stablePiEta_app_toSH` reduce the step of the colimit to
`stablePiEtaApp` on the spectrum, `stablePi.ιAt_stablePiEtaApp` computes it on the term, and
`stablePi.ιAt_comp_eqToHom` identifies the indices. -/
theorem etaPeriodicCoconeApp_succ (j : ℕ) :
    (etaPeriodicSequence S (etaPeriodicStart m) (etaPeriodicDegree m)
        (one_le_etaPeriodicDegree m) ⋙ abSheafifyFunctor S).map (homOfLE (j.le_add_right 1)) ≫
      etaPeriodicCoconeApp S m (j + 1) = etaPeriodicCoconeApp S m j := by
  have hstep : (etaPeriodicSequence S (etaPeriodicStart m) (etaPeriodicDegree m)
      (one_le_etaPeriodicDegree m)).map (homOfLE (j.le_add_right 1)) =
      (MotSpectrumOn.sphere S).etaStepAt (etaPeriodicStart m + j) (etaPeriodicDegree m + j)
        (2 * j + 1) :=
    Functor.ofSequence_map_homOfLE_succ _ j
  have hη := SH.stablePiEta_app_toSH (S := S) (m + etaPeriodicWeight m + j)
    (etaPeriodicWeight m + j) (MotSpectrumOn.sphere S)
  simp only [eqToHom_app] at hη
  have hM := etaPeriodicIndex_start m (j + 1)
  have hd := etaPeriodicIndex_degree m (j + 1)
  have hv := etaPeriodicIndex_weight m (j + 1)
  rw [Nat.cast_succ, ← add_assoc, ← add_assoc] at hM hd hv
  have hsq := stablePi.ιAt_stablePiEtaApp (MotSpectrumOn.sphere S) _ _
    (etaPeriodicIndex_start m j) (etaPeriodicIndex_degree m j) (etaPeriodicIndex_weight m j)
    hM hd hv
  have hcast := stablePi.ιAt_comp_eqToHom (MotSpectrumOn.sphere S)
    (s := m + etaPeriodicWeight m + j + 1) (s' := m + etaPeriodicWeight m + (j + 1 : ℕ))
    (w := etaPeriodicWeight m + j + 1) (w' := etaPeriodicWeight m + (j + 1 : ℕ))
    (by rw [Nat.cast_succ, ← add_assoc]) (by rw [Nat.cast_succ, ← add_assoc])
    ((((homotopyData S).stablePiLocalized_obj_toStable _ _ _).symm).trans
      (SH.stablePi_obj_succ (SH.sphere S) _ _ j))
    (stablePi_sphere_eq S _ _) hM hd hv (etaPeriodicIndex_start m (j + 1))
    (etaPeriodicIndex_degree m (j + 1)) (etaPeriodicIndex_weight m (j + 1))
  refine Eq.trans ?_ (comp_eqToHom_ι_aux _ _ _ _ hsq (stablePi_sphere_eq S _ _) _ _ _ _ hη _
    (SH.etaSequence_map_succ (SH.sphere S) _ _ j) _ _ (colimit.w _ (homOfLE (j.le_add_right 1))))
  rw [Functor.comp_map, hstep]
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hcast.symm))

/-- The cocone on the sequence of `etaPeriodicPi` with vertex the colimit along `η`. -/
def etaPeriodicCocone :
    Cocone (etaPeriodicSequence S (etaPeriodicStart m) (etaPeriodicDegree m)
      (one_le_etaPeriodicDegree m) ⋙ abSheafifyFunctor S) where
  pt := SH.etaColimPi (SH.sphere S) (m + etaPeriodicWeight m) (etaPeriodicWeight m)
  ι := NatTrans.ofSequence (etaPeriodicCoconeApp S m) fun j ↦
    (etaPeriodicCoconeApp_succ S m j).trans (Category.comp_id _).symm

/-- **The comparison of the two `η`-periodic homotopy sheaves of the sphere**: the map
$$\pi_m(\mathbb 1[\eta^{-1}]) \longrightarrow \operatorname{colim}_j \pi_{s_0+j,w_0+j}(\mathbb 1)$$
from `etaPeriodicPi S m` (the diagonal of unstable sheaves) to the colimit along `η` on `SH(S)`,
with `w_0 = 1 - N` and `s_0 = m + w_0`. It is an isomorphism
(`isIso_etaPeriodicPiToEtaColimPi`). -/
def etaPeriodicPiToEtaColimPi :
    etaPeriodicPi S m ⟶
      SH.etaColimPi (SH.sphere S) (m + etaPeriodicWeight m) (etaPeriodicWeight m) :=
  colimit.desc _ (etaPeriodicCocone S m)

/-- **On the `j`-th term, the comparison is the inclusion into `π_{s_j,w_j}(𝟙)` followed by the
inclusion into the colimit along `η`.** -/
lemma ι_etaPeriodicPiToEtaColimPi (j : ℕ) :
    etaPeriodicPi.ι S m j ≫ etaPeriodicPiToEtaColimPi S m = etaPeriodicCoconeApp S m j :=
  colimit.ι_desc _ j

end Diagonal

/-! ### The diagonal of a double sequence -/

section DiagonalColimit

variable {J C : Type*} [Category J] [IsFilteredOrEmpty J] [Category C] [HasColimitsOfShape J C]
  (F : J ⥤ J ⥤ C) [HasColimit (Functor.uncurry.obj F)]

/-- For a filtered category `J` and `F : J ⥤ J ⥤ C`, the colimit of the diagonal `j ↦ (F j)(j)`
is the colimit of the colimits of the rows: the diagonal is final
(`Functor.final_diag_of_isFiltered`), and Fubini (`colimitUncurryIsoColimitCompColim`). -/
def colimitDiagUncurryIso :
    colimit (Functor.diag J ⋙ Functor.uncurry.obj F) ≅ colimit (F ⋙ colim) :=
  Functor.Final.colimitIso (Functor.diag J) (Functor.uncurry.obj F) ≪≫
    colimitUncurryIsoColimitCompColim F

/-- On the `j`-th term of the diagonal, `colimitDiagUncurryIso` is the inclusion into the colimit
of row `j` followed by the inclusion of that colimit. -/
@[reassoc]
lemma ι_colimitDiagUncurryIso_hom (j : J) :
    colimit.ι (Functor.diag J ⋙ Functor.uncurry.obj F) j ≫ (colimitDiagUncurryIso F).hom =
      colimit.ι (F.obj j) j ≫ colimit.ι (F ⋙ colim) j := by
  simp [colimitDiagUncurryIso]

end DiagonalColimit

/-! ### The comparison is an isomorphism -/

section Cofinality

variable (m : ℤ)

/-- The rows of the double sequence of the sphere have the indices of `π_{s_0+q,w_0+q}(𝟙)`: the
start. -/
lemma etaPeriodic_stablePiStart (q : ℕ) :
    stablePiStart (m + etaPeriodicWeight m + q) (etaPeriodicWeight m + q) = etaPeriodicStart m := by
  unfold stablePiStart etaPeriodicWeight etaPeriodicStart; omega

/-- The rows of the double sequence of the sphere: the simplicial degree. -/
lemma etaPeriodic_stablePiDegree (q : ℕ) :
    stablePiDegree (m + etaPeriodicWeight m + q) (etaPeriodicWeight m + q) =
      etaPeriodicDegree m := by
  unfold stablePiDegree stablePiStart etaPeriodicWeight etaPeriodicDegree etaPeriodicStart; omega

/-- The rows of the double sequence of the sphere: the weight. -/
lemma etaPeriodic_stablePiWeight (q : ℕ) :
    stablePiWeight (m + etaPeriodicWeight m + q) (etaPeriodicWeight m + q) = 0 + 1 + q := by
  unfold stablePiWeight stablePiStart etaPeriodicWeight etaPeriodicStart; omega

variable (S)

/-- The double sequence of suspensions and unstable `η`s of the sphere whose diagonal is the
sequence of `etaPeriodicPi S m`. -/
abbrev etaPeriodicDouble : ℕ ⥤ ℕ ⥤ AbSheafOn S :=
  (MotSpectrumOn.sphere S).etaDouble (etaPeriodicStart m) (etaPeriodicDegree m) 0
    (one_le_etaPeriodicDegree m)

/-- The bookkeeping of the diagonal: the suspension followed by `η` is the unstable `η` followed
by the suspension, up to identifications of the weight. -/
private lemma diag_step_aux (E : MotSpectrumOn S) (M d a b w y : ℕ) (hd : 1 ≤ d) (hab : a = b)
    (hb : b = w + 1) (hy : w + 2 = y) (hfin : a + 2 = y + 1) :
    (MotSpaceFtOn.motivicSuspension (E.σ M) d a ≫
        MotSpaceFtOn.motivicEta (E.obj (M + 1)) (Nat.le_succ_of_le hd) a) ≫
          E.piCast rfl rfl hfin =
      E.piCast rfl rfl hab ≫ (E.piCast rfl rfl hb ≫ MotSpaceFtOn.motivicEta (E.obj M) hd w ≫
        E.piCast rfl rfl hy) ≫ MotSpaceFtOn.motivicSuspension (E.σ M) d y := by
  subst hab hb hy
  simpa [MotSpectrumOn.piCast] using MotSpaceFtOn.motivicSuspension_motivicEta (E.σ M) hd w

/-- The sequence of `etaPeriodicPi S m` is the diagonal of `etaPeriodicDouble S m`, up to the
identification of the weights `2j + 1 = 0 + 1 + j + j`. -/
def etaPeriodicToDiag :
    etaPeriodicSequence S (etaPeriodicStart m) (etaPeriodicDegree m)
        (one_le_etaPeriodicDegree m) ⋙ abSheafifyFunctor S ⟶
      Functor.diag ℕ ⋙ Functor.uncurry.obj (etaPeriodicDouble S m) :=
  NatTrans.ofSequence (fun j ↦ (abSheafifyFunctor S).map ((MotSpectrumOn.sphere S).piCast
      (M := etaPeriodicStart m + j) (d := etaPeriodicDegree m + j) rfl rfl
        (show 2 * j + 1 = 0 + 1 + j + j by omega))) fun j ↦ by
    have hstep : (etaPeriodicSequence S (etaPeriodicStart m) (etaPeriodicDegree m)
        (one_le_etaPeriodicDegree m)).map (homOfLE (j.le_add_right 1)) =
        MotSpaceFtOn.motivicSuspension ((MotSpectrumOn.sphere S).σ (etaPeriodicStart m + j))
            (etaPeriodicDegree m + j) (2 * j + 1) ≫
          MotSpaceFtOn.motivicEta ((MotSpectrumOn.sphere S).obj (etaPeriodicStart m + j + 1))
            (Nat.le_succ_of_le (Nat.le_add_right_of_le (one_le_etaPeriodicDegree m)))
            (2 * j + 1) :=
      Functor.ofSequence_map_homOfLE_succ _ j
    have hrow : ((etaPeriodicDouble S m).obj (j + 1)).map (homOfLE (j.le_add_right 1)) =
        (abSheafifyFunctor S).map (MotSpaceFtOn.motivicSuspension
          ((MotSpectrumOn.sphere S).σ (etaPeriodicStart m + j)) (etaPeriodicDegree m + j)
            (0 + 1 + (j + 1) + j)) :=
      congrArg (abSheafifyFunctor S).map (Functor.ofSequence_map_homOfLE_succ _ j)
    have hdiag : (Functor.diag ℕ ⋙ Functor.uncurry.obj (etaPeriodicDouble S m)).map
        (homOfLE (j.le_add_right 1)) =
        ((etaPeriodicDouble S m).map (homOfLE (j.le_add_right 1))).app j ≫
          ((etaPeriodicDouble S m).obj (j + 1)).map (homOfLE (j.le_add_right 1)) :=
      rfl
    rw [hdiag, Functor.comp_map, hstep, MotSpectrumOn.etaDouble_map_app, hrow]
    exact ((abSheafifyFunctor S).map_comp _ _).symm.trans <| (congrArg (abSheafifyFunctor S).map
      (diag_step_aux S (MotSpectrumOn.sphere S) (etaPeriodicStart m + j) (etaPeriodicDegree m + j)
        (2 * j + 1) (0 + 1 + j + j) (0 + j + j) (0 + 1 + (j + 1) + j)
        (Nat.le_add_right_of_le (one_le_etaPeriodicDegree m)) (by omega) (by omega) (by omega)
        (by omega))).trans <|
      ((abSheafifyFunctor S).map_comp _ _).trans
        (congrArg (_ ≫ ·) ((abSheafifyFunctor S).map_comp _ _))

/-- The components of `etaPeriodicToDiag` are isomorphisms. -/
instance : IsIso (etaPeriodicToDiag S m) := by
  have (j : ℕ) : IsIso ((etaPeriodicToDiag S m).app j) :=
    inferInstanceAs (IsIso ((abSheafifyFunctor S).map ((MotSpectrumOn.sphere S).piCast
      (M := etaPeriodicStart m + j) (d := etaPeriodicDegree m + j) rfl rfl
        (show 2 * j + 1 = 0 + 1 + j + j by omega))))
  exact NatIso.isIso_of_isIso_app _

/-- The rows of `etaPeriodicDouble S m` and the sequence along `η` of `π_{s_0+q,w_0+q}(𝟙)`. -/
abbrev etaPeriodicDoubleColimToEtaSequence :=
  (MotSpectrumOn.sphere S).etaDoubleColimToEtaSequence (m + etaPeriodicWeight m)
    (etaPeriodicWeight m) (one_le_etaPeriodicDegree m) (etaPeriodic_stablePiStart m)
    (etaPeriodic_stablePiDegree m) (etaPeriodic_stablePiWeight m)

/-- **The comparison factors through the double sequence**: the sequence of `etaPeriodicPi` is
its diagonal (`etaPeriodicToDiag`), the colimit of the diagonal is the colimit of the colimits of
the rows (`colimitDiagUncurryIso`), and these are the colimit along `η`
(`etaDoubleColimToEtaSequence`). -/
theorem etaPeriodicPiToEtaColimPi_eq :
    etaPeriodicPiToEtaColimPi S m = colimMap (etaPeriodicToDiag S m) ≫
      (colimitDiagUncurryIso (etaPeriodicDouble S m)).hom ≫
        colimMap (etaPeriodicDoubleColimToEtaSequence S m) :=
  colimit.hom_ext fun j ↦ by
    refine (ι_etaPeriodicPiToEtaColimPi S m j).trans
      (Eq.trans ?_ (ι_colimMap_assoc (etaPeriodicToDiag S m) j _).symm)
    refine Eq.trans ?_ (congrArg (_ ≫ ·)
      (ι_colimitDiagUncurryIso_hom_assoc (etaPeriodicDouble S m) j _).symm)
    refine Eq.trans ?_ (congrArg (fun g ↦ _ ≫ _ ≫ g)
      (ι_colimMap (etaPeriodicDoubleColimToEtaSequence S m) j).symm)
    have h1 := MotSpectrumOn.ι_colimit_piSequence_eq (MotSpectrumOn.sphere S)
      (etaPeriodic_stablePiStart m j) (etaPeriodic_stablePiDegree m j)
      (etaPeriodic_stablePiWeight m j) j
    have h2 := stablePi.piCast_ιAt (MotSpectrumOn.sphere S) (m + etaPeriodicWeight m + j)
      (etaPeriodicWeight m + j) (i := j) (M := etaPeriodicStart m + j)
      (d := etaPeriodicDegree m + j) rfl rfl (show 2 * j + 1 = 0 + 1 + j + j by omega)
      (by rw [etaPeriodic_stablePiStart]) (by rw [etaPeriodic_stablePiDegree])
      (by rw [etaPeriodic_stablePiWeight])
    have h3 := stablePi.ιAt_congr (MotSpectrumOn.sphere S) (m + etaPeriodicWeight m + j)
      (etaPeriodicWeight m + j) (etaPeriodicIndex_start m j) (etaPeriodicIndex_degree m j)
      (etaPeriodicIndex_weight m j) (i' := j) (by rw [etaPeriodic_stablePiStart])
      (by rw [etaPeriodic_stablePiDegree]) (by rw [etaPeriodic_stablePiWeight]; omega)
    exact (congrArg (· ≫ _) h3).trans <| (congrArg (· ≫ _) h2.symm).trans <|
      (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h1).trans (Category.assoc _ _ _))).symm

/-- **The two `η`-periodic homotopy sheaves of the sphere agree**: the comparison
$$\pi_m(\mathbb 1[\eta^{-1}]) \longrightarrow \operatorname{colim}_j \pi_{s_0+j,w_0+j}(\mathbb 1)$$
from `etaPeriodicPi S m` to the colimit along `η` on `SH(S)` is an isomorphism, for every base
scheme and every integer `m`.

Proof: it factors through the double sequence of suspensions and unstable `η`s
(`etaPeriodicPiToEtaColimPi_eq`) into three isomorphisms; the middle one is the cofinality of the
diagonal. -/
theorem isIso_etaPeriodicPiToEtaColimPi : IsIso (etaPeriodicPiToEtaColimPi S m) := by
  rw [etaPeriodicPiToEtaColimPi_eq]
  have h₁ : IsIso (colimMap (etaPeriodicToDiag S m)) :=
    inferInstanceAs (IsIso (colim.map (etaPeriodicToDiag S m)))
  have h₂ : IsIso (colimMap (etaPeriodicDoubleColimToEtaSequence S m)) :=
    inferInstanceAs (IsIso (colim.map (etaPeriodicDoubleColimToEtaSequence S m)))
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance h₂)

end Cofinality

end AtlasOfSpheres
