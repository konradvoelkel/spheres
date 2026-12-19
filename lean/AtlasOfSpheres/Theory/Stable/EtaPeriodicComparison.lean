import AtlasOfSpheres.Theory.Stable.StableEta

/-!
# The `η`-periodic homotopy sheaves: the colimit along `η` on `SH(S)` and the diagonal

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Two descriptions of the homotopy sheaf `π_m(𝟙[η⁻¹])` of the `η`-periodic motivic sphere, and the
map between them.

* `MotSpectrumOn.SH.etaColimPi E s w`: for an object `E` of `SH(S)`, the colimit
  `colim_j π_{s+j,w+j}(E)` along `η` (`MotSpectrumOn.SH.stablePiEta`, `StableEta.lean`).
* `etaPeriodicPi S m` (`EtaMotivic.lean`): the colimit of the *unstable* sheaves
  `π_{m+M+1+2j,1+2j}(S^{2M,M})`, `M = N + j`, along the suspension followed by the unstable `η`.

Its `j`-th term is a term of the sequence of `π_{s_j,w_j}(𝟙)` with `w_j = j + 1 - N` and
`s_j = m + w_j`, and its step is the step of `η` on that sequence (`MotSpectrumOn.etaStepAt`). So
the inclusions of the terms into `π_{s_j,w_j}(𝟙)` form a cocone, and `etaPeriodicPiToEtaColimPi` is
the induced map
$$\pi_m(\mathbb 1[\eta^{-1}]) \longrightarrow \operatorname{colim}_j \pi_{s_0+j,w_0+j}(\mathbb 1).$$

## Main definitions and results

* `MotSpectrumOn.stablePi.ιAt`: the inclusion of a term of the sequence of `π_{s,w}(E)` into
  `π_{s,w}(E)`, given by its three indices; `ιAt_stablePiEtaApp`: **`η` on the term is the
  suspension followed by the unstable `η`**, at any indices.
* `MotSpectrumOn.SH.etaSequence`, `MotSpectrumOn.SH.etaColimPi`: the sequence along `η` on
  `SH(S)` and its colimit.
* `etaPeriodicPiToEtaColimPi S m`, and `ι_etaPeriodicPiToEtaColimPi`: on the `j`-th term it is the
  inclusion into `π_{s_j,w_j}(𝟙)` followed by the one into the colimit.

## What is not proved: that the map is an isomorphism

It is one by cofinality, by an argument that is not formalized here. Let `D(p, q)` be the sheaf
`π(S^{2(N+p),N+p})` of the term reached from the first term of `etaPeriodicPi` by `p` suspensions
and `q` unstable `η`s (`MotSpaceFtOn.motivicEta`, without a suspension). The squares commute
(`motivicSuspension_motivicEta`), so `D` is a functor on `ℕ × ℕ`. Its colimit over `p` for fixed
`q` is `π_{s_q,w_q}(𝟙)`, and the map induced by one unstable `η` is `η` on `π_{*,*}(𝟙)`, because
`stablePiEtaApp` (a suspension followed by `η`) differs from it by a suspension, which the colimit
identifies. So the colimit of `D` is `etaColimPi`. The diagonal `ℕ ⟶ ℕ × ℕ` is final and its
restriction is `etaPeriodicPi`. What is missing in Lean is the functor `D` (the unstable `η` on
the terms of the sequences of `π_{s,w}`, with its indices) and the two colimit identifications.
The statement reads `IsIso (etaPeriodicPiToEtaColimPi S m)`.

## Generality

`ιAt` and `ιAt_stablePiEtaApp` hold for every spectrum, `etaColimPi` for every object of `SH(S)`;
only the comparison is about the sphere, because `etaPeriodicPi` is.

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

lemma etaPeriodicIndex_start (j : ℕ) :
    stablePiStart (m + etaPeriodicWeight m + j) (etaPeriodicWeight m + j) +
      etaPeriodicIndex m j = etaPeriodicStart m + j := by
  unfold etaPeriodicIndex etaPeriodicWeight stablePiStart etaPeriodicStart; omega

lemma etaPeriodicIndex_degree (j : ℕ) :
    stablePiDegree (m + etaPeriodicWeight m + j) (etaPeriodicWeight m + j) +
      etaPeriodicIndex m j = etaPeriodicDegree m + j := by
  unfold etaPeriodicIndex etaPeriodicWeight stablePiDegree stablePiStart etaPeriodicDegree
    etaPeriodicStart
  omega

lemma etaPeriodicIndex_weight (j : ℕ) :
    stablePiWeight (m + etaPeriodicWeight m + j) (etaPeriodicWeight m + j) +
      etaPeriodicIndex m j = 2 * j + 1 := by
  unfold etaPeriodicIndex etaPeriodicWeight stablePiWeight stablePiStart etaPeriodicStart; omega

variable (S)

/-- `π_{s,w}(𝟙)` of the spectrum is `π_{s,w}` of the unit object of `SH(S)`. -/
lemma stablePi_sphere_eq (s w : ℤ) :
    (MotSpectrumOn.sphere S).stablePi s w = (SH.stablePi s w).obj (SH.sphere S) :=
  (Functor.congr_obj (SH.toSH_comp_stablePi s w) (MotSpectrumOn.sphere S)).symm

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
    (((Functor.congr_obj (SH.toSH_comp_stablePi _ _) _).symm).trans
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
with `w_0 = 1 - N` and `s_0 = m + w_0`. That it is an isomorphism is not proved; the module
docstring says what it rests on. -/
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

end AtlasOfSpheres
