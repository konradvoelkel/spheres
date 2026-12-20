import AtlasOfSpheres.Theory.Stable.C2.C2LoopsHomotopy
import AtlasOfSpheres.Theory.Stable.C2.C2Homotopy
import AtlasOfSpheres.Theory.Presheaf.SPshStableFrame
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup

/-!
# The homotopy data of `C₂`-spectra, and `SH(C₂)`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The second instance of the common layer `SequentialSpectrum.HomotopyData`
(`ForMathlib/CategoryTheory/SequentialSpectrumHomotopy.lean`), the first being `SH(S)`
(`MotivicSpectrum.lean`).

## Main definitions and results

* `C2Space.sortedLoops m w`: the loop functor `Ω^{m+1+w,w}` read at simplicial degree
  `sortedLoopsDegree m w + 1`: `(Ω Ω^σ)^{min(m,w)}` after `(Ω^σ)^{w-m}` (for `m ≤ w`), or
  `(Ω Ω^σ)^w` (for `w < m`). It is built so that `sortedLoops (m+1) (w+1)` is
  `Ω Ω^σ ⋙ sortedLoops m w` by definition: the suspension map then needs no loop isomorphism.
  It keeps fibrant spaces (`C2Space.isFibrant_sortedLoops`) and pointed homotopies
  (`C2Space.ptHomotopySortedLoops`).
* `C2Space.piMap n φ`: `π_{n+1}` at `C₂/C₂` of a map of fibrant spaces, with `piMap_id`,
  `piMap_comp`, `piMap_eq_of_ptHomotopy`; `C2Space.piAfter n Φ`, the functor after `Φ`.
* `C2Space.piBigraded m w`: `X ↦ π^{C₂}_{m+1+w,w}(X) = π_{(m+1)+wσ}(X)`, the simplicial homotopy
  group of the fixed points of `sortedLoops m w (R X)` at the base point.
* `C2Space.piSusp f m w : π_{m+1+w,w}(X) ⟶ π_{m+3+w,w+1}(Y)` along a map `f : S^ρ ∧ X ⟶ Y`: the
  map `sortedLoops m w` of `R X ⟶ Ω Ω^σ R Y` (`C2Suspension.lean`) on `π`. Natural in `f`
  (`C2Space.piSusp_natural`): two extensions to `R X` that agree on `X` are pointed homotopic
  (`SPshFrame.nonempty_ptHomotopy_of_comp_eq`), and pointed-homotopic maps agree on `π`.
* `C2Space.piBigraded_map_eq_of_ptHomotopy`: pointed-homotopic maps agree on `π_{m+1+w,w}`.
* `C2Spectrum.homotopyData`: abelianization before the colimit and the indices of
  `MotivicStable.lean`.
* `C2Spectrum.stableFrame`: the stable frame (`SequentialSpectrum.StableFrame`, through
  `SPshFrame.stableFrame`), with the left strength `C2Spectrum.rhoSuspStrength` of the
  `ρ`-suspension, the cylinder `Δ[1]₊` and the sphere spectrum; `C2Spectrum.SH`, `toSH`,
  `SH.stablePi s w` (the group `π_{s,w} = π_{(s-w)+wσ}`) and `SH.sphere` are its stable homotopy
  category, localization functor, homotopy groups and sphere.

## Generality

`C₂` and universe `0`, as in `C2Spectrum.lean`. The indices: `π_{s,w}` is the group of the
representation sphere `S^{s,w} = S^{(s-w)+wσ}`, the convention of `S^ρ = S^{2,1}`.

## References

* L. G. Lewis, J. P. May and M. Steinberger, *Equivariant Stable Homotopy Theory*, LNM 1213,
  Springer, 1986.
* P. Hu and I. Kriz, *Real-oriented homotopy theory and an analogue of the Adams–Novikov spectral
  sequence*, Topology 40 (2001): the grading `π_{s,w}` by `S^{s,w}`.
-/

open CategoryTheory Limits MonoidalCategory TauCeti Opposite Simplicial

noncomputable section

namespace AtlasOfSpheres

namespace C2Space

/-! ### Naturality of the adjoints -/

/-- The adjoint `A ⟶ Ω^σ Z`, followed by the path of the homotopy fibre, is the adjoint of the path
part. -/
@[reassoc]
lemma sigmaAdjoint_path {A Z : C2Space} (σ : A ⊗ signSphere ⟶ Z) :
    sigmaAdjoint σ ≫ SPshFrame.homotopyFiberPath (toFreeShift Z) =
      SPshFrame.curryConst PtSSet.interval (freeShiftAdj (sigmaAdjointPath σ)) :=
  pullback.lift_fst _ _ _

/-- The adjoint `A ⟶ Ω^σ Z`, followed by `Ω^σ Z ⟶ Z`, is `σ` at the pole. -/
@[reassoc]
lemma sigmaAdjoint_π {A Z : C2Space} (σ : A ⊗ signSphere ⟶ Z) :
    sigmaAdjoint σ ≫ sigmaLoopsπ Z = sigmaAdjointPoint σ :=
  pullback.lift_snd _ _ _

/-- `Ω^σ` on maps, followed by the path of the homotopy fibre. -/
lemma sigmaLoopsMap_path {Z Z' : C2Space} (φ : Z ⟶ Z') :
    sigmaLoopsMap φ ≫ SPshFrame.homotopyFiberPath (toFreeShift Z') =
      SPshFrame.homotopyFiberPath (toFreeShift Z) ≫
        (SPshFrame.mapsFrom C2Orbit PtSSet.interval).map (freeShiftMap φ) :=
  SPshFrame.homotopyFiberMap_path _ _ _

/-- The path part of the adjoint is natural in `Z`. -/
lemma sigmaAdjointPath_comp {A Z Z' : C2Space} (σ : A ⊗ signSphere ⟶ Z) (φ : Z ⟶ Z') :
    sigmaAdjointPath (σ ≫ φ) = sigmaAdjointPath σ ≫ φ := by
  simp only [sigmaAdjointPath, Category.assoc]

/-- The adjoint `A ⟶ Ω^σ Z` is natural in `Z`. -/
lemma sigmaAdjoint_comp {A Z Z' : C2Space} (σ : A ⊗ signSphere ⟶ Z) (φ : Z ⟶ Z') :
    sigmaAdjoint σ ≫ sigmaLoopsMap φ = sigmaAdjoint (σ ≫ φ) := by
  refine SPshFrame.homotopyFiber_hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans <| (congrArg (sigmaAdjoint σ ≫ ·)
      (sigmaLoopsMap_path φ)).trans <| (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) (sigmaAdjoint_path σ)).trans <|
      (SPshFrame.curryConst_comp _ _ _).symm.trans <|
      (congrArg (SPshFrame.curryConst PtSSet.interval)
        ((freeShiftAdj_comp _ _).trans (congrArg freeShiftAdj
          (sigmaAdjointPath_comp σ φ).symm))).trans (sigmaAdjoint_path (σ ≫ φ)).symm
  · exact (Category.assoc _ _ _).trans ((congrArg _ (sigmaLoopsMap_π φ)).trans
      ((sigmaAdjoint_π_assoc σ φ).trans ((Category.assoc _ _ _).trans
        ((Category.assoc _ _ _).trans (sigmaAdjoint_π (σ ≫ φ)).symm))))

/-- The path part of the adjoint is natural in `A`. -/
lemma sigmaAdjointPath_whisker {A' A Z : C2Space} (g : A' ⟶ A) (σ : A ⊗ signSphere ⟶ Z) :
    sigmaAdjointPath (g ▷ signSphere ≫ σ) =
      freeOrbitPlus ◁ (const PtSSet.interval ◁ g) ≫ sigmaAdjointPath σ := by
  simp only [sigmaAdjointPath]
  rw [whisker_exchange_assoc, ← BraidedCategory.braiding_naturality_right_assoc,
    ← associator_inv_naturality_right_assoc]

/-- The point part of the adjoint is natural in `A`. -/
lemma sigmaAdjointPoint_whisker {A' A Z : C2Space} (g : A' ⟶ A) (σ : A ⊗ signSphere ⟶ Z) :
    sigmaAdjointPoint (g ▷ signSphere ≫ σ) = g ≫ sigmaAdjointPoint σ := by
  simp only [sigmaAdjointPoint]
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

/-- The adjoint `A ⟶ Ω^σ Z` is natural in `A`. -/
lemma comp_sigmaAdjoint {A' A Z : C2Space} (g : A' ⟶ A) (σ : A ⊗ signSphere ⟶ Z) :
    g ≫ sigmaAdjoint σ = sigmaAdjoint (g ▷ signSphere ≫ σ) := by
  refine SPshFrame.homotopyFiber_hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans <| (congrArg (g ≫ ·) (sigmaAdjoint_path σ)).trans <|
      (SPshFrame.comp_curryConst _ _ _).trans <|
      (congrArg (SPshFrame.curryConst PtSSet.interval) ((comp_freeShiftAdj _ _).trans
        (congrArg freeShiftAdj (sigmaAdjointPath_whisker g σ).symm))).trans
      (sigmaAdjoint_path _).symm
  · exact (Category.assoc _ _ _).trans <| (congrArg (g ≫ ·) (sigmaAdjoint_π σ)).trans <|
      (sigmaAdjointPoint_whisker g σ).symm.trans (sigmaAdjoint_π _).symm

/-- The adjoint `X ⟶ Ω Ω^σ Y` is natural in `Y`. -/
lemma rhoAdjoint_comp {X Y Y' : C2Space} (σ : (circle ⊗ X) ⊗ signSphere ⟶ Y) (φ : Y ⟶ Y') :
    rhoAdjoint σ ≫ loops.map (sigmaLoopsMap φ) = rhoAdjoint (σ ≫ φ) :=
  (SPshFrame.curryConst_comp_map _ _ _).trans (congrArg _ (sigmaAdjoint_comp σ φ))

/-- The adjoint `X ⟶ Ω Ω^σ Y` is natural in `X`. -/
lemma comp_rhoAdjoint {X' X Y : C2Space} (g : X' ⟶ X) (σ : (circle ⊗ X) ⊗ signSphere ⟶ Y) :
    g ≫ rhoAdjoint σ = rhoAdjoint (rhoSusp.map g ≫ σ) :=
  (SPshFrame.comp_curryConst _ _ _).trans (congrArg _ (comp_sigmaAdjoint _ σ))

/-- **Two extensions are pointed homotopic**: along a square `f ≫ g' = (S^ρ ∧ g) ≫ f'`, the two
maps `R X ⟶ Ω Ω^σ R Y'` through `R Y` and through `R X'`. -/
theorem nonempty_ptHomotopy_suspensionLift {X X' Y Y' : C2Space} {f : rhoSusp.obj X ⟶ Y}
    {f' : rhoSusp.obj X' ⟶ Y'} {g : X ⟶ X'} {g' : Y ⟶ Y'} (h : f ≫ g' = rhoSusp.map g ≫ f') :
    Nonempty (SPshFrame.PtHomotopy C2Orbit
      (suspensionLift f ≫ loops.map (sigmaLoopsMap (fibrantReplacement.map g')))
      (fibrantReplacement.map g ≫ suspensionLift f')) :=
  SPshFrame.nonempty_ptHomotopy_of_comp_eq C2SPsh.cotensorData
    (isFibrant_loops (isFibrant_sigmaLoops (C2SPsh.frame.isFibrant_pointedFibrantReplacement Y')))
    _ _ ((Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) (toFibrantReplacement_suspensionLift f)).trans <|
      (rhoAdjoint_comp _ _).trans <| (congrArg rhoAdjoint ((Category.assoc _ _ _).trans <|
        (congrArg (f ≫ ·) (toFibrantReplacement.naturality g').symm).trans <|
        (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ toFibrantReplacement.app Y') h).trans
          (Category.assoc _ _ _))).trans <|
      (comp_rhoAdjoint g _).symm.trans <|
      (congrArg (g ≫ ·) (toFibrantReplacement_suspensionLift f').symm).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ suspensionLift f') (toFibrantReplacement.naturality g)).trans
        (Category.assoc _ _ _))

/-! ### `Ω^σ` as a functor, and the sorted loops -/

/-- `(-)^{y(C₂/e)}` keeps identities. -/
lemma freeShiftMap_id (Z : C2Space) : freeShiftMap (𝟙 Z) = 𝟙 (freeShift Z) :=
  SPshFrame.hom_ext_forget (((congrArg C2SPsh.freeShift.map (forget.map_id Z)).trans
    (C2SPsh.freeShift.map_id _)).trans (forget.map_id (freeShift Z)).symm)

/-- `(-)^{y(C₂/e)}` keeps composites. -/
lemma freeShiftMap_comp {Z Z' Z'' : C2Space} (φ : Z ⟶ Z') (ψ : Z' ⟶ Z'') :
    freeShiftMap (φ ≫ ψ) = freeShiftMap φ ≫ freeShiftMap ψ :=
  SPshFrame.hom_ext_forget (((congrArg C2SPsh.freeShift.map (forget.map_comp φ ψ)).trans
    (C2SPsh.freeShift.map_comp _ _)).trans
    (forget.map_comp (freeShiftMap φ) (freeShiftMap ψ)).symm)

/-- The map of homotopy fibres depends only on the two maps. -/
lemma homotopyFiberMap_congr {Z W Z' W' : C2Space} {f : Z ⟶ W} {f' : Z' ⟶ W'} {a a' : Z ⟶ Z'}
    {b b' : W ⟶ W'} (ha : a = a') (hb : b = b') (h : f ≫ b = a ≫ f') :
    SPshFrame.homotopyFiberMap a b h = SPshFrame.homotopyFiberMap a' b' (ha ▸ hb ▸ h) := by
  subst ha hb
  rfl

/-- **`Ω^σ` as a functor** of pointed `C₂`-spaces. -/
def sigmaLoopsFunctor : C2Space ⥤ C2Space where
  obj := sigmaLoops
  map := sigmaLoopsMap
  map_id Z := (homotopyFiberMap_congr rfl (freeShiftMap_id Z) _).trans
    (SPshFrame.homotopyFiberMap_id _)
  map_comp φ ψ := (homotopyFiberMap_congr rfl (freeShiftMap_comp φ ψ) _).trans
    (SPshFrame.homotopyFiberMap_comp _ _ _ _ _ _)

/-- **The loop functor of `π_{m+1+w,w}`**, `(Ω Ω^σ)^{min(m,w)}` after the remaining `Ω^σ`s, with
`sortedLoops (m+1) (w+1) = Ω Ω^σ ⋙ sortedLoops m w` by definition. -/
def sortedLoops : ℕ → ℕ → (C2Space ⥤ C2Space)
  | 0, 0 => 𝟭 _
  | 0, w + 1 => sigmaLoopsFunctor ⋙ sortedLoops 0 w
  | _ + 1, 0 => 𝟭 _
  | m + 1, w + 1 => sigmaLoopsFunctor ⋙ loops ⋙ sortedLoops m w

/-- The simplicial degree at which `sortedLoops m w` is read, minus one: `0` for `m ≤ w`, else
`m - w`. -/
def sortedLoopsDegree : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, 0 => m + 1
  | m + 1, w + 1 => sortedLoopsDegree m w

/-- The sorted loops keep fibrant spaces. -/
theorem isFibrant_sortedLoops : ∀ (m w : ℕ) (Z : C2Space) [Z.IsFibrant],
    ((sortedLoops m w).obj Z).IsFibrant
  | 0, 0, _, hZ => hZ
  | 0, w + 1, Z, _ => isFibrant_sortedLoops 0 w (sigmaLoops Z)
  | _ + 1, 0, _, hZ => hZ
  | m + 1, w + 1, Z, _ => isFibrant_sortedLoops m w (loops.obj (sigmaLoops Z))

/-- The sorted loops of a fibrant space are fibrant, as an instance. -/
instance (m w : ℕ) (Z : C2Space) [Z.IsFibrant] : ((sortedLoops m w).obj Z).IsFibrant :=
  isFibrant_sortedLoops m w Z

/-- The sorted loops keep pointed homotopies. -/
def ptHomotopySortedLoops : ∀ (m w : ℕ) {A W : C2Space} {h h' : A ⟶ W},
    SPshFrame.PtHomotopy C2Orbit h h' →
      SPshFrame.PtHomotopy C2Orbit ((sortedLoops m w).map h) ((sortedLoops m w).map h')
  | 0, 0, _, _, _, _, P => P
  | 0, w + 1, _, _, _, _, P => ptHomotopySortedLoops 0 w (PtHomotopy.sigmaLoops P)
  | _ + 1, 0, _, _, _, _, P => P
  | m + 1, w + 1, _, _, _, _, P =>
    ptHomotopySortedLoops m w (SPshFrame.PtHomotopy.mapsFrom PtSSet.circle
      (PtHomotopy.sigmaLoops P))

/-! ### The homotopy groups -/

/-- `π_{n+1}` at `C₂/C₂` of a fibrant pointed `C₂`-space, as a group. -/
abbrev piGroup (n : ℕ) (Z : C2Space) [Z.IsFibrant] : GrpCat.{0} :=
  GrpCat.of (SSet.KanComplex.π (n + 1) (Z.obj (op fixedOrbit)).right (PointedSSet.point _ (op ⦋0⦌)))

/-- The map of `π_{n+1}` at `C₂/C₂` of a map of fibrant pointed `C₂`-spaces. -/
def piMap (n : ℕ) {Z W : C2Space} [Z.IsFibrant] [W.IsFibrant] (φ : Z ⟶ W) :
    piGroup n Z ⟶ piGroup n W :=
  GrpCat.ofHom (SSet.KanComplex.π.mapHom (φ.app (op fixedOrbit)).right (PointedSSet.app_point _ _))

/-- `π_{n+1}` at `C₂/C₂` keeps identities. -/
lemma piMap_id (n : ℕ) (Z : C2Space) [Z.IsFibrant] : piMap n (𝟙 Z) = 𝟙 (piGroup n Z) := by
  ext a
  exact SSet.KanComplex.π.map_id a

/-- `π_{n+1}` at `C₂/C₂` keeps composites. -/
lemma piMap_comp (n : ℕ) {Z W V : C2Space} [Z.IsFibrant] [W.IsFibrant] [V.IsFibrant]
    (φ : Z ⟶ W) (ψ : W ⟶ V) : piMap n φ ≫ piMap n ψ = piMap n (φ ≫ ψ) := by
  ext a
  exact SSet.KanComplex.π.map_map _ (PointedSSet.app_point _ _) _ (PointedSSet.app_point _ _) a

/-- **Pointed-homotopic maps agree on `π_{n+1}` at `C₂/C₂`.** -/
lemma piMap_eq_of_ptHomotopy (n : ℕ) {Z W : C2Space} [Z.IsFibrant] [W.IsFibrant]
    {φ ψ : Z ⟶ W} (P : SPshFrame.PtHomotopy C2Orbit φ ψ) : piMap n φ = piMap n ψ := by
  ext a
  exact SPshFrame.PtHomotopy.π_map_eq P (op fixedOrbit) a

/-- **`π_{n+1}` at `C₂/C₂` after a functor to fibrant spaces**, as a functor to groups. -/
def piAfter (n : ℕ) (Φ : C2Space ⥤ C2Space) [∀ X, (Φ.obj X).IsFibrant] :
    C2Space ⥤ GrpCat.{0} where
  obj X := piGroup n (Φ.obj X)
  map φ := piMap n (Φ.map φ)
  map_id X := (congrArg (piMap n) (Φ.map_id X)).trans (piMap_id n _)
  map_comp φ ψ := (congrArg (piMap n) (Φ.map_comp φ ψ)).trans (piMap_comp n _ _).symm

/-- The sorted loops of a fibrant replacement are fibrant. -/
instance (m w : ℕ) (X : C2Space) : ((fibrantReplacement ⋙ sortedLoops m w).obj X).IsFibrant :=
  inferInstanceAs ((sortedLoops m w).obj (fibrantReplacement.obj X)).IsFibrant

/-- **`π^{C₂}_{m+1+w,w}(X) = π_{(m+1)+wσ}(X)`**: the homotopy group of the fixed points of the
sorted loops of the fibrant replacement, as a functor to groups. -/
def piBigraded (m w : ℕ) : C2Space ⥤ GrpCat.{0} :=
  piAfter (sortedLoopsDegree m w) (fibrantReplacement ⋙ sortedLoops m w)

/-- **The suspension map** `π_{m+1+w,w}(X) ⟶ π_{m+3+w,w+1}(Y)` along a map `S^ρ ∧ X ⟶ Y`. -/
def piSusp {X Y : C2Space} (f : rhoSusp.obj X ⟶ Y) (m w : ℕ) :
    (piBigraded m w).obj X ⟶ (piBigraded (m + 1) (w + 1)).obj Y :=
  piMap (sortedLoopsDegree m w) ((sortedLoops m w).map (suspensionLift f))

/-- **The suspension map is natural** in the map `S^ρ ∧ X ⟶ Y`. -/
theorem piSusp_natural {X X' Y Y' : C2Space} {f : rhoSusp.obj X ⟶ Y}
    {f' : rhoSusp.obj X' ⟶ Y'} {g : X ⟶ X'} {g' : Y ⟶ Y'} (h : f ≫ g' = rhoSusp.map g ≫ f')
    (m w : ℕ) :
    piSusp f m w ≫ (piBigraded (m + 1) (w + 1)).map g' =
      (piBigraded m w).map g ≫ piSusp f' m w := by
  obtain ⟨P⟩ := nonempty_ptHomotopy_suspensionLift h
  change piMap (sortedLoopsDegree m w) ((sortedLoops m w).map (suspensionLift f)) ≫
      piMap (sortedLoopsDegree m w)
        ((sortedLoops m w).map (loops.map (sigmaLoopsMap (fibrantReplacement.map g')))) =
    piMap (sortedLoopsDegree m w) ((sortedLoops m w).map (fibrantReplacement.map g)) ≫
      piMap (sortedLoopsDegree m w) ((sortedLoops m w).map (suspensionLift f'))
  rw [piMap_comp, piMap_comp, ← Functor.map_comp, ← Functor.map_comp]
  exact piMap_eq_of_ptHomotopy _ (ptHomotopySortedLoops m w P)

/-- **Pointed-homotopic maps agree on `π_{m+1+w,w}` at `C₂/C₂`**: their fibrant replacements are
pointed homotopic (`SPshFrame.nonempty_ptHomotopy_pointedFibrantReplacementMap`), and so are the
sorted loops of these. -/
theorem piBigraded_map_eq_of_ptHomotopy {X Y : C2Space} {f f' : X ⟶ Y}
    (P : SPshFrame.PtHomotopy C2Orbit f f') (m w : ℕ) :
    (piBigraded m w).map f = (piBigraded m w).map f' := by
  obtain ⟨Q⟩ := SPshFrame.nonempty_ptHomotopy_pointedFibrantReplacementMap C2SPsh.cotensorData P
  exact piMap_eq_of_ptHomotopy _ (ptHomotopySortedLoops m w Q)

end C2Space

namespace C2Spectrum

open C2Space

/-- The start `N` of the stabilizing sequence for `π_{s,w}`: `w + N ≥ 0` and `s - w + N ≥ 2`
(the formula of `stablePiStart` in `MotivicStable.lean`). -/
def piStart (s w : ℤ) : ℕ := (max (-w) (w - s + 2)).toNat

/-- The first index at the start, `m = s - w + N - 1`. -/
def piDegree (s w : ℤ) : ℕ := (s - w + piStart s w - 1).toNat

/-- The weight at the start, `w + N`. -/
def piWeight (s w : ℤ) : ℕ := (w + piStart s w).toNat

/-- **The homotopy data of `C₂`-spectra** (`SequentialSpectrum.HomotopyData`): the groups
`π_{m+1+w,w}` at `C₂/C₂`, the suspension maps along `S^ρ ∧ X ⟶ Y` and their naturality,
abelianization (written additively) before the colimit, and the indices `piStart`, `piDegree`,
`piWeight`. -/
def homotopyData : SequentialSpectrum.HomotopyData rhoSusp GrpCat.{0} AddCommGrpCat.{0} where
  π := piBigraded
  susp f m w := piSusp f m w
  susp_natural h m w := piSusp_natural h m w
  L := GrpCat.abelianize ⋙ CommGrpCat.toAddCommGrp
  start := piStart
  degree := piDegree
  weight := piWeight

/-- The `π_{*,*}`-isomorphisms of `C₂`-spectra. -/
abbrev piIsomorphisms : MorphismProperty C2Spectrum := homotopyData.piIsomorphisms

/-- **The left strength of the `ρ`-suspension**: `K ∧ -` moves past `S¹` by the braiding
(`SequentialSpectrum.braidedStrength`). -/
def rhoSuspStrength : SequentialSpectrum.LeftStrength rhoSusp :=
  SequentialSpectrum.braidedStrength circle signSphere

/-- **The stable frame of `C₂`-spectra** (`SequentialSpectrum.StableFrame`): the homotopy data
`homotopyData`, the left strength of the `ρ`-suspension, the cylinder `Δ[1]₊`, and the sphere
spectrum. Everything below, `SH(C₂)`, its sphere, the homotopies and the completion
(`C2Completion.lean`), is the general construction for it. -/
abbrev stableFrame : SequentialSpectrum.StableFrame rhoSusp GrpCat.{0} AddCommGrpCat.{0} :=
  SPshFrame.stableFrame homotopyData rhoSuspStrength
    (fun m w _ _ _ _ P ↦ piBigraded_map_eq_of_ptHomotopy P m w) C2Spectrum.sphere

/-- **The stable homotopy category `SH(C₂)`** of genuine `C₂`-spectra, as the localization of the
`S^ρ`-spectra at the `π_{*,*}`-isomorphisms: the stable homotopy category of the frame
`stableFrame`. -/
abbrev SH : Type 1 := stableFrame.StableCategory

/-- The localization functor from `C₂`-spectra to `SH(C₂)`. -/
abbrev toSH : C2Spectrum ⥤ SH := stableFrame.toStable

namespace SH

/-- **The homotopy group `π_{s,w} = π_{(s-w)+wσ}` on `SH(C₂)`.** -/
abbrev stablePi (s w : ℤ) : SH ⥤ AddCommGrpCat.{0} := stableFrame.stablePiLocalized s w

/-- `π_{s,w}` on `SH(C₂)` restricts to `π_{s,w}` of spectra. -/
@[deprecated SequentialSpectrum.HomotopyData.toStable_comp_stablePiLocalized +typeChanged
  (since := "2026-12-20")]
lemma toSH_comp_stablePi (s w : ℤ) :
    toSH ⋙ stablePi s w = homotopyData.stablePiFunctor s w :=
  homotopyData.toStable_comp_stablePiLocalized s w

/-- The sphere spectrum, as an object of `SH(C₂)`. -/
abbrev sphere : SH := stableFrame.stableSphere

end SH

/-- A map of `C₂`-spectra is an isomorphism in `SH(C₂)` exactly when it is a
`π_{*,*}`-isomorphism. -/
@[deprecated SequentialSpectrum.HomotopyData.isIso_toStable_map_iff +typeChanged
  (since := "2026-12-20")]
theorem isIso_toSH_map_iff {E F : C2Spectrum} (f : E ⟶ F) :
    IsIso (toSH.map f) ↔ piIsomorphisms f :=
  homotopyData.isIso_toStable_map_iff f

end C2Spectrum

end AtlasOfSpheres
