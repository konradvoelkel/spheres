import AtlasOfSpheres.TauCeti
import AtlasOfSpheres.ForMathlib.CategoryTheory.SequentialSpectrumHomotopy
import TauCeti.Topology.Category.BasedTopologicalSpace.ReducedSuspension
import TauCeti.Topology.Category.BasedTopologicalSpace.HomotopyGroup

/-!
# Classical spectra of based spaces, and the stable homotopy category

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A classical spectrum is a sequence of based topological spaces with maps `ΣEᵢ ⟶ Eᵢ₊₁` out of the
reduced suspension: a sequential spectrum (`ForMathlib/CategoryTheory/SequentialSpectrum.lean`) of
TauCeti's functor `BasedTopologicalSpace.reducedSuspension`. Its homotopy groups are the colimits of
`πₖ₊ₙ(E(n))`, and the stable homotopy category is the localization at the maps that induce
isomorphisms on all of them. This is the third instance of `SequentialSpectrum.HomotopyData`, after
`SH(S)` and `SH(C₂)`.

*Indexing.* The object `E.obj i` is the space of level `i + 1`: TauCeti's suspension map
`Sⁿ × I → Sⁿ⁺¹` starts at `n = 1`, and a spectrum is determined up to `π_*`-isomorphism by its
spaces of positive level.

## Main definitions

* `ClassicalSpectrum`: the category of these spectra; `ClassicalSpectrum.ofCylinder`: a spectrum
  from maps `Eᵢ × I → Eᵢ₊₁` that collapse `Eᵢ × ∂I ∪ {*} × I`.
* `ClassicalSpectrum.homotopyData`: the homotopy groups `πₘ₊₂` with their suspension maps, and the
  indices of the colimit. The second index of the general layer is not used.
* `ClassicalSpectrum.Pi E k`: the homotopy group `πₖ(E)` for every integer `k`;
  `ClassicalSpectrum.piMap f k`: the homomorphism of a map of spectra.
* `ClassicalSpectrum.SH`, `toSH`, `SH.Pi X k`: the stable homotopy category, the localization
  functor, and the homotopy groups of its objects.
* `ClassicalSpectrum.sphere`: the sphere spectrum, with the space `Sⁱ⁺¹` and TauCeti's suspension
  map; `ClassicalSpectrum.stemToSphere k : π^s_k → πₖ(𝕊)`.

## Main results

* `ClassicalSpectrum.susp_mk`: the suspension map sends the class of `p` to the class of
  `(y, s) ↦ σ (p y, s)`.
* `ClassicalSpectrum.stemToSphere_bijective`: *TauCeti's stable stem is the homotopy group of the
  sphere spectrum*, for `k ≥ 0`.

## What is not proved

That the localization is the stable homotopy category of the literature. It is by standard results:
a map `ΣX → Y` is a map `X → ΩY`, loop spaces keep weak equivalences, and so the singular complex
and the geometric realization compare these spectra with the sequential spectra of simplicial sets,
whose stable equivalences are the `π_*`-isomorphisms (Bousfield and Friedlander).

## References

* A. K. Bousfield, E. M. Friedlander, _Homotopy theory of Γ-spaces, spectra, and bisimplicial
  sets_, LNM 658 (1978), Section 2. Not read for this file, so without a precise locator.
-/

open CategoryTheory Limits TauCeti
open scoped Topology Topology.Homotopy

noncomputable section

namespace AtlasOfSpheres

/-- The unit interval. -/
local notation "I" => unitInterval

/-- *Classical spectra*: based spaces `E.obj i`, the space of level `i + 1`, with maps from the
reduced suspension of each to the next. -/
abbrev ClassicalSpectrum : Type 1 :=
  SequentialSpectrum BasedTopologicalSpace.reducedSuspension.{0}

namespace ClassicalSpectrum

/-! ### Structure maps out of a cylinder -/

/-- The based map `ΣX ⟶ Y` of a map `X × I → Y` that collapses `X × ∂I ∪ {*} × I`. -/
def structureMap {X Y : BasedTopologicalSpace.{0}} (f : C(X.carrier × I, Y.carrier))
    (h0 : ∀ x, f (x, 0) = Y.basepoint) (h1 : ∀ x, f (x, 1) = Y.basepoint)
    (hpt : ∀ t, f (X.basepoint, t) = Y.basepoint) :
    BasedTopologicalSpace.reducedSuspension.obj X ⟶ Y :=
  BasedTopologicalSpace.Hom.mk
    (ReducedSuspension.lift f Y.basepoint (by
      rintro ⟨x, t⟩ (h | h | h)
      · exact (congrArg (fun y ↦ f (y, t)) h).trans (hpt t)
      · exact (congrArg (fun s ↦ f (x, s)) h).trans (h0 x)
      · exact (congrArg (fun s ↦ f (x, s)) h).trans (h1 x)))
    (ReducedSuspension.lift_basepoint _ _ _)

/-- The map `ΣX ⟶ Y` of a map of the cylinder has the values of that map. -/
@[simp]
theorem structureMap_mk {X Y : BasedTopologicalSpace.{0}} (f : C(X.carrier × I, Y.carrier))
    (h0 : ∀ x, f (x, 0) = Y.basepoint) (h1 : ∀ x, f (x, 1) = Y.basepoint)
    (hpt : ∀ t, f (X.basepoint, t) = Y.basepoint) (p : X.carrier × I) :
    (structureMap f h0 h1 hpt).toContinuousMap (ReducedSuspension.mk p) = f p :=
  ReducedSuspension.lift_mk (x₀ := X.basepoint) f Y.basepoint (by
      rintro ⟨x, t⟩ (h | h | h)
      · exact (congrArg (fun y ↦ f (y, t)) h).trans (hpt t)
      · exact (congrArg (fun s ↦ f (x, s)) h).trans (h0 x)
      · exact (congrArg (fun s ↦ f (x, s)) h).trans (h1 x)) p

/-- *A spectrum from maps of cylinders* `Eᵢ × I → Eᵢ₊₁` that collapse `Eᵢ × ∂I ∪ {*} × I`. -/
@[simps]
def ofCylinder (E : ℕ → BasedTopologicalSpace.{0})
    (f : ∀ i, C((E i).carrier × I, (E (i + 1)).carrier))
    (h0 : ∀ i x, f i (x, 0) = (E (i + 1)).basepoint)
    (h1 : ∀ i x, f i (x, 1) = (E (i + 1)).basepoint)
    (hpt : ∀ i t, f i ((E i).basepoint, t) = (E (i + 1)).basepoint) : ClassicalSpectrum where
  obj := E
  σ i := structureMap (f i) (h0 i) (h1 i) (hpt i)

/-- *A map of spectra* between spectra given by maps of cylinders: based maps in every degree that
commute with the maps of the cylinders. -/
def ofCylinderHom {E E' : ℕ → BasedTopologicalSpace.{0}}
    {f : ∀ i, C((E i).carrier × I, (E (i + 1)).carrier)}
    {h0 h1 hpt} {f' : ∀ i, C((E' i).carrier × I, (E' (i + 1)).carrier)} {h0' h1' hpt'}
    (g : ∀ i, E i ⟶ E' i)
    (hg : ∀ i x t, (g (i + 1)).toContinuousMap (f i (x, t)) =
      f' i ((g i).toContinuousMap x, t)) :
    ofCylinder E f h0 h1 hpt ⟶ ofCylinder E' f' h0' h1' hpt' where
  app := g
  comm i := BasedTopologicalSpace.Hom.ext <| ReducedSuspension.continuousMap_ext fun p ↦ by
    refine ((congrArg (g (i + 1)).toContinuousMap
      (structureMap_mk (f i) (h0 i) (h1 i) (hpt i) p)).trans (hg i p.1 p.2)).trans ?_
    exact ((congrArg (structureMap (f' i) (h0' i) (h1' i) (hpt' i)).toContinuousMap
      (ReducedSuspension.map_mk _ (g i).map_basepoint p)).trans
      (structureMap_mk (f' i) (h0' i) (h1' i) (hpt' i) _)).symm

/-! ### The homotopy groups -/

/-- The suspension map `πₘ₊₂(X) ⟶ πₘ₊₃(Y)` along a based map `ΣX ⟶ Y`: TauCeti's suspension
homomorphism followed by the map. -/
def susp {X Y : BasedTopologicalSpace.{0}}
    (f : BasedTopologicalSpace.reducedSuspension.obj X ⟶ Y) (m : ℕ) :
    (BasedTopologicalSpace.homotopyCommGroupFunctor (Fin (m + 2))).obj X ⟶
      (BasedTopologicalSpace.homotopyCommGroupFunctor (Fin (m + 1 + 2))).obj Y :=
  CommGrpCat.ofHom ((HomotopyGroup.mapHom f.toContinuousMap f.map_basepoint).comp
    (HomotopyGroup.suspension X.carrier X.basepoint (m + 1)))

/-- *The suspension map on classes*: `[p]` goes to `[(y, s) ↦ f [p y, s]]`. -/
theorem susp_mk {X Y : BasedTopologicalSpace.{0}}
    (f : BasedTopologicalSpace.reducedSuspension.obj X ⟶ Y) (m : ℕ)
    (p : Ω^ (Fin (m + 2)) X.carrier X.basepoint) (q : Ω^ (Fin (m + 3)) Y.carrier Y.basepoint)
    (hq : ∀ t, q t = f.toContinuousMap (ReducedSuspension.mk (p (Fin.init t), t (Fin.last _)))) :
    (susp f m).hom (⟦p⟧ : π_ (m + 2) _ _) = (⟦q⟧ : π_ (m + 3) _ _) := by
  refine (congrArg (HomotopyGroup.map f.toContinuousMap f.map_basepoint)
    (HomotopyGroup.suspension_mk (m + 1) p)).trans ((HomotopyGroup.map_mk _ _ _).trans ?_)
  exact congrArg _ (GenLoop.ext _ _ fun t ↦ ((GenLoop.map_apply _ _ _ t).trans
    (congrArg f.toContinuousMap (GenLoop.suspension_apply p t))).trans (hq t).symm)

/-- The suspension map is natural in the map `ΣX ⟶ Y`. -/
theorem susp_natural {X X' Y Y' : BasedTopologicalSpace.{0}}
    {f : BasedTopologicalSpace.reducedSuspension.obj X ⟶ Y}
    {f' : BasedTopologicalSpace.reducedSuspension.obj X' ⟶ Y'} {g : X ⟶ X'} {g' : Y ⟶ Y'}
    (h : f ≫ g' = BasedTopologicalSpace.reducedSuspension.map g ≫ f') (m : ℕ) :
    susp f m ≫ (BasedTopologicalSpace.homotopyCommGroupFunctor (Fin (m + 1 + 2))).map g' =
      (BasedTopologicalSpace.homotopyCommGroupFunctor (Fin (m + 2))).map g ≫ susp f' m := by
  ext a
  induction a using Quotient.inductionOn with
  | h p =>
    have h' (z) : g'.toContinuousMap (f.toContinuousMap (ReducedSuspension.mk z)) =
        f'.toContinuousMap (ReducedSuspension.mk (g.toContinuousMap z.1, z.2)) :=
      (congrArg (fun k : BasedTopologicalSpace.reducedSuspension.obj X ⟶ Y' ↦
        k.toContinuousMap (ReducedSuspension.mk z)) h).trans
        (congrArg f'.toContinuousMap (ReducedSuspension.map_mk _ g.map_basepoint z))
    refine (congrArg (HomotopyGroup.map g'.toContinuousMap g'.map_basepoint)
      (susp_mk f m p (GenLoop.map f.toContinuousMap f.map_basepoint (GenLoop.suspension p))
        fun t ↦ (GenLoop.map_apply _ _ _ t).trans
          (congrArg f.toContinuousMap (GenLoop.suspension_apply p t)))).trans ?_
    refine (HomotopyGroup.map_mk _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (susp f' m).hom
      (HomotopyGroup.map_mk g.toContinuousMap g.map_basepoint p)).symm
    refine (susp_mk f' m _ _ fun t ↦ ?_).symm
    exact (GenLoop.map_apply _ _ _ t).trans <| (congrArg g'.toContinuousMap
      ((GenLoop.map_apply _ _ _ t).trans
        (congrArg f.toContinuousMap (GenLoop.suspension_apply p t)))).trans <| (h' _).trans <|
      congrArg (fun x ↦ f'.toContinuousMap (ReducedSuspension.mk (x, t (Fin.last _))))
        (GenLoop.map_apply g.toContinuousMap g.map_basepoint p (Fin.init t)).symm

/-- The index `i` at which the sequence of `πₖ` starts: `1` for `k ≥ 0`, the space of level `2`, and
`1 - k` for `k < 0`. -/
def piStart : ℤ → ℕ
  | .ofNat _ => 1
  | .negSucc m => m + 2

/-- The number `m = k + i - 1` for which the sequence of `πₖ` starts with `πₘ₊₂`. -/
def piDegree : ℤ → ℕ
  | .ofNat k => k
  | .negSucc _ => 0

/-- The sequence of `πₖ` starts in the right degree: `πₘ₊₂` of the space of level `i + 1` belongs to
`πₖ` for `k = (m + 2) - (i + 1)`. -/
theorem piDegree_add (k : ℤ) : ((piDegree k + 2 : ℕ) : ℤ) = k + (piStart k + 1 : ℕ) := by
  cases k <;> simp only [piDegree, piStart, Int.ofNat_eq_natCast, Int.negSucc_eq] <;> omega

/-- *The homotopy data of classical spectra* (`SequentialSpectrum.HomotopyData`): the commutative
groups `πₘ₊₂`, written additively before the colimit, the suspension maps, and the indices
`piStart`, `piDegree`. The second index of the general layer is constant. -/
def homotopyData : SequentialSpectrum.HomotopyData BasedTopologicalSpace.reducedSuspension.{0}
    CommGrpCat.{0} AddCommGrpCat.{0} where
  π m _ := BasedTopologicalSpace.homotopyCommGroupFunctor (Fin (m + 2))
  susp f m _ := susp f m
  susp_natural h m _ := susp_natural h m
  L := CommGrpCat.toAddCommGrp
  start k _ := piStart k
  degree k _ := piDegree k
  weight _ _ := 0

/-- *The homotopy group `πₖ(E)`* of a classical spectrum, for every integer `k`: the colimit of
`πₖ₊ₙ` of the space of level `n`. -/
def Pi (E : ClassicalSpectrum) (k : ℤ) : Type := homotopyData.stablePi E k 0

/-- `πₖ(E)` is an abelian group. -/
instance (E : ClassicalSpectrum) (k : ℤ) : AddCommGroup (E.Pi k) :=
  inferInstanceAs (AddCommGroup (homotopyData.stablePi E k 0))

/-- *The homomorphism `πₖ(E) → πₖ(F)` of a map of spectra.* -/
def piMap {E F : ClassicalSpectrum} (f : E ⟶ F) (k : ℤ) : E.Pi k →+ F.Pi k :=
  ((homotopyData.stablePiFunctor k 0).map f).hom

/-! ### The stable homotopy category -/

/-- *The stable homotopy category*: the localization of the classical spectra at the maps that
induce isomorphisms of all homotopy groups. -/
abbrev SH : Type 1 := homotopyData.StableCategory

/-- The localization functor from classical spectra to the stable homotopy category. -/
abbrev toSH : ClassicalSpectrum ⥤ SH := homotopyData.toStable

/-- *The homotopy group `πₖ(X)`* of an object of the stable homotopy category. -/
def SH.Pi (X : SH) (k : ℤ) : Type := (homotopyData.stablePiLocalized k 0).obj X

/-- `πₖ(X)` is an abelian group. -/
instance (X : SH) (k : ℤ) : AddCommGroup (SH.Pi X k) :=
  inferInstanceAs (AddCommGroup ((homotopyData.stablePiLocalized k 0).obj X))

/-- The homomorphism `πₖ(X) → πₖ(Y)` of a morphism of the stable homotopy category. -/
def SH.piMap {X Y : SH} (f : X ⟶ Y) (k : ℤ) : SH.Pi X k →+ SH.Pi Y k :=
  ((homotopyData.stablePiLocalized k 0).map f).hom

/-- `πₖ` of a spectrum, read in the stable homotopy category, is `πₖ` of the spectrum. -/
def piToSH (E : ClassicalSpectrum) (k : ℤ) : E.Pi k ≃+ SH.Pi (toSH.obj E) k :=
  (eqToIso (Functor.congr_obj (homotopyData.toStable_comp_stablePiLocalized k 0) E).symm
    ).addCommGroupIsoToAddEquiv

/-! ### The sphere spectrum and the stable stems -/

/-- The sphere `Sⁱ⁺¹` at TauCeti's north pole, as a based space. -/
abbrev sphereSpace (i : ℕ) : BasedTopologicalSpace.{0} := ⟨Sphere (i + 1), Sphere.pt (i + 1)⟩

/-- *The sphere spectrum*: `Sⁱ⁺¹` in degree `i`, with TauCeti's suspension maps
`Sⁿ × I → Sⁿ⁺¹`. -/
def sphere : ClassicalSpectrum :=
  ofCylinder sphereSpace (fun i ↦ sphereSuspensionMap (i + 1))
    (fun i ↦ sphereSuspensionMap_zero (n := i + 1)) (fun i ↦ sphereSuspensionMap_one (n := i + 1))
    (fun i ↦ sphereSuspensionMap_sphereNorthPole (n := i + 1))

/-- The suspension map of the sphere spectrum is TauCeti's suspension homomorphism of spheres. -/
theorem susp_sphere (i m : ℕ) (a : SpherePi (i + 1) (m + 2)) :
    (susp (sphere.σ i) m).hom a = sphereSuspensionHom (i + 1) (m + 1) a := by
  induction a using Quotient.inductionOn with
  | h p =>
    let q : Ω^ (Fin (m + 3)) (Sphere (i + 2)) (Sphere.pt (i + 2)) :=
      GenLoop.map (sphere.σ i).toContinuousMap (sphere.σ i).map_basepoint (GenLoop.suspension p)
    have hq (t) : q t = (sphere.σ i).toContinuousMap
        (ReducedSuspension.mk (p (Fin.init t), t (Fin.last _))) :=
      (GenLoop.map_apply _ _ _ t).trans
        (congrArg (sphere.σ i).toContinuousMap (GenLoop.suspension_apply p t))
    exact (susp_mk (sphere.σ i) m p q hq).trans (sphereSuspensionHom_mk p q fun t ↦
      (hq t).trans (structureMap_mk (X := sphereSpace i) (Y := sphereSpace (i + 1))
        (sphereSuspensionMap (i + 1)) (sphereSuspensionMap_zero (n := i + 1))
        (sphereSuspensionMap_one (n := i + 1))
        (sphereSuspensionMap_sphereNorthPole (n := i + 1)) _)).symm

/-- The term `πₘ₊₂(E.obj i)` of the sequences of a spectrum, written additively. -/
abbrev term (E : ClassicalSpectrum) (m i : ℕ) : AddCommGrpCat.{0} :=
  AddCommGrpCat.of (Additive (π_ (m + 2) (E.obj i).carrier (E.obj i).basepoint))

/-- The suspension map between the terms `πₘ₊₂(E.obj i)` and `πₘ₊₃(E.obj (i + 1))`. -/
def termSusp (E : ClassicalSpectrum) (m i : ℕ) : E.term m i ⟶ E.term (m + 1) (i + 1) :=
  AddCommGrpCat.ofHom (susp (E.σ i) m).hom.toAdditive

/-- Suspension commutes with the renumbering of spaces along `i = i'`. -/
theorem eqToHom_comp_termSusp (E : ClassicalSpectrum) (m : ℕ) {i i' : ℕ} (h : i = i') :
    eqToHom (congrArg (E.term m) h) ≫ E.termSusp m i' =
      E.termSusp m i ≫ eqToHom (congrArg (fun a ↦ E.term (m + 1) (a + 1)) h) := by
  subst h
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The step of TauCeti's sequence of the stable stem is the suspension map of the sphere
spectrum. -/
theorem stableStemSequence_map_eq (k j : ℕ) :
    (stableStemSequence k).map (homOfLE (j.le_add_right 1)) =
      sphere.termSusp (k + j) (j + 1) :=
  (stableStemSequence_map_succ k j).trans <| AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun a ↦
    congrArg Additive.ofMul (susp_sphere (j + 1) (k + j) a.toMul).symm

/-- The sequence whose colimit is `πₖ(E)`, written additively. -/
abbrev sequence (E : ClassicalSpectrum) (k : ℤ) : ℕ ⥤ AddCommGrpCat.{0} :=
  homotopyData.piSequence E (piStart k) (piDegree k) 0 ⋙ homotopyData.L

/-- The step of the sequence of `πₖ(E)` is the suspension map of `E`. -/
theorem sequence_map_succ (E : ClassicalSpectrum) (k : ℤ) (j : ℕ) :
    (E.sequence k).map (homOfLE (j.le_add_right 1)) =
      E.termSusp (piDegree k + j) (piStart k + j) :=
  congrArg homotopyData.L.map
    (SequentialSpectrum.HomotopyData.piSequence_map_succ homotopyData E (piStart k) (piDegree k)
      0 j)

/-- *The sequence of the stable stem `π^s_k` is the sequence of `πₖ(𝕊)`*, for `k ≥ 0`. -/
def stemSequenceHom (k : ℕ) : stableStemSequence k ⟶ sphere.sequence k :=
  NatTrans.ofSequence (fun j ↦ eqToHom (congrArg (sphere.term (k + j)) (Nat.add_comm j 1)))
    fun j ↦ by
      rw [stableStemSequence_map_eq]
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (sequence_map_succ sphere k j).symm)
      exact (eqToHom_comp_termSusp sphere (k + j) (Nat.add_comm j 1)).symm

/-- Every term of the comparison is an isomorphism. -/
theorem isIso_stemSequenceHom (k : ℕ) : IsIso (stemSequenceHom k) :=
  have (j : ℕ) : IsIso ((stemSequenceHom k).app j) :=
    inferInstanceAs (IsIso (eqToHom (congrArg (sphere.term (k + j)) (Nat.add_comm j 1))))
  NatIso.isIso_of_isIso_app _

/-- *TauCeti's stable stem is the homotopy group of the sphere spectrum*, for `k ≥ 0`. -/
def stemIsoSphere (k : ℕ) : stableStem k ≅ homotopyData.stablePi sphere (k : ℤ) 0 :=
  IsColimit.coconePointsIsoOfNatIso (isColimitStableStemCocone k)
    (colimit.isColimit (sphere.sequence k))
    (@asIso _ _ _ _ (stemSequenceHom k) (isIso_stemSequenceHom k))

/-- *The stable stem maps to the homotopy group of the sphere spectrum.* For `k ≥ 0` it is the
comparison of the two colimits, an isomorphism (`stemIsoSphere`). For `k < 0` it is `0`: there
`π^s_k` is the zero group (`stableStem_subsingleton_of_neg`), so there is no other
homomorphism. -/
def stemToSphere : (k : ℤ) → StableStem k →+ sphere.Pi k
  | .ofNat k => (stemIsoSphere k).hom.hom
  | .negSucc _ => 0

/-- The comparison of the stable stem with the sphere spectrum is bijective, for `k ≥ 0`. -/
theorem stemToSphere_bijective (k : ℕ) : Function.Bijective (stemToSphere k) :=
  (ConcreteCategory.isIso_iff_bijective (stemIsoSphere k).hom).1 inferInstance

end ClassicalSpectrum

end AtlasOfSpheres
