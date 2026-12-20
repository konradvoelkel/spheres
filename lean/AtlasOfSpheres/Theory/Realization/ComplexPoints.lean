import AtlasOfSpheres.Theory.Motivic.MotivicFibrant
import AtlasOfSpheres.Theory.Realization.NisnevichHomotopy
import Mathlib.Topology.Compactness.Paracompact
import TauCeti.Topology.Algebra.PointTopology.Scheme.FiberProduct
import TauCeti.Topology.Algebra.PointTopology.Scheme.Functor
import TauCeti.Topology.Algebra.PointTopology.Scheme.LocallyCompact
import TauCeti.Topology.Algebra.PointTopology.Scheme.Separation
import TauCeti.Topology.Algebra.PointTopology.Scheme.Smooth

/-!
# Distinguished squares on complex and real points

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For a scheme `X` over a ring `k` and a complete normed field `K` over `k`, TauCeti has the space
`X(K)` (`SchemePointTopology.Points`, functor `pointsFunctor`, over `ℂ` `complexPointsFunctor`):
Hausdorff for separated `X`, locally compact for `X` locally of finite type over a locally compact
`K`, and a smooth morphism is open on points.

## Main results

* `isLocalHomeomorph_map_of_etale`: an étale morphism is a local homeomorphism on points.
* `secondCountableTopology_points`: `X(K)` is second countable for `X` of finite type.
* `existsUnique_lift_of_distinguishedSquare`: in an elementary distinguished square a point of `X`
  outside `U` has exactly one preimage in `V`.
* `exists_homotopyEquiv_points`, `SmFtSite.DistSquare.exists_homotopyEquiv_points`: for a
  distinguished square of the site the projection of the double mapping cylinder of
  `U(K) ⟵ W(K) ⟶ V(K)` to `X(K)` is a homotopy equivalence (`K = ℝ, ℂ`;
  `research/archive/lean-milestone-4-work-packages.md`, package 4.3).

## Generality

A scheme over a commutative ring `k` and a nontrivially normed field `K` over `k`, complete for
the local homeomorphisms; the homotopy equivalence for distinguished squares needs `K` locally
compact and second countable and `X` compact, separated and locally of finite type. The atlas uses
`K = ℂ` over `k = ℂ` and over `k = ℝ`.

## References

None read for this file. An étale morphism is a local homeomorphism on points because it is open
on points (it is smooth; TauCeti) and locally injective (its diagonal is an open immersion); the
descent statement is reduced to `DoubleCyl.exists_homotopyEquiv` (`NisnevichHomotopy.lean`).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Topology
open TauCeti.SchemePointTopology
open scoped TauCeti.PointTopology TauCeti.SchemePointTopology


noncomputable section

namespace AtlasOfSpheres

variable {k K : Type u} [CommRing k] [NontriviallyNormedField K] [Algebra k K]
  {X Y : Scheme.{u}} {fX : X ⟶ Spec (.of k)} {fY : Y ⟶ Spec (.of k)}

/-- An étale morphism is locally injective on points: its diagonal is an open immersion. -/
theorem isLocallyInjective_map_of_etale (g : X ⟶ Y) (hg : g ≫ fY = fX) [Etale g] :
    IsLocallyInjective (map (R := K) g hg) := by
  rw [isLocallyInjective_iff_isOpen_diagonal]
  let fP : pullback g g ⟶ Spec (.of k) := pullback.fst g g ≫ fX
  let e := pointsHomeomorphOfIsPullback (R := K) (IsPullback.of_hasPullback g g) (fX := fX)
    (fY := fX) (fP := fP) rfl hg hg
  have hd : pullback.diagonal g ≫ fP = fX := by simp [fP]
  have ho := (isOpenEmbedding_of_isOpenImmersion (R := K) (pullback.diagonal g) hd).isOpen_range
  have : Function.pullbackDiagonal (map (R := K) g hg) =
      e '' Set.range (map (R := K) (pullback.diagonal g) hd) := by
    rw [← Set.range_comp]
    ext q
    constructor
    · intro hq
      refine ⟨q.val.1, Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
      · simp [e]
      · exact (by simp [e] : _ = q.val.1.val).trans (congrArg Subtype.val hq)
    · rintro ⟨x, rfl⟩
      exact Subtype.ext (by simp [e, Function.Pullback.fst, Function.Pullback.snd])
  rw [this]
  exact e.isOpenMap _ ho

/-- An étale morphism is a local homeomorphism on points. -/
theorem isLocalHomeomorph_map_of_etale [CompleteSpace K] (g : X ⟶ Y) (hg : g ≫ fY = fX)
    [Etale g] : IsLocalHomeomorph (map (R := K) g hg) := by
  have ho := isOpenMap_map_of_smooth (K := K) g hg
  have hc := continuous_map (R := K) g hg
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x ↦ ?_
  obtain ⟨B, hB, hx, hinj⟩ := isLocallyInjective_map_of_etale (K := K) g hg x
  exact ⟨B, hB.mem_nhds hx, .of_continuous_injective_isOpenMap
    (hc.comp continuous_subtypeVal) hinj.injective (ho.comp hB.isOpenMap_subtypeVal)⟩

/-- The points of a scheme of finite type are second countable. -/
theorem secondCountableTopology_points [SecondCountableTopology K] [LocallyOfFiniteType fX]
    [CompactSpace X] : SecondCountableTopology (Points (R := K) fX) := by
  let 𝒰 := X.affineCover.finiteSubcover
  choose y hy using fun x : Points (R := K) fX ↦ 𝒰.exists_eq (x.val (IsLocalRing.closedPoint K))
  have key : ∀ i : 𝒰.I₀, ∃ s : Set (Points (R := K) fX), IsOpen s ∧ SecondCountableTopology s ∧
      ∀ x : Points (R := K) fX, x.val (IsLocalRing.closedPoint K) ∈ Set.range (𝒰.f i) → x ∈ s := by
    intro i
    have : IsAffine (𝒰.X i) := by dsimp [𝒰]; infer_instance
    let a : k →+* Γ(𝒰.X i, ⊤) := (Spec.preimage ((𝒰.X i).isoSpec.inv ≫ 𝒰.f i ≫ fX)).hom
    let : Algebra k Γ(𝒰.X i, ⊤) := a.toAlgebra
    let A := CommAlgCat.of k Γ(𝒰.X i, ⊤)
    let j : Spec (.of A) ⟶ X := (𝒰.X i).isoSpec.inv ≫ 𝒰.f i
    have hj : j ≫ fX = Spec.algebraMap k A := by
      unfold Spec.algebraMap
      rw [RingHom.algebraMap_toAlgebra a, Category.assoc]
      exact (Spec.map_preimage _).symm
    have : Algebra.FiniteType k A :=
      LocallyOfFiniteType.Spec_algebraMap_iff.mp (hj ▸ inferInstance)
    obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
    have : SecondCountableTopology (A →ₐ[k] K) :=
      (TauCeti.PointTopology.isEmbedding_eval_generators (a := ((↑) : s → A))
        (by simpa using hs)).secondCountableTopology
    have he := isOpenEmbedding_chartPoint (R := K) fX A j hj
    refine ⟨_, he.isOpen_range, he.toIsEmbedding.toHomeomorph.symm.secondCountableTopology, ?_⟩
    rintro x ⟨z, hz⟩
    refine (mem_range_chartPoint_iff_closedPoint fX A j hj x).2 ⟨(𝒰.X i).isoSpec.hom z, ?_⟩
    rw [← hz, ← Scheme.Hom.comp_apply]
    simp [j]
  choose s hs hsc hmem using key
  refine TopologicalSpace.secondCountableTopology_of_countable_cover (U := s) hs ?_
  exact Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨_, hmem _ x (hy x)⟩

open TauCeti.AlgebraicGeometry.Scheme in
/-- In an elementary distinguished square a point of `X` outside `U` has exactly one preimage in
`V`: it factors through the reduced complement, over which `p` is an isomorphism. -/
theorem existsUnique_lift_of_distinguishedSquare (Q : ElementaryDistinguishedSquare X)
    (x : Points (R := K) fX) (hx : x ∉ Set.range (map (R := K) Q.j (fX := Q.j ≫ fX) rfl)) :
    ∃! v : Points (R := K) (Q.p ≫ fX), map Q.p rfl v = x := by
  let I := Scheme.IdealSheafData.vanishingIdeal Q.j.opensRange.compl
  have hr : Set.range x.val ⊆ (Q.j.opensRange.compl : Set X) := by
    rintro _ ⟨t, rfl⟩ ht
    refine hx ((mem_range_map_iff_closedPoint Q.j rfl x).2 ?_)
    rwa [Subsingleton.elim (IsLocalRing.closedPoint K) t]
  have hker : I.subschemeι.ker ≤ x.val.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset _ hr
  let z := IsClosedImmersion.lift I.subschemeι x.val hker
  have hz : z ≫ I.subschemeι = x.val := IsClosedImmersion.lift_fac _ _ _
  have : IsIso (pullback.snd Q.p I.subschemeι) := Q.isIso_pullback_snd
  refine ⟨⟨z ≫ inv (pullback.snd Q.p I.subschemeι) ≫ pullback.fst Q.p I.subschemeι, ?_⟩,
    Subtype.ext ?_, fun v hv ↦ Subtype.ext ?_⟩
  · simp only [Category.assoc]
    rw [pullback.condition_assoc, IsIso.inv_hom_id_assoc, reassoc_of% hz, x.property]
  · simp only [map_val, Category.assoc]
    rw [pullback.condition, IsIso.inv_hom_id_assoc, hz]
  · have hv' : v.val ≫ Q.p = z ≫ I.subschemeι := (congrArg Subtype.val hv).trans hz.symm
    have : pullback.lift v.val z hv' = z ≫ inv (pullback.snd Q.p I.subschemeι) := by
      rw [← cancel_mono (pullback.snd Q.p I.subschemeι)]
      simp
    change v.val = z ≫ inv (pullback.snd Q.p I.subschemeι) ≫ pullback.fst Q.p I.subschemeι
    rw [← Category.assoc, ← this, pullback.lift_fst]

open TauCeti.AlgebraicGeometry.Scheme in
/-- **Nisnevich descent on points, the geometric statement**: for an elementary distinguished square
over a separated scheme `X` of finite type over a locally compact field `K` such as `ℝ` or `ℂ`, with
`V` separated, the projection of the double mapping cylinder of `U(K) ⟵ W(K) ⟶ V(K)` to `X(K)` is a
homotopy equivalence. `U(K)` is taken as an open subset of `X(K)`, and `W(K)` as its preimage in
`V(K)`. -/
theorem exists_homotopyEquiv_points [CompleteSpace K] [LocallyCompactSpace K]
    [SecondCountableTopology K] [CompactSpace X] [X.IsSeparated] [LocallyOfFiniteType fX]
    (Q : ElementaryDistinguishedSquare X) [Q.V.IsSeparated] :
    ∃ e : ContinuousMap.HomotopyEquiv
        (DoubleCyl (Set.range (map (R := K) Q.j (fX := Q.j ≫ fX) rfl))
          (map (R := K) Q.p (fX := Q.p ≫ fX) rfl))
        (Points (R := K) fX),
      e.toFun = ⟨DoubleCyl.proj, DoubleCyl.continuous_proj (continuous_map _ _)⟩ := by
  have : SecondCountableTopology (Points (R := K) fX) := secondCountableTopology_points
  have : T2Space (Points (R := K) fX) := t2Space_of_isSeparated _
  have : T2Space (Points (R := K) (Q.p ≫ fX)) := t2Space_of_isSeparated _
  have : LocallyCompactSpace (Points (R := K) fX) := locallyCompactSpace_of_locallyOfFiniteType _
  have : SigmaCompactSpace (Points (R := K) fX) :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  exact DoubleCyl.exists_homotopyEquiv
    (isOpenEmbedding_of_isOpenImmersion (R := K) Q.j rfl).isOpen_range
    (isLocalHomeomorph_map_of_etale Q.p rfl)
    fun x hx ↦ existsUnique_lift_of_distinguishedSquare Q x hx

/-- `exists_homotopyEquiv_points` for the distinguished squares of the motivic site. -/
theorem SmFtSite.DistSquare.exists_homotopyEquiv_points [CompleteSpace K] [LocallyCompactSpace K]
    [SecondCountableTopology K] (D : SmFtSite.DistSquare (Spec (.of k))) :
    ∃ e : ContinuousMap.HomotopyEquiv
        (DoubleCyl (Set.range (map (R := K) D.Q.j (fX := D.Q.j ≫ D.X.obj.hom) rfl))
          (map (R := K) D.Q.p (fX := D.Q.p ≫ D.X.obj.hom) rfl))
        (Points (R := K) D.X.obj.hom),
      e.toFun = ⟨DoubleCyl.proj, DoubleCyl.continuous_proj (continuous_map _ _)⟩ :=
  have : Smooth D.X.obj.hom := D.X.obj.prop
  have : LocallyOfFiniteType D.X.obj.hom := inferInstance
  @AtlasOfSpheres.exists_homotopyEquiv_points k K _ _ _ D.X.obj.left D.X.obj.hom _
    _ _ D.X.property.1
    D.X.property.2 this D.Q D.isSeparated_V

end AtlasOfSpheres

end
