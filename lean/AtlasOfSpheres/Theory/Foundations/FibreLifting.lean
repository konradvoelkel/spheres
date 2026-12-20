import AtlasOfSpheres.Theory.Foundations.ConnectedMapHomology
import AtlasOfSpheres.ForTauCeti.Topology.Homotopy.SerreFibration.FiberSequence

/-!
# Lifting a class with zero Hurewicz image

Let `f : X → Y` be `(m + 2)`-connected and `Y` simply connected. A map `g : Sᵐ⁺³ → Y` which is zero
on `Hₘ₊₃` lifts to `X` up to homotopy
(`AtlasOfSpheres.Freudenthal.exists_map_eq_of_homology_eq_zero`): `π_{m+3}` is the first degree in
which `f` need not be onto, and there the homology of `Y` decides.

The proof replaces `f` by a fibration `p` (the case of a Serre fibration is
`AtlasOfSpheres.Freudenthal.exists_map_eq_of_homology_eq_zero_of_serreFibration`) and pulls it
back along `g`. The fibre has no homology in
degrees `1, …, m + 1`, so `H_k(E, p⁻¹(b)) → H_k(B, b)` is an isomorphism for `k ≤ m + 3`
(`AtlasOfSpheres.FibreHomology.isIso_relMap`), and `H_{m+2}` of the fibre injects into `H_{m+2}` of
the pullback (`AtlasOfSpheres.FibreHomology.mono_fibre_pullback`). By Hurewicz the same holds for
`π_{m+2}`, hence the class of the sphere comes from the total space of the pullback
(`TauCeti.IsFiberSequence.surjective_map_proj_of_injective_map_incl`).
-/

noncomputable section

universe u

open CategoryTheory Limits Set Topology.RelCWComplex Metric AlgebraicTopology TauCeti TauCeti.TopCat
open scoped Topology Topology.Homotopy ContinuousMap

namespace AtlasOfSpheres.FibreHomology

section Over

variable {R : Type u} [Ring R] {E B E' B' : TopCat.{u}} {p : E ⟶ B} {p' : E' ⟶ B'} {G : E' ⟶ E}
  {g : B' ⟶ B}

/-- The map of pairs `(E', p'⁻¹(w)) ⟶ (E, p⁻¹(g w))` over `g`. -/
def pairOver (h : G ≫ p = p' ≫ g) (w : B') :
    TopPair.ofInclusion (X := E') (preimage_mono (f := p') (subset_univ {w})) ⟶
      TopPair.ofInclusion (X := E) (preimage_mono (f := p) (subset_univ {g w})) :=
  TopPair.ofHom (G.preimageMapOver h (mapsTo_univ _ _))
    (G.preimageMapOver h (by rintro _ rfl; rfl)) (by ext x; rfl)

/-- `pairOver` is natural for `relMap`: the square from `(E', p'⁻¹(w))` to `(B, {g w})` through
`(E, p⁻¹(g w))` and through `(B', {w})` commutes in homology. -/
lemma pairOver_comp (h : G ≫ p = p' ≫ g) (w : B') (k : ℕ) :
    TopPair.singularHomologyMap (pairOver h w) (ModuleCat.of R R) k ≫
        relMap p R (subset_univ {g w}) k =
      relMap p' R (subset_univ {w}) k ≫
        TopPair.singularHomologyMap (pairOver (p := 𝟙 B) (p' := 𝟙 B') (G := g) (g := g) rfl w)
          (ModuleCat.of R R) k := by
  rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp]
  refine congrArg (fun f ↦ TopPair.singularHomologyMap f (ModuleCat.of R R) k)
    (TopPair.hom_ext_of_fst _ ?_)
  ext x
  exact Subtype.ext (ConcreteCategory.congr_hom h x.val)

/-- The part over the point. -/
lemma pairOver_fst (h : G ≫ p = p' ≫ g) (w : B') : TopPair.Hom.fst (pairOver h w) =
    (preimageUnivIso p').hom ≫ G ≫ (preimageUnivIso p).inv := by
  ext x; rfl

/-- On the total spaces, `pairOver` is `G`, up to the preimages of the whole base. -/
lemma map_pairOver_fst (h : G ≫ p = p' ≫ g) (w : B') (k : ℕ) :
    (H R k).map (X := TopCat.of (p' ⁻¹' univ)) (Y := TopCat.of (p ⁻¹' univ))
        (TopPair.Hom.fst (pairOver h w)) =
      (H R k).map (preimageUnivIso p').hom ≫ (H R k).map G ≫
        (H R k).map (preimageUnivIso p).inv := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (pairOver_fst h w)

/-- The five lemma: if `G` and `g` are isomorphisms on homology and the fibres over `w` and `g w`
correspond, so are the pairs. -/
theorem isIso_pairOver (h : G ≫ p = p' ≫ g) (w : B') (hG : ∀ k, IsIso ((H R k).map G))
    (hF : IsIso (G.preimageMapOver h (T := {w}) (U := {g w}) (by rintro _ rfl; rfl))) (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (pairOver h w) (ModuleCat.of R R) k) := by
  have h₁ (j : ℕ) : IsIso ((H R j).map (X := TopCat.of (p' ⁻¹' univ)) (Y := TopCat.of (p ⁻¹' univ))
      (TopPair.Hom.fst (pairOver h w))) := by
    rw [map_pairOver_fst]; infer_instance
  have h₂ (j : ℕ) : IsIso ((H R j).map (TopPair.Hom.snd (pairOver h w))) :=
    @Functor.map_isIso _ _ _ _ _ _ (H R j) _ hF
  exact TopPair.isIso_singularHomologyMap_of_isIso _ _ k (h₁ k) (h₂ k) (fun m _ ↦ h₁ m)
    fun m _ ↦ h₂ m

/-- Over identities, the map of the fibres of a point is an isomorphism (both are points). -/
lemma isIso_preimageMapOver_id (g : B' ⟶ B) (w : B') :
    IsIso (g.preimageMapOver (p := 𝟙 B) (p' := 𝟙 B') (s := g) rfl (T := {w}) (U := {g w})
      (by rintro _ rfl; rfl)) := by
  have hu : Unique ((𝟙 B : B ⟶ B) ⁻¹' {g w}) := ⟨⟨⟨g w, rfl⟩⟩, fun x ↦ Subtype.ext x.property⟩
  have hu' : Unique ((𝟙 B' : B' ⟶ B') ⁻¹' {w}) := ⟨⟨⟨w, rfl⟩⟩, fun x ↦ Subtype.ext x.property⟩
  refine (congrArg IsIso ?_).mp (TopCat.isoOfHomeo (Homeomorph.homeomorphOfUnique
    ((𝟙 B' : B' ⟶ B') ⁻¹' {w}) ((𝟙 B : B ⟶ B) ⁻¹' {g w}))).isIso_hom
  ext x
  exact congrArg Subtype.val (Subsingleton.elim (α := (𝟙 B : B ⟶ B) ⁻¹' {g w}) _ _)

/-- The map of fibres from a pullback is an isomorphism. -/
lemma isIso_preimageMapOver_pullback (p : E ⟶ B) (g : B' ⟶ B) (w : B') :
    IsIso ((TopCat.pullbackSnd g p).preimageMapOver (p := p) (p' := TopCat.pullbackFst g p) (s := g)
      (TopCat.pullbackCone g p).condition.symm (T := {w}) (U := {g w}) (by rintro _ rfl; rfl)) :=
  (p.fiberPullbackFstIso g w).isIso_hom

end Over

/-- **The relative Serre theorem in low degrees**: over a simply connected base, with
path-connected fibres without homology in the degrees `1, …, m - 1`, the map
`Hₖ(E, p⁻¹(b)) ⟶ Hₖ(B, b)` is an isomorphism for `k ≤ m + 1`. -/
theorem isIso_relMap {R : Type u} [Ring R] {E B : TopCat.{u}} {p : E ⟶ B} [SimplyConnectedSpace B]
    (hp : serreFibrations p)
    (hc : ∀ b, PathConnectedSpace (p ⁻¹' {b})) {m : ℕ} (hm : m ≠ 0)
    (hz : ∀ b, ∀ q, q ≠ 0 → q < m → IsZero ((H R q).obj (TopCat.of (p ⁻¹' {b}))))
    (b : B) {k : ℕ} (hk : k ≤ m + 1) : IsIso (relMap p R (subset_univ {b}) k) := by
  let Z : TopCat.{u} := TopCat.of PUnit.{u + 1}
  let f : Z ⟶ B := TopCat.ofHom (ContinuousMap.const _ b)
  let z : Z := PUnit.unit
  have hf : Function.Surjective (HomotopyGroup.map (N := Fin 1) (x := z) f.hom rfl) := by
    have : Subsingleton (HomotopyGroup (Fin 1) B (f z)) :=
      HomotopyGroup.pi1EquivFundamentalGroup.subsingleton
    exact Function.surjective_to_subsingleton _
  let g := HighCW.map f z
  have hg : g.hom.IsWeakHomotopyEquivalence := HighCW.map_isWeakHomotopyEquivalence f z hf
  let w := HighCW.incl f z z
  have hgw : g w = b := ConcreteCategory.congr_hom (HighCW.incl_comp_map f z) z
  let c := HighCW.relativeCWComplex f z
  let _ := c.toRelCWComplex
  let p' := TopCat.pullbackFst g p
  have hfib (x : HighCW.space f z) : TopCat.of (p' ⁻¹' {x}) ≅ TopCat.of (p ⁻¹' {g x}) :=
    p.fiberPullbackFstIso g x
  have hsq : TopCat.pullbackSnd g p ≫ p = p' ≫ g := (TopCat.pullbackCone g p).condition.symm
  have i₁ (k : ℕ) : IsIso ((H R k).map g) := hg.isIso_singularHomologyMap _ k
  have i₂ (k : ℕ) : IsIso ((H R k).map (TopCat.pullbackSnd g p)) :=
    (isWeakHomotopyEquivalence_pullbackSnd hp hg).isIso_singularHomologyMap _ k
  have hcell : ∀ k < 2, IsEmpty (cell (univ : Set (HighCW.space f z)) k) := fun k hk ↦
    (c.toRelCWComplexCellEquiv k).isEmpty_congr.2 (HighCW.isEmpty_attachCells f z k hk)
  have hD : range (HighCW.incl f z) = {w} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; rfl
    · rintro rfl; exact ⟨z, rfl⟩
  have key := isIso_complex (R := R) (C := (univ : Set (HighCW.space f z)))
    (mem_serreFibrations_pullbackFst hp g) (fun x ↦ by
      have := hc (g x)
      exact (TopCat.homeoOfIso (hfib x)).symm.surjective.pathConnectedSpace
        (TopCat.homeoOfIso (hfib x)).symm.continuous)
    (fun x q h0 hq ↦ (hz (g x) q h0 hq).of_iso ((H R q).mapIso (hfib x))) hm hk
  have aux : ∀ (s t : Set (HighCW.space f z)) (hst : s ⊆ t), s = {w} → t = univ →
      IsIso (relMap p' R hst k) → IsIso (relMap p' R (subset_univ {w}) k) := by
    rintro _ _ _ rfl rfl h; exact h
  have i₃ := aux _ _ _ ((skeletonLT_eq_base_of_isEmpty_cell
    (univ : Set (HighCW.space f z)) 2 hcell).trans hD) (by simp) key
  have i₄ := isIso_pairOver (R := R) hsq w i₂ (isIso_preimageMapOver_pullback p g w) k
  have i₅ := isIso_pairOver (R := R) (p := 𝟙 B) (p' := 𝟙 _) (G := g) (g := g) rfl w i₁
    (isIso_preimageMapOver_id g w) k
  have : IsIso (relMap p R (subset_univ {g w}) k) := by
    have h := pairOver_comp (R := R) hsq w k
    rw [← IsIso.eq_inv_comp] at h
    rw [h]; infer_instance
  exact hgw ▸ this

/-- If a map `g : S ⟶ B` is zero on `Hₘ₊₁` and `Hₘ₊₁(E, p⁻¹(g s)) ⟶ Hₘ₊₁(B, g s)` is injective, then
the fibre of the base change of `p` along `g` injects on `Hₘ`. -/
theorem mono_fibre_pullback {R : Type u} [Ring R] {E B S : TopCat.{u}} (p : E ⟶ B) (g : S ⟶ B)
    (s : S) {m : ℕ} (hm : m ≠ 0) (h : Mono (relMap p R (subset_univ {g s}) (m + 1)))
    (hg : (H R (m + 1)).map g = 0) :
    Mono ((H R m).map ((TopCat.pullbackFst g p).fiberι s)) := by
  let p' := TopCat.pullbackFst g p
  have hsq : TopCat.pullbackSnd g p ≫ p = p' ≫ g := (TopCat.pullbackCone g p).condition.symm
  let P := TopPair.ofInclusion (X := TopCat.of { x : S × E // g x.1 = p x.2 })
    (preimage_mono (f := p') (subset_univ {s}))
  let Q := TopPair.ofInclusion (X := S) (preimage_mono (f := 𝟙 S) (subset_univ {s}))
  let q := pairOver (p := 𝟙 B) (p' := 𝟙 S) (G := g) (g := g) rfl s
  -- the map `Hₘ₊₁(S, s) ⟶ Hₘ₊₁(B, g s)` is zero
  have hq : TopPair.singularHomologyMap q (ModuleCat.of R R) (m + 1) = 0 := by
    have hu : Unique ((𝟙 S : S ⟶ S) ⁻¹' {s}) := ⟨⟨⟨s, rfl⟩⟩, fun x ↦ Subtype.ext x.property⟩
    have hz : IsZero ((H R m).obj (TopCat.of ((𝟙 S : S ⟶ S) ⁻¹' {s}))) :=
      isZero_singularHomologyFunctor_of_contractibleSpace _ (TopCat.of ((𝟙 S : S ⟶ S) ⁻¹' {s})) hm
    have hepi : Epi (Q.singularHomologyπ (ModuleCat.of R R) (m + 1)) :=
      (Q.singularHomology_exact_relative (ModuleCat.of R R) (m + 1) m).epi_f (hz.eq_of_tgt _ _)
    rw [← cancel_epi (Q.singularHomologyπ (ModuleCat.of R R) (m + 1)),
      ← TopPair.singularHomologyπ_naturality, comp_zero]
    have h0 : (H R (m + 1)).map (X := TopCat.of ((𝟙 S : S ⟶ S) ⁻¹' univ))
        (Y := TopCat.of ((𝟙 B : B ⟶ B) ⁻¹' univ)) (TopPair.Hom.fst q) = 0 := by
      refine (map_pairOver_fst (R := R) (p := 𝟙 B) (p' := 𝟙 S) (G := g) (g := g) rfl s
        (m + 1)).trans ?_
      rw [hg, zero_comp, comp_zero]
    exact (congrArg (· ≫ _) h0).trans zero_comp
  have hG : TopPair.singularHomologyMap (pairOver hsq s) (ModuleCat.of R R) (m + 1) = 0 := by
    rw [← cancel_mono (relMap p R (subset_univ {g s}) (m + 1)), pairOver_comp, hq, comp_zero,
      zero_comp]
  have hδ : P.singularHomologyδ (ModuleCat.of R R) (m + 1) m = 0 := by
    have hi : IsIso ((H R m).map (TopPair.Hom.snd (pairOver hsq s))) :=
      @Functor.map_isIso _ _ _ _ _ _ (H R m) _ (isIso_preimageMapOver_pullback p g s)
    have hn := TopPair.singularHomologyδ_naturality (ModuleCat.of R R) (pairOver hsq s) (m + 1) m
    rw [hG, zero_comp] at hn
    exact (cancel_mono ((H R m).map (TopPair.Hom.snd (pairOver hsq s)))).1
      (hn.trans zero_comp.symm)
  have hP : Mono ((H R m).map (X := TopCat.of (p' ⁻¹' {s})) (Y := TopCat.of (p' ⁻¹' univ)) P.map) :=
    (P.singularHomology_exact_subspace (ModuleCat.of R R) (m + 1) m).mono_g hδ
  have hfac : (H R m).map (p'.fiberι s) = (H R m).map (X := TopCat.of (p' ⁻¹' {s}))
      (Y := TopCat.of (p' ⁻¹' univ)) P.map ≫ (H R m).map (preimageUnivIso p').hom := by
    refine Eq.trans (congrArg _ ?_) ((H R m).map_comp (X := TopCat.of (p' ⁻¹' {s}))
      (Y := TopCat.of (p' ⁻¹' univ)) P.map (preimageUnivIso p').hom)
    ext x <;> rfl
  rw [hfac]
  infer_instance

end AtlasOfSpheres.FibreHomology

namespace AtlasOfSpheres.Freudenthal

open FibreHomology

/-- The fibres of a base change are those of the map: if every fibre of `p` is nonempty with
vanishing homotopy below degree `n`, so is every fibre of the pullback of `p` along `g`. -/
lemma subsingleton_fiber_pullbackFst {E B S : TopCat.{0}} (p : E ⟶ B) (g : S ⟶ B) {n : ℕ}
    (hF : ∀ b, Nonempty (p.fiber b) ∧
      ∀ (e : p.fiber b) k, k < n → Subsingleton (π_ k (p.fiber b) e))
    (t : S) : Nonempty ((TopCat.pullbackFst g p).fiber t) ∧
      ∀ (e : (TopCat.pullbackFst g p).fiber t) k, k < n →
        Subsingleton (π_ k ((TopCat.pullbackFst g p).fiber t) e) := by
  let φ := TopCat.homeoOfIso (p.fiberPullbackFstIso g t)
  obtain ⟨⟨e₀⟩, h⟩ := hF (g t)
  refine ⟨⟨φ.symm e₀⟩, fun e k hk ↦ ?_⟩
  have := h (φ e) k hk
  exact (HomotopyGroup.homeomorphEquivOfEq (N := Fin k) φ (rfl : φ e = _)).subsingleton

/-- A map from an `(m + 1)`-connected space that is injective on `Hₘ₊₂(-; ℤ)` is injective on
`πₘ₊₂`, by the Hurewicz theorem. -/
lemma injective_map_of_mono_hurewicz {F E : TopCat.{0}} (i : F ⟶ E) {m : ℕ} {e : F} {e' : E}
    (he : i e = e') (hF : ∀ k < m + 2, Subsingleton (π_ k F e))
    (hmono : Mono ((H ℤ (m + 2)).map i)) :
    Function.Injective (HomotopyGroup.map (N := Fin (m + 2)) i.hom he) := fun a b hab ↦ by
  refine (HomotopyGroup.bijective_hurewicz hF).1 ?_
  refine (ModuleCat.mono_iff_injective _).1 hmono ?_
  have h := congrArg (fun a ↦ (HomotopyGroup.hurewicz (ModuleCat.of ℤ ℤ) (m + 1) a).hom 1) hab
  simp only [HomotopyGroup.hurewicz_map] at h
  exact h

/-- **The case of a Serre fibration.** Let `q : E → Y` be an `(m + 2)`-connected Serre fibration,
`Y` simply connected. A map `g : Sᵐ⁺³ → Y` that is zero on `Hₘ₊₃` lifts to `E` up to homotopy.
Pull `q` back along `g`: the fibre of the base change is `(m + 1)`-connected and, as `g` is zero on
`Hₘ₊₃`, it is injective on `Hₘ₊₂` into the total space (`mono_fibre_pullback`), so by Hurewicz on
`πₘ₊₂`; then the class of the sphere comes from the total space of the base change. -/
theorem exists_map_eq_of_homology_eq_zero_of_serreFibration {E Y : Type} [TopologicalSpace E]
    [TopologicalSpace Y] [SimplyConnectedSpace Y] {q : C(E, Y)}
    (hq : serreFibrations (TopCat.ofHom q)) {m : ℕ} (hconn : q.IsNConnected (m + 2)) {x : E}
    {y : Y} (hxy : q x = y) (g : C(Sphere (m + 3), Y)) (hgy : g (Sphere.pt (m + 3)) = y)
    (hg : (H ℤ (m + 3)).map (TopCat.ofHom g) = 0) :
    ∃ a : HomotopyGroup (Fin (m + 3)) E x,
      HomotopyGroup.map q hxy a = HomotopyGroup.map g hgy (sphereGenLoopClass (m + 3)) := by
  let p : TopCat.of E ⟶ TopCat.of Y := TopCat.ofHom q
  have hF := (isNConnected_iff_of_mem_serreFibrations hq (m + 2)).1 hconn
  have hc (b : Y) : PathConnectedSpace (p ⁻¹' {b}) := by
    obtain ⟨⟨e⟩, h⟩ := hF b
    exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero e).2 (h e 0 (by omega))
  have : SimplyConnectedSpace (TopCat.of Y) := inferInstanceAs (SimplyConnectedSpace Y)
  let S := TopCat.of (Sphere (m + 3))
  let g' : S ⟶ TopCat.of Y := TopCat.ofHom g
  let s : S := Sphere.pt (m + 3)
  have hrel := isIso_relMap (R := ℤ) (m := m + 2) hq hc (by omega)
    (fun b q h0 hq ↦ by
      have := (hF b).1
      exact isZero_homology_of_subsingleton (X := p.fiber b) (fun e k hk ↦ (hF b).2 e k hk) h0 hq)
    (g' s) le_rfl
  have hmono := mono_fibre_pullback (R := ℤ) p g' s (by omega : m + 2 ≠ 0) inferInstance hg
  let p' := TopCat.pullbackFst g' p
  have hp' : serreFibrations p' := mem_serreFibrations_pullbackFst hq g'
  let e : p'.fiber s := ⟨⟨(s, x), hgy.trans hxy.symm⟩, rfl⟩
  -- the fibre of the base change is `(m + 1)`-connected, so it injects on `πₘ₊₂`
  have hinj := injective_map_of_mono_hurewicz (p'.fiberι s) (TopCat.Hom.fiberι_apply p' s e)
    (fun k hk ↦ (subsingleton_fiber_pullbackFst p g' hF s).2 e k hk) hmono
  -- the class of the sphere comes from the total space of the base change: the fibre injects into
  -- it one degree down
  obtain ⟨a', ha'⟩ :=
    TopCat.surjective_map_proj_of_injective_map_fiberι hp' e hinj (sphereGenLoopClass (m + 3))
  have h₂ := congrFun (HomotopyGroup.map_comp_map_of_comp_eq (N := Fin (m + 3))
    (g := p.hom) (f := (TopCat.pullbackSnd g' p).hom) (x := e.val) (z := y)
    (h := g'.hom.comp p'.hom) (congrArg TopCat.Hom.hom (TopCat.pullbackCone g' p).condition.symm)
    hxy rfl hgy) a'
  have h₃ := congrFun (HomotopyGroup.map_comp_map_of_comp_eq (N := Fin (m + 3))
    (g := g'.hom) (f := p'.hom) (x := e.val) (y := s) (z := y) rfl hgy rfl hgy) a'
  exact ⟨HomotopyGroup.map (TopCat.pullbackSnd g' p).hom rfl a',
    h₂.trans (h₃.symm.trans (congrArg _ ha'))⟩

/-- **One step past the edge.** Let `f : X → Y` be `(m + 2)`-connected, `Y` simply connected. A map
`g : Sᵐ⁺³ → Y` that is zero on `Hₘ₊₃` represents a class in the image of `πₘ₊₃(X)`: replace `f` by
the endpoint fibration of its mapping-path space and apply
`exists_map_eq_of_homology_eq_zero_of_serreFibration`. -/
theorem exists_map_eq_of_homology_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace Y] {f : C(X, Y)} {m : ℕ} (hf : f.IsNConnected (m + 2)) {x : X} {y : Y}
    (hxy : f x = y) (g : C(Sphere (m + 3), Y)) (hgy : g (Sphere.pt (m + 3)) = y)
    (hg : (H ℤ (m + 3)).map (TopCat.ofHom g) = 0) :
    ∃ a : HomotopyGroup (Fin (m + 3)) X x,
      HomotopyGroup.map f hxy a = HomotopyGroup.map g hgy (sphereGenLoopClass (m + 3)) := by
  have hcomp : (MappingPathSpace.endpoint f).comp (MappingPathSpace.incl f) = f :=
    MappingPathSpace.endpoint_comp_incl f
  have hpe : MappingPathSpace.endpoint f (MappingPathSpace.incl f x) = y :=
    (DFunLike.congr_fun hcomp x).trans hxy
  obtain ⟨a', ha'⟩ := exists_map_eq_of_homology_eq_zero_of_serreFibration
    (MappingPathSpace.isHurewiczFibration_endpoint.{0} f).mem_serreFibrations
    ((isNConnected_iff_endpoint f _).1 hf) hpe g hgy hg
  obtain ⟨a'', ha''⟩ := ((MappingPathSpace.isWeakHomotopyEquivalence_incl f).map_bijective
    (Fin (m + 3)) x).surjective a'
  have h₁ := congrFun (HomotopyGroup.map_comp_map_of_comp_eq (N := Fin (m + 3)) hcomp
    hpe rfl hxy) a''
  refine ⟨a'', ?_⟩
  rw [← h₁, Function.comp_apply, ha'']
  exact ha'

end AtlasOfSpheres.Freudenthal
