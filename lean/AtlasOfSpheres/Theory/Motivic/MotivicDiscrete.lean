import AtlasOfSpheres.Theory.Simplicial.DiscreteSSet
import AtlasOfSpheres.Theory.Motivic.MotivicFibrantCriterion

/-!
# Discrete presheaves that are motivically fibrant

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A presheaf `W` on the smooth `S`-schemes of finite type whose values are discrete simplicial sets
(a presheaf of sets) is motivically fibrant (`SPsh.IsLocalDiscrete.isMotivicFibrant`) if it has one
point on empty schemes, sends distinguished squares to pullbacks, and is `𝔸¹`-invariant
(`SPsh.IsLocalDiscrete`). The conditions pass from `W` to `W(𝔾ₘ × -)`
(`SPsh.IsLocalDiscrete.gmShift`), because `𝔾ₘ × -` sends distinguished squares to distinguished
squares and the affine line over `U` to the affine line over `𝔾ₘ × U`, up to isomorphism; this is
what the generating maps of `motivicJ` need that are extended along `𝔾ₘ × -`.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed AlgebraicGeometry Simplicial Opposite
  HomotopicalAlgebra SSet SSet.modelCategoryQuillen


noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-! ### `𝔾ₘ × -` on distinguished squares and affine lines -/

section Schemes

variable {X Y : Scheme.{u}} (fX : X ⟶ S) (fY : Y ⟶ S)

/-- `𝔾ₘ × X` is the base change of `𝔾ₘ × Y` along `X ⟶ Y`. -/
lemma isPullback_gmMap (g : X ⟶ Y) (w : g ≫ fY = fX) :
    IsPullback (gmMap fX fY g w) (pullback.snd (gmScheme S).hom fX)
      (pullback.snd (gmScheme S).hom fY) g := by
  refine IsPullback.of_right (h₁₂ := pullback.fst (gmScheme S).hom fY) (h₂₂ := fY)
    (v₁₃ := (gmScheme S).hom) ?_ (gmMap_snd _ _ _ _) (IsPullback.of_hasPullback _ _).flip.flip
  rw [gmMap_fst, w]
  exact IsPullback.of_hasPullback _ _

end Schemes

namespace SmFtSite

/-- An isomorphism of the site from an isomorphism of schemes over `S`. -/
def isoMk {U V : SmFtSite S} (e : U.scheme ≅ V.scheme) (w : e.hom ≫ V.str = U.str) : U ≅ V where
  hom := SmFtSite.homMk e.hom w
  inv := SmFtSite.homMk e.inv ((Iso.inv_comp_eq e).2 w.symm)
  hom_inv_id := SmFtSite.hom_ext e.hom_inv_id
  inv_hom_id := SmFtSite.hom_ext e.inv_hom_id

namespace DistSquare

variable (D : DistSquare S)

/-- The projection `𝔾ₘ × X ⟶ X`. -/
abbrev gmπ : D.X.gmProdObj.scheme ⟶ D.X.scheme := pullback.snd (gmScheme S).hom D.X.str

/-- The distinguished square pulled back along a morphism, before the finiteness conditions. -/
abbrev gmQ : TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare
    D.X.gmProdObj.scheme := D.Q.pullback D.gmπ

/-- `𝔾ₘ × U`, as the pullback of `U` to `𝔾ₘ × X`. -/
lemma isPullback_gm_j : IsPullback (((gmProd S).map D.j).hom.left) ((gmProj S).app D.U).hom.left
    D.gmπ D.Q.j :=
  isPullback_gmMap D.U.str D.X.str D.j.hom.left rfl

/-- `𝔾ₘ × V`, as the pullback of `V` to `𝔾ₘ × X`. -/
lemma isPullback_gm_p : IsPullback (((gmProd S).map D.p).hom.left) ((gmProj S).app D.V).hom.left
    D.gmπ D.Q.p :=
  isPullback_gmMap D.V.str D.X.str D.p.hom.left rfl

/-- `𝔾ₘ × (U ×_X V)` is the intersection of `𝔾ₘ × U` and `𝔾ₘ × V`. -/
lemma isPullback_gm_w : IsPullback (((gmProd S).map D.wu).hom.left)
    (((gmProd S).map D.wv).hom.left) (((gmProd S).map D.j).hom.left)
    (((gmProd S).map D.p).hom.left) := by
  have h₁ : IsPullback (((gmProd S).map D.wv).hom.left) ((gmProj S).app D.W).hom.left
    ((gmProj S).app D.V).hom.left (pullback.snd D.Q.j D.Q.p) :=
    isPullback_gmMap D.W.str D.V.str D.wv.hom.left rfl
  have h₂ := h₁.flip.paste_horiz (IsPullback.of_hasPullback D.Q.j D.Q.p)
  refine IsPullback.of_right ?_ ?_ D.isPullback_gm_j.flip
  · have e₁ : ((gmProd S).map D.wu).hom.left ≫ ((gmProj S).app D.U).hom.left =
        ((gmProj S).app D.W).hom.left ≫ pullback.fst D.Q.j D.Q.p :=
      congrArg (fun f ↦ f.hom.left) ((gmProj S).naturality D.wu)
    have e₂ : ((gmProd S).map D.p).hom.left ≫ D.gmπ =
        ((gmProj S).app D.V).hom.left ≫ D.Q.p := D.isPullback_gm_p.w
    rw [e₁, e₂]
    exact h₂
  · exact congrArg (fun f ↦ f.hom.left) (((gmProd S).map_comp _ _).symm.trans
      ((congrArg (gmProd S).map D.comm).trans ((gmProd S).map_comp _ _)))

/-- The identification of `𝔾ₘ × U` with the open part of the pulled back square. -/
def gmUIso : D.U.gmProdObj.scheme ≅ D.gmQ.U := D.isPullback_gm_j.flip.isoPullback

/-- The identification of `𝔾ₘ × V` with the étale part of the pulled back square. -/
def gmVIso : D.V.gmProdObj.scheme ≅ D.gmQ.V := D.isPullback_gm_p.flip.isoPullback

/-- `gmUIso` identifies the open immersion of the pulled back square with `𝔾ₘ × j`. -/
lemma gmUIso_j : D.gmUIso.hom ≫ D.gmQ.j = ((gmProd S).map D.j).hom.left :=
  D.isPullback_gm_j.flip.isoPullback_hom_snd

/-- `gmVIso` identifies the étale map of the pulled back square with `𝔾ₘ × p`. -/
lemma gmVIso_p : D.gmVIso.hom ≫ D.gmQ.p = ((gmProd S).map D.p).hom.left :=
  D.isPullback_gm_p.flip.isoPullback_hom_snd

/-- `𝔾ₘ × W` is the pullback of `𝔾ₘ × U` and `𝔾ₘ × V` over `𝔾ₘ × X`. -/
lemma isPullback_gm_w' : IsPullback (((gmProd S).map D.wu).hom.left ≫ D.gmUIso.hom)
    (((gmProd S).map D.wv).hom.left ≫ D.gmVIso.hom) D.gmQ.j D.gmQ.p :=
  D.isPullback_gm_w.of_iso (Iso.refl _) D.gmUIso D.gmVIso (Iso.refl _) (by simp) (by simp)
    ((Category.comp_id _).trans D.gmUIso_j.symm)
    ((Category.comp_id _).trans D.gmVIso_p.symm)

/-- The identification of `𝔾ₘ × (U ×_X V)` with the intersection of the pulled back square. -/
def gmWIso : D.W.gmProdObj.scheme ≅ pullback D.gmQ.j D.gmQ.p := D.isPullback_gm_w'.isoPullback

/-- `𝔾ₘ × D`, as a distinguished square over `𝔾ₘ × X`. -/
def gm : DistSquare S :=
  haveI : CompactSpace D.gmQ.U := (Scheme.homeoOfIso D.gmUIso).compactSpace
  haveI : CompactSpace D.gmQ.V := (Scheme.homeoOfIso D.gmVIso).compactSpace
  haveI : CompactSpace (pullback (C := Scheme.{u}) D.gmQ.j D.gmQ.p) :=
    (Scheme.homeoOfIso D.gmWIso).compactSpace
  haveI : D.gmQ.V.IsSeparated := .of_hom D.gmVIso.inv
  { X := D.X.gmProdObj
    Q := D.gmQ }

/-- `𝔾ₘ × U` is the open part of `𝔾ₘ × D`. -/
def gmU : (gmProd S).obj D.U ≅ D.gm.U := isoMk D.gmUIso
  ((reassoc_of% D.gmUIso_j) _ |>.trans (MorphismProperty.Over.w ((gmProd S).map D.j).hom))

/-- `𝔾ₘ × V` is the étale part of `𝔾ₘ × D`. -/
def gmV : (gmProd S).obj D.V ≅ D.gm.V := isoMk D.gmVIso
  ((reassoc_of% D.gmVIso_p) _ |>.trans (MorphismProperty.Over.w ((gmProd S).map D.p).hom))

/-- `gmWIso`, followed by the second projection, is `𝔾ₘ × (W ⟶ V)`. -/
lemma gmWIso_snd : D.gmWIso.hom ≫ pullback.snd D.gmQ.j D.gmQ.p =
    ((gmProd S).map D.wv).hom.left ≫ D.gmVIso.hom :=
  D.isPullback_gm_w'.isoPullback_hom_snd

/-- `gmWIso` lies over the base. -/
lemma gmWIso_str : D.gmWIso.hom ≫ pullback.snd D.gmQ.j D.gmQ.p ≫ D.gmQ.p ≫ D.X.gmProdObj.str =
    D.W.gmProdObj.str := by
  have h₁ : D.gmVIso.hom ≫ D.gmQ.p ≫ D.X.gmProdObj.str = D.V.gmProdObj.str :=
    (reassoc_of% D.gmVIso_p) _ |>.trans (MorphismProperty.Over.w ((gmProd S).map D.p).hom)
  have h₂ : ((gmProd S).map D.wv).hom.left ≫ D.V.gmProdObj.str = D.W.gmProdObj.str :=
    MorphismProperty.Over.w ((gmProd S).map D.wv).hom
  exact ((reassoc_of% D.gmWIso_snd) _).trans ((Category.assoc _ _ _).trans
    ((congrArg (((gmProd S).map D.wv).hom.left ≫ ·) h₁).trans h₂))

/-- `𝔾ₘ × (U ×_X V)` is the intersection of `𝔾ₘ × D`. -/
def gmW : (gmProd S).obj D.W ≅ D.gm.W := isoMk D.gmWIso D.gmWIso_str

/-- The open immersion of `𝔾ₘ × D` is `𝔾ₘ × j`, in the site. -/
lemma gmU_j : D.gmU.hom ≫ D.gm.j = (gmProd S).map D.j := SmFtSite.hom_ext D.gmUIso_j

/-- The étale map of `𝔾ₘ × D` is `𝔾ₘ × p`, in the site. -/
lemma gmV_p : D.gmV.hom ≫ D.gm.p = (gmProd S).map D.p := SmFtSite.hom_ext D.gmVIso_p

/-- The map `W ⟶ U` of `𝔾ₘ × D` is `𝔾ₘ × (W ⟶ U)`, in the site. -/
lemma gmW_wu : D.gmW.hom ≫ D.gm.wu = (gmProd S).map D.wu ≫ D.gmU.hom :=
  SmFtSite.hom_ext D.isPullback_gm_w'.isoPullback_hom_fst

/-- The map `W ⟶ V` of `𝔾ₘ × D` is `𝔾ₘ × (W ⟶ V)`, in the site. -/
lemma gmW_wv : D.gmW.hom ≫ D.gm.wv = (gmProd S).map D.wv ≫ D.gmV.hom :=
  SmFtSite.hom_ext D.gmWIso_snd

end DistSquare

/-- `𝔾ₘ × 𝔸¹_U` is the affine line over `𝔾ₘ × U`. -/
def gmAffineLineIso (U : SmFtSite S) :
    U.affineLine.gmProdObj.scheme ≅ U.gmProdObj.affineLine.scheme :=
  (isPullback_gmMap U.affineLine.str U.str U.affineLineπ.hom.left rfl).isoIsPullback _ _
    (AffineSpace.isPullback_map (n := PUnit.{u + 1}) (pullback.snd (gmScheme S).hom U.str)).flip

/-- `gmAffineLineIso` identifies the projection of the affine line with `𝔾ₘ × π`. -/
lemma gmAffineLineIso_π (U : SmFtSite S) :
    (gmAffineLineIso U).hom ≫ U.gmProdObj.affineLineπ.hom.left =
      ((gmProd S).map U.affineLineπ).hom.left :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

/-- `𝔾ₘ × 𝔸¹_U` is the affine line over `𝔾ₘ × U`, over the base. -/
def gmAffineLine (U : SmFtSite S) :
    (gmProd S).obj U.affineLine ≅ U.gmProdObj.affineLine :=
  isoMk (gmAffineLineIso U) (((reassoc_of% (gmAffineLineIso_π U)) _).trans
    (MorphismProperty.Over.w ((gmProd S).map U.affineLineπ).hom))

/-- `gmAffineLine` identifies the projection of the affine line with `𝔾ₘ × π`, in the site. -/
lemma gmAffineLine_π (U : SmFtSite S) :
    (gmAffineLine U).hom ≫ U.gmProdObj.affineLineπ = (gmProd S).map U.affineLineπ :=
  SmFtSite.hom_ext (gmAffineLineIso_π U)

end SmFtSite

namespace SPsh

open SSet.KanComplex

/-- A presheaf with discrete values, one point on empty schemes, descent for distinguished squares,
and `𝔸¹`-invariance. -/
structure IsLocalDiscrete (W : SPsh S) : Prop where
  discrete : ∀ V, IsDiscreteSSet (W.obj V)
  empty : ∀ V : SmFtSite S, IsEmpty V.obj.left → Nonempty (IsTerminal (W.obj (op V)))
  square : ∀ D : SmFtSite.DistSquare S,
    IsPullback (W.map D.j.op) (W.map D.p.op) (W.map D.wu.op) (W.map D.wv.op)
  affineLine : ∀ U : SmFtSite S, IsIso (W.map U.affineLineπ.op)

/-- A pullback square of discrete values is descent in the sense of the criterion: a path in a
discrete simplicial set is constant. -/
def IsLocalDiscrete.squareDescent {W : SPsh S} (h : IsLocalDiscrete W)
    (D : SmFtSite.DistSquare S) : SquareDescent W D where
  M := W.obj (op D.X)
  toU := W.map D.j.op
  toV := W.map D.p.op
  path := W.map (D.wv ≫ D.p).op ≫ toPoints _ ≫ constPath _
  path_one := by
    simp only [Category.assoc, constPath_pre_δ, Category.comp_id]
    rw [← D.comm, op_comp, W.map_comp, Category.assoc]
  path_zero := by
    simp only [Category.assoc, constPath_pre_δ, Category.comp_id]
    rw [op_comp, W.map_comp, Category.assoc]
  lift {T} a b p h₁ h₀ := by
    have := h.discrete (op D.W)
    have e₁ : p = ((a ≫ W.map D.wu.op) ≫ toPoints _) ≫ constPath _ := by
      rw [← h₁, Category.assoc, IsDiscreteSSet.pre_δ_constPath, Category.comp_id]
    have e₀ : p = ((b ≫ W.map D.wv.op) ≫ toPoints _) ≫ constPath _ := by
      rw [← h₀, Category.assoc, IsDiscreteSSet.pre_δ_constPath, Category.comp_id]
    have e : a ≫ W.map D.wu.op = b ≫ W.map D.wv.op := by
      rw [← cancel_mono (toPoints _), ← cancel_mono (constPath _), ← e₁, ← e₀]
    refine ⟨(h.square D).lift a b e, (h.square D).lift_fst _ _ _, (h.square D).lift_snd _ _ _, ?_⟩
    rw [e₀, op_comp, W.map_comp, Category.assoc, (h.square D).lift_snd_assoc]
    simp only [Category.assoc]
  hom_ext hU hV _ := (h.square D).hom_ext hU hV
  φ := 𝟙 _
  φ_toU := Category.id_comp _
  φ_toV := Category.id_comp _
  φ_path := Category.id_comp _
  isWeakHomotopyEquivalence_φ := inferInstance

/-- A local discrete presheaf has the right lifting property against the generating maps. -/
theorem IsLocalDiscrete.rlp_motivicJBase {W : SPsh S} (h : IsLocalDiscrete W) :
    (motivicJBase S).rlp (terminal.from W) := by
  have := h.discrete
  refine rlp_motivicJBase_of_descent W (fun U ↦ inferInstance) ?_ (fun U ↦ ?_)
    fun D ↦ ⟨h.squareDescent D⟩
  · obtain ⟨hT⟩ := h.empty (SmFtSite.empty S) (inferInstanceAs (IsEmpty (∅ : Scheme.{u})))
    have : IsIso (stdSimplex.isTerminalObj₀.from (W.obj (op (SmFtSite.empty S)))) :=
      isIso_of_isTerminal hT stdSimplex.isTerminalObj₀ _
    exact (isWeaklyContractible_iff_isWeakHomotopyEquivalence
      (stdSimplex.isTerminalObj₀.from _)).2 inferInstance
  · have := h.affineLine U
    infer_instance

/-- The conditions pass to `W(𝔾ₘ × -)`. -/
theorem IsLocalDiscrete.gmShift {W : SPsh S} (h : IsLocalDiscrete W) :
    IsLocalDiscrete ((gmShift S).obj W) where
  discrete V := h.discrete _
  empty V _ := h.empty _ (Function.isEmpty (pullback.snd (gmScheme S).hom V.str))
  square D := by
    have e {A B : SmFtSite S} (i : A ≅ B) : W.obj (op B) ≅ W.obj (op A) := W.mapIso i.op
    refine (h.square D.gm).of_iso (Iso.refl _) (W.mapIso D.gmU.op) (W.mapIso D.gmV.op)
      (W.mapIso D.gmW.op) ?_ ?_ ?_ ?_
    · exact (W.map_comp _ _).symm.trans ((congrArg (fun f ↦ W.map f.op) D.gmU_j).trans
        (Category.id_comp _).symm)
    · exact (W.map_comp _ _).symm.trans ((congrArg (fun f ↦ W.map f.op) D.gmV_p).trans
        (Category.id_comp _).symm)
    · exact (W.map_comp _ _).symm.trans ((congrArg (fun f ↦ W.map f.op) D.gmW_wu).trans
        (W.map_comp _ _))
    · exact (W.map_comp _ _).symm.trans ((congrArg (fun f ↦ W.map f.op) D.gmW_wv).trans
        (W.map_comp _ _))
  affineLine U := by
    have := h.affineLine U.gmProdObj
    have e : ((SPsh.gmShift S).obj W).map U.affineLineπ.op =
        W.map U.gmProdObj.affineLineπ.op ≫ W.map (SmFtSite.gmAffineLine U).hom.op :=
      (congrArg (fun f : (SmFtSite.gmProd S).obj U.affineLine ⟶ U.gmProdObj ↦ W.map f.op)
        (SmFtSite.gmAffineLine_π U)).symm.trans (W.map_comp _ _)
    have : IsIso (W.map (SmFtSite.gmAffineLine U).hom.op) := inferInstance
    rw [e]
    exact IsIso.comp_isIso' ‹_› this

/-- A local discrete presheaf lifts against the generating maps extended along `𝔾ₘ × -`. -/
theorem IsLocalDiscrete.rlp_genGm (i : SmallGenIndex S) (k : ℕ) :
    ∀ {W : SPsh S}, IsLocalDiscrete W → HasLiftingProperty (genGm i k).hom (terminal.from W) := by
  induction k with
  | zero => exact fun h ↦ h.rlp_motivicJBase _ (MorphismProperty.ofHoms.mk i)
  | succ k ih =>
    intro W h
    refine ((gmAdjunction S).hasLiftingProperty_iff _ _).2 ?_
    have hT : IsTerminal ((SPsh.gmShift S).obj (⊤_ SPsh S)) :=
      terminalIsTerminal.isTerminalObj _ _
    have := ih h.gmShift
    have e : (SPsh.gmShift S).map (terminal.from W) =
        terminal.from _ ≫ (terminalIsTerminal.uniqueUpToIso hT).hom := hT.hom_ext _ _
    rw [e]
    infer_instance

/-- **A local discrete presheaf is motivically fibrant.** -/
theorem IsLocalDiscrete.isMotivicFibrant {W : SPsh S} (h : IsLocalDiscrete W) :
    IsMotivicFibrant W := by
  rintro _ _ _ ⟨i, k⟩
  exact IsLocalDiscrete.rlp_genGm i k h

end SPsh

end AtlasOfSpheres
