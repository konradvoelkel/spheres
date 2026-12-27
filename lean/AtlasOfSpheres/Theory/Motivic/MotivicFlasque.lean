import AtlasOfSpheres.Theory.Motivic.MotivicDiscrete
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Pullback

/-!
# Flasque simplicial presheaves are motivically fibrant

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A simplicial presheaf `W` on the smooth `S`-schemes of finite type is _flasque_ here
(`SPsh.IsFlasque`) if its values are Kan complexes, contractible on the empty scheme, and for every
elementary distinguished square

* `W(X)` is the pullback of `W(U) ⟶ W(U ×_X V) ⟵ W(V)`, and
* the restriction `W(V) ⟶ W(U ×_X V)` is a Kan fibration.

If moreover `W(U) ⟶ W(U × 𝔸¹)` is a weak homotopy equivalence for every `U`, then `W` is motivically
fibrant (`SPsh.IsFlasque.isMotivicFibrant`). The pullback along a fibration is a homotopy pullback,
so this is the criterion `SPsh.rlp_motivicJBase_of_descent` with strict pullbacks in place of an
object with the universal property of the homotopy pullback. The discrete presheaves of
`MotivicDiscrete.lean` are the special case of discrete values.

## Main results

* `SPsh.isWeakHomotopyEquivalence_map_hoPushoutπ`: descent for a square with the two properties.
* `SPsh.IsFlasque.isMotivicFibrant`.

## Generality

Every base scheme `S`.

## References

None was read for this file; the argument is right properness of simplicial sets (TauCeti).
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed AlgebraicGeometry Simplicial Opposite
  HomotopicalAlgebra SSet SSet.modelCategoryQuillen


noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

namespace SPsh

open SSet.KanComplex

variable {W : SPsh S}

/-- Restriction of maps to an end of the cylinder is a weak equivalence. -/
lemma isWeakHomotopyEquivalence_map_cylι (A : SPsh S) [KanComplex ((maps W).obj (op A))] :
    IsWeakHomotopyEquivalence ((maps W).map (cylι A 1).op) := by
  have h : IsWeakHomotopyEquivalence
      ((pre (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app ((maps W).obj (op A))) :=
    isWeakHomotopyEquivalence_of_rlp_monomorphisms rlp_monomorphisms_pre_δ_one
  have h' : IsWeakHomotopyEquivalence ((maps W).map (cylι A 1).op ≫ toPoints _) := by
    rw [map_cylι_toPoints]
    infer_instance
  exact .of_postcomp _ (toPoints _)

/-- Restriction of maps along the projection of the mapping cylinder is a weak equivalence. -/
lemma isWeakHomotopyEquivalence_map_mapCylπ {A B : SPsh S} (s : A ⟶ B)
    [KanComplex ((maps W).obj (op A))] [KanComplex ((maps W).obj (op B))] :
    IsWeakHomotopyEquivalence ((maps W).map (mapCylπ s).op) := by
  have hr : (MorphismProperty.monomorphisms SSet.{u}).rlp ((maps W).map (cylι A 1).op) := by
    have h := (MorphismProperty.monomorphisms SSet.{u}).rlp.comp_mem _ _
      ((MorphismProperty.monomorphisms SSet.{u}).rlp.comp_mem _ _
        (MorphismProperty.of_isIso _ (cylIso W A).hom) rlp_monomorphisms_pre_δ_one)
      (MorphismProperty.of_isIso _ (inv (toPoints ((maps W).obj (op A)))))
    rwa [← map_cylι_toPoints, Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h
  have h₁ : IsWeakHomotopyEquivalence ((maps W).map (mapCylInr s).op) :=
    isWeakHomotopyEquivalence_of_rlp_monomorphisms
      ((MorphismProperty.monomorphisms SSet.{u}).rlp.of_isPullback (isPullback_mapCyl s) hr)
  have h₂ : IsWeakHomotopyEquivalence
      ((maps W).map (mapCylπ s).op ≫ (maps W).map (mapCylInr s).op) := by
    rw [map_comp_of_eq _ _ _ (mapCylInr_π s), op_id, CategoryTheory.Functor.map_id]
    infer_instance
  exact .of_postcomp _ ((maps W).map (mapCylInr s).op)

/-- *Descent for a distinguished square* whose values are a pullback along a Kan fibration. -/
theorem isWeakHomotopyEquivalence_map_hoPushoutπ (hW : ∀ U : SmFtSite S, KanComplex (W.obj (op U)))
    (D : SmFtSite.DistSquare S)
    (sq : IsPullback (W.map D.j.op) (W.map D.p.op) (W.map D.wu.op) (W.map D.wv.op))
    (hf : Fibration (W.map D.wv.op)) :
    IsWeakHomotopyEquivalence ((maps W).map (hoPushoutπ D).op) := by
  have hR := kanComplex_maps_rep hW
  have := hR D.U
  have := hR D.V
  have := hR D.W
  have sq' : IsPullback ((maps W).map ((rep S).map D.j).op) ((maps W).map ((rep S).map D.p).op)
      ((maps W).map ((rep S).map D.wu).op) ((maps W).map ((rep S).map D.wv).op) :=
    sq.of_iso (repIso W D.X).symm (repIso W D.U).symm (repIso W D.V).symm (repIso W D.W).symm
      (by simp [Iso.eq_inv_comp, ← map_repIso_hom_assoc])
      (by simp [Iso.eq_inv_comp, ← map_repIso_hom_assoc])
      (by simp [Iso.eq_inv_comp, ← map_repIso_hom_assoc])
      (by simp [Iso.eq_inv_comp, ← map_repIso_hom_assoc])
  have hfib : Fibration ((maps W).map ((rep S).map D.wv).op) := by
    have e : (maps W).map ((rep S).map D.wv).op =
        (repIso W D.V).hom ≫ W.map D.wv.op ≫ (repIso W D.W).inv := by
      rw [← map_repIso_hom_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [e]
    infer_instance
  have := isWeakHomotopyEquivalence_map_mapCylπ (W := W) ((rep S).map D.wu)
  refine isWeakHomotopyEquivalence_of_isPullback_of_isPullback sq'.flip
    (isPullback_hoPushout D).flip (e := 𝟙 _) (x := 𝟙 _)
    (y := (maps W).map (mapCylπ ((rep S).map D.wu)).op) ?_ ?_ ?_ ?_
  · rw [Category.id_comp, Category.comp_id]
  · rw [map_comp_of_eq _ _ _ (mapCylι_π _), Category.comp_id]
  · rw [map_comp_of_eq _ _ _ (hoInr_π D), Category.comp_id]
  · rw [map_comp_of_eq _ _ _ (hoInl_π D), map_comp_of_eq _ _ _ rfl]

/-- *Flasque and `𝔸¹`-invariant simplicial presheaves*: Kan complexes as values, contractible on
the empty scheme, strict pullbacks along Kan fibrations for distinguished squares, and weak
equivalences for the projections of affine lines. -/
structure IsFlasque (W : SPsh S) : Prop where
  kan : ∀ V : SmFtSite S, KanComplex (W.obj (op V))
  empty : ∀ V : SmFtSite S, IsEmpty V.obj.left → IsWeaklyContractible (W.obj (op V))
  square : ∀ D : SmFtSite.DistSquare S,
    IsPullback (W.map D.j.op) (W.map D.p.op) (W.map D.wu.op) (W.map D.wv.op)
  fibration : ∀ D : SmFtSite.DistSquare S, Fibration (W.map D.wv.op)
  affineLine : ∀ U : SmFtSite S, IsWeakHomotopyEquivalence (W.map U.affineLineπ.op)

/-- The descent datum of a flasque presheaf for a distinguished square: the maps out of the homotopy
pushout. -/
def IsFlasque.squareDescent (h : IsFlasque W) (D : SmFtSite.DistSquare S) : SquareDescent W D where
  M := (maps W).obj (op (hoPushout D))
  toU := hoU W D
  toV := hoV W D
  path := hoPath W D
  path_one := hoPath_one
  path_zero := hoPath_zero
  lift a b p h₁ h₀ := ho_lift a b p h₁ h₀
  hom_ext hU hV hP := ho_hom_ext hU hV hP
  φ := (repIso W D.X).inv ≫ (maps W).map (hoPushoutπ D).op
  φ_toU := by rw [Category.assoc, map_hoPushoutπ_hoU, Iso.inv_hom_id_assoc]
  φ_toV := by rw [Category.assoc, map_hoPushoutπ_hoV, Iso.inv_hom_id_assoc]
  φ_path := by rw [Category.assoc, map_hoPushoutπ_hoPath, Iso.inv_hom_id_assoc]
  isWeakHomotopyEquivalence_φ := by
    have := isWeakHomotopyEquivalence_map_hoPushoutπ h.kan D (h.square D) (h.fibration D)
    infer_instance

/-- A flasque presheaf has the right lifting property against the generating maps. -/
theorem IsFlasque.rlp_motivicJBase (h : IsFlasque W) :
    (motivicJBase S).rlp (terminal.from W) :=
  rlp_motivicJBase_of_descent W h.kan
    (h.empty (SmFtSite.empty S) (inferInstanceAs (IsEmpty (∅ : Scheme.{u})))) h.affineLine
    fun D ↦ ⟨h.squareDescent D⟩

/-- The conditions pass to `W(𝔾ₘ × -)`. -/
theorem IsFlasque.gmShift (h : IsFlasque W) : IsFlasque ((gmShift S).obj W) where
  kan V := h.kan _
  empty V _ := h.empty _ (Function.isEmpty (pullback.snd (gmScheme S).hom V.str))
  square D := by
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
  fibration D := by
    have := h.fibration D.gm
    have e : W.map D.gm.wv.op ≫ (W.mapIso D.gmW.op).hom =
        (W.mapIso D.gmV.op).hom ≫ ((SPsh.gmShift S).obj W).map D.wv.op :=
      (W.map_comp _ _).symm.trans ((congrArg (fun f ↦ W.map f.op) D.gmW_wv).trans
        (W.map_comp _ _))
    have hc : Fibration ((W.mapIso D.gmV.op).inv ≫ W.map D.gm.wv.op ≫ (W.mapIso D.gmW.op).hom) :=
      inferInstance
    have e' := (congrArg ((W.mapIso D.gmV.op).inv ≫ ·) e).trans (Iso.inv_hom_id_assoc _ _)
    exact e' ▸ hc
  affineLine U := by
    have := h.affineLine U.gmProdObj
    have e : ((SPsh.gmShift S).obj W).map U.affineLineπ.op =
        W.map U.gmProdObj.affineLineπ.op ≫ W.map (SmFtSite.gmAffineLine U).hom.op :=
      (congrArg (fun f : (SmFtSite.gmProd S).obj U.affineLine ⟶ U.gmProdObj ↦ W.map f.op)
        (SmFtSite.gmAffineLine_π U)).symm.trans (W.map_comp _ _)
    have h' : IsWeakHomotopyEquivalence (W.map (SmFtSite.gmAffineLine U).hom.op) := inferInstance
    rw [e]
    exact @IsWeakHomotopyEquivalence.comp _ _ _ _ _ this h'

/-- A flasque presheaf lifts against the generating maps extended along `𝔾ₘ × -`. -/
theorem IsFlasque.rlp_genGm (i : SmallGenIndex S) (k : ℕ) :
    ∀ {W : SPsh S}, IsFlasque W → HasLiftingProperty (genGm i k).hom (terminal.from W) := by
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

/-- *A flasque and `𝔸¹`-invariant simplicial presheaf is motivically fibrant.* -/
theorem IsFlasque.isMotivicFibrant (h : IsFlasque W) : IsMotivicFibrant W := by
  rintro _ _ _ ⟨i, k⟩
  exact IsFlasque.rlp_genGm i k h

end SPsh

end AtlasOfSpheres

end
