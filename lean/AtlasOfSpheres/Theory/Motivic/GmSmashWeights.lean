import AtlasOfSpheres.Theory.MilnorWitt.MotivicGmValues
import AtlasOfSpheres.Theory.Motivic.GmSmashFaces
import AtlasOfSpheres.Theory.Motivic.GmSmashFibration

/-!
# The contractions of `𝔾ₘ^{∧q}` beyond weight `q` vanish

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

* `exists_trivialFibration_gmSmash`: the fibrant replacement of `S^{q,q}` maps to the local model
  `Q_q` by an objectwise trivial fibration.
* `gmLoopSpace_gmSmashSpace_eq`: the `b`-fold `𝔾ₘ`-loops of `Q_q` have one vertex over every
  scheme, for `b > q`.
* `nonempty_motivicPiSet_gmSmash`: over a field, `π_{b,b}(S^{q,q})` is a point for `b > q`.

A vertex of the `b`-fold loops of a discrete space `W` over `V` is a vertex of `W` over `𝔾ₘ^b × V`
that is the base point on each unit section (`MotSpaceFtOn.loopVal`), so the second statement
follows from `gmSmashModel_eq_point_of_faces` for connected `V`, and for all `V` because the loops
are fibrant, hence determined on the connected components (`MotSpaceFtOn.eq_of_components`).

## References

None was read for this file; the argument is ours.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite SSet

noncomputable section

namespace AtlasOfSpheres

variable {k : Type u} [Field k]

local notation "𝒮" => Spec (CommRingCat.of k)

/-! ## The vertices of the iterated `𝔾ₘ`-loops -/

open TauCeti SSet.KanComplex

namespace MotSpaceFtOn

/-- A vertex of `Ω_{𝔾ₘ}^b W` over `V`, as a vertex of `W` over `𝔾ₘ^b × V`. -/
def loopVal (V : SmFtSite 𝒮) : ∀ (b : ℕ) (W : MotSpaceFtOn 𝒮),
    ((gmLoopSpace b W).obj (op V)).right _⦋0⦌ → (W.obj (op (gmIter k V b))).right _⦋0⦌
  | 0, _, x => x
  | b + 1, W, x => ((gmHomotopyFiberπ W).app (op (gmIter k V b))).right.app _
      (loopVal V b (gmHomotopyFiber W) x)

/-- The base point goes to the base point. -/
lemma loopVal_point (V : SmFtSite 𝒮) : ∀ (b : ℕ) (W : MotSpaceFtOn 𝒮),
    loopVal V b W (((gmLoopSpace b W).obj (op V)).point _) = (W.obj _).point _
  | 0, _ => rfl
  | b + 1, W => (congrArg _ (loopVal_point V b (gmHomotopyFiber W))).trans
      (PointedSSet.app_point ((gmHomotopyFiberπ W).app _) _)

/-- For a space with discrete values a vertex of the loops is determined by its image. -/
lemma loopVal_injective (V : SmFtSite 𝒮) : ∀ (b : ℕ) (W : MotSpaceFtOn 𝒮) [W.IsDiscrete],
    Function.Injective (loopVal V b W)
  | 0, _, _ => fun _ _ h ↦ h
  | b + 1, W, _ => fun _ x' h ↦ loopVal_injective V b (gmHomotopyFiber W)
      ((VertexIso.existsUnique_gmHomotopyFiberπ (W := W) (op (gmIter k V b)) _
        (VertexIso.restrict_gmHomotopyFiberπ _ (loopVal V b (gmHomotopyFiber W) x'))).unique h rfl)

/-- The image of a vertex of the loops is the base point on each unit section. -/
lemma loopVal_face (V : SmFtSite 𝒮) {b : ℕ} {f : gmIter k V b ⟶ gmIter k V (b + 1)}
    (hf : GmFace V b f) : ∀ (W : MotSpaceFtOn 𝒮) [W.IsDiscrete]
      (x : ((gmLoopSpace (b + 1) W).obj (op V)).right _⦋0⦌),
      (W.map f.op).right.app _ (loopVal V (b + 1) W x) = (W.obj (op (gmIter k V b))).point _ := by
  induction hf with
  | outer b => exact fun _ _ _ ↦ VertexIso.restrict_gmHomotopyFiberπ _ _
  | @inner b f hf ih =>
    intro W _ x
    have h := ih (gmHomotopyFiber W) x
    have hn := congrArg (fun t : (gmHomotopyFiber W).obj (op (gmIter k V (b + 1))) ⟶
        ((gmShift 𝒮).obj W).obj (op (gmIter k V b)) ↦
      t.right.app (op ⦋0⦌) (loopVal V (b + 1) (gmHomotopyFiber W) x))
        ((gmHomotopyFiberπ W).naturality f.op)
    refine hn.symm.trans ((congrArg (((gmHomotopyFiberπ W).app _).right.app _) h).trans ?_)
    exact PointedSSet.app_point ((gmHomotopyFiberπ W).app _) _

/-- *A vertex of a motivically fibrant discrete space is determined on the connected
components.* -/
lemma eq_of_components {L : MotSpaceFtOn 𝒮} [L.IsDiscrete] [L.IsFibrant]
    (h : ∀ (V : SmFtSite 𝒮) [ConnectedSpace V.scheme] (x y : (L.obj (op V)).right _⦋0⦌), x = y)
    (V : (SmFtSite 𝒮)ᵒᵖ) (x y : (L.obj V).right _⦋0⦌) : x = y := by
  let F : SPsh 𝒮 := (MotSpaceFtOn.forget 𝒮).obj L
  have hF : SPsh.IsMotivicFibrant F := IsFibrant.out
  have hw := hF.isWeakHomotopyEquivalence_toComponents V
  apply (bijective_π₀_mk (L.obj V).right).1
  apply (IsWeakHomotopyEquivalence.bijective_mapπ₀ (F.toComponents.app V)).1
  refine (mapπ₀_mk _ _).trans (Eq.trans (congrArg _ ?_) (mapπ₀_mk _ _).symm)
  have e : (SSet.const x : Δ[0] ⟶ F.obj V) ≫ F.toComponents.app V =
      (SSet.const y : Δ[0] ⟶ F.obj V) ≫ F.toComponents.app V := by
    refine Pi.hom_ext _ _ fun c ↦ ?_
    have hp (z : (F.obj V) _⦋0⦌) : ((SSet.const z : Δ[0] ⟶ F.obj V) ≫ F.toComponents.app V) ≫
        Pi.π (fun c ↦ F.obj (op (V.unop.component c))) c =
          SSet.const ((F.map (V.unop.componentι c).op).app _ z) :=
      (comp_piLift_π _ _ c).trans (SSet.const_comp _ _)
    refine (hp x).trans (Eq.trans (congrArg SSet.const ?_) (hp y).symm)
    exact h (V.unop.component c) _ _
  have e' := (SSet.const_comp x (F.toComponents.app V)).symm.trans
    (e.trans (SSet.const_comp y (F.toComponents.app V)))
  have e₀ := ConcreteCategory.congr_hom (NatTrans.congr_app e' (op ⦋0⦌))
    (SSet.stdSimplex.const 0 0 _)
  exact (PtSSet.const_app_zero _ _).symm.trans (e₀.trans (PtSSet.const_app_zero _ _))

end MotSpaceFtOn

open MotSpaceFtOn

/-- *The `b`-fold `𝔾ₘ`-loops of `Q_q` are a point*, for `b > q`. -/
theorem gmLoopSpace_gmSmashSpace_eq {q b : ℕ} (hb : q ≤ b) (V : (SmFtSite 𝒮)ᵒᵖ)
    (x y : ((gmLoopSpace (b + 1) (gmSmashSpace k q)).obj V).right _⦋0⦌) : x = y := by
  refine eq_of_components (fun V _ x y ↦ ?_) V x y
  have h (x : ((gmLoopSpace (b + 1) (gmSmashSpace k q)).obj (op V)).right _⦋0⦌) :
      loopVal V (b + 1) (gmSmashSpace k q) x = gmSmashModel.point _ :=
    gmSmashModel_eq_point_of_faces hb V _ fun f hf ↦
      (loopVal_face V hf (gmSmashSpace k q) x).trans (PtSSet.const_app_zero _ _)
  exact loopVal_injective V (b + 1) (gmSmashSpace k q) ((h x).trans (h y).symm)

/-! ## The homotopy sheaves -/

variable (k) in
/-- The comparison map `𝔾ₘ^{∧q} ⟶ Q_q` as a map of pointed spaces. -/
def gmSmashToSpace (q : ℕ) : gmSmashFt 𝒮 q ⟶ gmSmashSpace k q :=
  SPshFrame.toPointedHom _ (gmSmashToModelSPsh k q) fun V ↦ by
    refine (congrArg ((gmSmashToModelNat k q).app V) (IsDiscreteSSet.map_eq_map
      (X := ((gmSmashFt 𝒮 q).obj V).right) _ (𝟙 _) _)).trans ?_
    refine (congrArg ((gmSmashToModelNat k q).app V)
      (ConcreteCategory.congr_hom (((gmSmashFt 𝒮 q).obj V).right.map_id _) _)).trans ?_
    exact gmSmashToModel_point V.unop

/-- *The fibrant replacement of `S^{q,q}` maps to `Q_q` by an objectwise trivial fibration.* -/
theorem exists_trivialFibration_gmSmash (q : ℕ) :
    ∃ l : (motSphereFt 𝒮 0 q).fibrantReplacement ⟶ gmSmashSpace k q,
      IsObjectwiseTrivialFibration l := by
  let α := motSphereFtIsoGmSmash (S := 𝒮) q
  let u := α.hom ≫ gmSmashToSpace k q
  let l := fibrantReplacementLift (motSphereFt 𝒮 0 q) (gmSmashSpace k q)
    (isFibrant_gmSmashSpace k q).out u
  refine ⟨l, fun V ↦ ?_⟩
  have hd (V : (SmFtSite 𝒮)ᵒᵖ) :
      IsDiscreteSSet (((MotSpaceFtOn.forget 𝒮).obj (gmSmashSpace k q)).obj V) :=
    inferInstanceAs (IsDiscreteSSet
      ((Functor.const SimplexCategoryᵒᵖ).obj ((gmSmashModel k q).obj V)))
  refine SPsh.rlp_of_components
    (isMotivicFibrant_fibrantReplacement (motSphereFt 𝒮 0 q))
    (isFibrant_gmSmashSpace k q).out _ (SPsh.toFibrantReplacement_mem _)
    ((MotSpaceFtOn.forget 𝒮).map u) (fun V c ↦ ?_) ((MotSpaceFtOn.forget 𝒮).map l)
    (congrArg (fun t ↦ (MotSpaceFtOn.forget 𝒮).map t) (toFibrantReplacement_lift _ _ _ u)) V
  have h₁ := isIso_gmSmashToModelSPsh_app (k := k) q (V.component c)
  have h₂ : IsIso (((MotSpaceFtOn.forget 𝒮).mapIso α).hom.app (op (V.component c))) :=
    inferInstance
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₂ (show IsIso ((gmSmashToModelSPsh k q).app _) from h₁)

variable (k) in
/-- *`π_{b,b}(S^{q,q})` is a point for `b > q`.* -/
theorem nonempty_motivicPiSet_gmSmash {q b : ℕ} (hb : q < b) : SetSheaf.Iso
    (motivicPiSet (motSphereFt 𝒮 0 q) 0 b) (AbSheaf.toSet (ZeroSheaf k)) := by
  obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  obtain ⟨l, hl⟩ := exists_trivialFibration_gmSmash (k := k) q
  have hsub (V : (SmFtSite 𝒮)ᵒᵖ) :
      Subsingleton ((motivicPiSetPresheaf (motSphereFt 𝒮 0 q) 0 (b + 1)).obj V) := by
    let m := (gmLoopSpaceMap (b + 1) l).app V
    refine ⟨fun x y ↦ (bijective_π_zero_map m.right (rlp_gmLoopSpaceMap (b + 1) hl V)
      (PointedSSet.app_point m _)).1 ?_⟩
    apply (piZeroEquiv ((gmLoopSpace (b + 1) (gmSmashSpace k q)).obj V).right _).injective
    exact gmLoopSpace_gmSmashSpace_eq (Nat.lt_succ_iff.1 hb) V _ _
  have hne (V : (SmFtSite 𝒮)ᵒᵖ) :
      Nonempty ((motivicPiSetPresheaf (motSphereFt 𝒮 0 q) 0 (b + 1)).obj V) :=
    ⟨(π.zeroEquiv _ _).symm (π₀.mk (((gmLoopSpace (b + 1)
      (motSphereFt 𝒮 0 q).fibrantReplacement).obj V).point _))⟩
  refine nonempty_setSheafify_iso_of_iso (NatIso.ofComponents (fun V ↦
      { hom := TypeCat.ofHom fun _ ↦ (0 : (ZeroSheaf k).obj.obj _)
        inv := TypeCat.ofHom fun _ ↦ (hne ((AffSmSite.toSmFt 𝒮).op.obj V)).some
        hom_inv_id := ?_
        inv_hom_id := ?_ }) ?_)
  · ext x
    exact (hsub ((AffSmSite.toSmFt 𝒮).op.obj V)).elim _ _
  · ext x
    exact (subsingleton_zeroSheaf k _).elim _ _
  · intro V W f
    ext x
    exact (subsingleton_zeroSheaf k _).elim _ _

end AtlasOfSpheres

end
