import AtlasOfSpheres.Theory.Motivic.MotivicLeftProper
import AtlasOfSpheres.Theory.Motivic.MotivicSteinberg

/-!
# Zariski excision up to A¹-equivalence

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For a distinguished square $`U \to X \leftarrow V` of two open subschemes that cover `X`, with
corner `W`:

* `SPsh.isA1Equiv_hoPushoutπ`: the comparison map from the homotopy pushout to `y X` is an
  A¹-equivalence;
* `SPsh.isA1Equiv_of_isPushout_distSquare`: so is the comparison map $`y U \cup_{y W} y V \to y X`
  from the strict pushout;
* `SPsh.isA1Equiv_excision`: the induced map of cofibres $`y V / y W \to y X / y U` is an
  A¹-equivalence (*excision*).

## Generality

The squares are those of two open subschemes; for a general distinguished square the reduction to
the representatives of the site is not formalized.

## References

* F. Morel, V. Voevodsky, _A¹-homotopy theory of schemes_, Publ. IHÉS 90 (1999): the
  Brown–Gersten property and Lemma 2.1.13 of section 3; not reopened for this file.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial Opposite TauCeti

noncomputable section

namespace AtlasOfSpheres.SPsh

variable {S : Scheme.{u}}

open MonoidalCategory.Arrow in
/-- A map that lifts against the pushout product of `j` with `∂Δ[0] ⟶ Δ[0]` lifts against `j`: the
pushout product is isomorphic to `j`. -/
lemma hasLiftingProperty_of_pushoutProduct_boundary_zero {A B X Y : SPsh S} (j : A ⟶ B)
    (p : X ⟶ Y) (h : HasLiftingProperty ((pushoutProduct.obj (Arrow.mk j)).obj
      (Arrow.mk ((const S).map (SSet.boundary 0).ι))).hom p) : HasLiftingProperty j p := by
  let i := (const S).map (SSet.boundary.{u} 0).ι
  let T := Functor.PushoutObjObj.ofHasPushout (curriedTensor (SPsh S)) j i
  change HasLiftingProperty T.ι p at h
  have empty (n : SimplexCategoryᵒᵖ) : IsEmpty ((∂Δ[0] : SSet.{u}).obj n) := by
    have h₀ : IsEmpty ((∂Δ[0] : SSet.{u}).obj (op ⦋0⦌)) := by
      rw [SSet.boundary_zero]
      exact ⟨fun x ↦ x.2.elim⟩
    exact ⟨fun x ↦ h₀.false ((∂Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)⟩
  -- the corner of the square that involves `∂Δ[0]` is empty
  have : IsIso (j ▷ (const S).obj (∂Δ[0] : SSet.{u})) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun V ↦ (NatTrans.isIso_iff_isIso_app _).2 fun n ↦ ?_
    rw [isIso_iff_bijective]
    exact ⟨fun x ↦ ((empty n).false x.2).elim, fun x ↦ ((empty n).false x.2).elim⟩
  have : IsIso (((curriedTensor (SPsh S)).map j).app ((const S).obj (∂Δ[0] : SSet.{u}))) := this
  have : IsIso T.inr := T.isPushout.isIso_inr_of_isIso
  have terminal : IsTerminal ((const S).obj (Δ[0] : SSet.{u})) :=
    evaluationJointlyReflectsLimits _ fun _ ↦
      (isLimitMapConeEmptyConeEquiv _ _).symm SSet.stdSimplex.isTerminalObj₀
  have unit (Z : SPsh S) : IsIso (CartesianMonoidalCategory.fst Z ((const S).obj (Δ[0] : SSet.{u}))) :=
    ⟨⟨CartesianMonoidalCategory.lift (𝟙 Z) (terminal.from Z),
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (terminal.hom_ext _ _),
      CartesianMonoidalCategory.lift_fst _ _⟩⟩
  have e : Arrow.mk T.ι ≅ Arrow.mk j := by
    have e₁ : Arrow.mk (j ▷ (const S).obj (Δ[0] : SSet.{u})) ≅ Arrow.mk T.ι :=
      Arrow.isoMk (asIso T.inr) (Iso.refl _) (by
        rw [Iso.refl_hom, Category.comp_id]; exact T.inr_ι)
    have e₂ : Arrow.mk (j ▷ (const S).obj (Δ[0] : SSet.{u})) ≅ Arrow.mk j :=
      Arrow.isoMk (@asIso _ _ _ _ _ (unit A)) (@asIso _ _ _ _ _ (unit B)) (by
        simp)
    exact e₁.symm ≪≫ e₂
  exact HasLiftingProperty.of_arrow_iso_left (i := T.ι) (i' := j) e p

/-- A distinguished square of two open subschemes is isomorphic to one on representatives of the
site. -/
lemma exists_smallDistSquare_iso (D : SmFtSite.DistSquare S) [IsOpenImmersion D.p.hom.left] :
    ∃ (D₀ : SmFtSite.SmallDistSquare S) (f : SquareMap D D₀.toDistSquare),
      IsIso f.fX ∧ IsIso f.fU ∧ IsIso f.fV ∧ IsIso f.fW := by
  let E := equivSmallModel.{u} (SmFtSite S)
  let X₀ : SmFtSite.Sk S := E.functor.obj D.X
  let V₀ : SmFtSite.Sk S := E.functor.obj D.V
  let x : D.X ≅ (SmFtSite.sk S).obj X₀ := E.unitIso.app D.X
  let v : D.V ≅ (SmFtSite.sk S).obj V₀ := E.unitIso.app D.V
  have := isIso_hom_left x
  have hv : IsIso v.inv.hom.left := isIso_hom_left v.symm
  let j₀ : D.U ⟶ (SmFtSite.sk S).obj X₀ := D.j ≫ x.hom
  let p₀ : (SmFtSite.sk S).obj V₀ ⟶ (SmFtSite.sk S).obj X₀ := v.inv ≫ D.p ≫ x.hom
  have hvp : v.hom ≫ p₀ = D.p ≫ x.hom := by simp [p₀]
  have hj : IsOpenImmersion D.j.hom.left := inferInstanceAs (IsOpenImmersion D.Q.j)
  have hj₀ : IsOpenImmersion j₀.hom.left :=
    inferInstanceAs (IsOpenImmersion (D.j.hom.left ≫ x.hom.hom.left))
  have hp₀ : IsOpenImmersion p₀.hom.left :=
    inferInstanceAs (IsOpenImmersion (v.inv.hom.left ≫ D.p.hom.left ≫ x.hom.hom.left))
  let O := j₀.hom.left.opensRange
  let a₀ : D.U.obj.left ≅ O.toScheme := j₀.hom.left.isoOpensRange
  have ha₀ : a₀.hom ≫ O.ι = j₀.hom.left := j₀.hom.left.isoOpensRange_hom_ι
  have hO : CompactSpace O.toScheme := a₀.schemeIsoToHomeo.compactSpace
  have hq : QuasiCompact p₀.hom.left := quasiCompact_of_compactSpace _
  have hW : CompactSpace (Limits.pullback (C := Scheme.{u}) O.ι p₀.hom.left) :=
    QuasiCompact.compactSpace_of_compactSpace
      (Limits.pullback.fst (C := Scheme.{u}) O.ι p₀.hom.left)
  have hc (z) : z ∈ O ∨ z ∈ Set.range p₀.hom.left := by
    obtain ⟨w, rfl⟩ := x.hom.hom.left.surjective z
    by_cases hw : w ∈ Set.range D.Q.j
    · obtain ⟨t, rfl⟩ := hw
      exact .inl ⟨t, rfl⟩
    · obtain ⟨t, rfl, -⟩ := D.Q.exists_isIso_residueFieldMap_p w hw
      exact .inr ⟨v.hom.hom.left t,
        congrArg (fun q : D.V ⟶ (SmFtSite.sk S).obj X₀ ↦ q.hom.left t) hvp⟩
  let D₀ : SmFtSite.SmallDistSquare S := openSquare O p₀ hc
  let D' := D₀.toDistSquare
  let a : D.U ≅ D'.U := SmFtSite.isoMk a₀ (by
    refine (Category.assoc a₀.hom O.ι ((SmFtSite.sk S).obj X₀).obj.hom).symm.trans ?_
    exact (congrArg (· ≫ ((SmFtSite.sk S).obj X₀).obj.hom) ha₀).trans
      (j₀.hom.w.trans (Category.comp_id _)))
  have haj : a.hom ≫ D'.j = D.j ≫ x.hom := SmFtSite.hom_ext ha₀
  let b₀ : (SmFtSite.sk S).obj V₀ ≅ D'.V := SmFtSite.isoMk (Iso.refl _)
    ((Category.id_comp _).trans (p₀.hom.w.trans (Category.comp_id _)))
  have hbp₀ : b₀.hom ≫ D'.p = p₀ := SmFtSite.hom_ext (Category.id_comp _)
  have hbp : (v ≪≫ b₀).hom ≫ D'.p = D.p ≫ x.hom := by
    rw [Iso.trans_hom, Category.assoc, hbp₀]
    exact hvp
  have h₁ : IsIso (SquareMap.mk' x.hom a.hom (v ≪≫ b₀).hom haj hbp).fW :=
    isIso_mk'_fW x a (v ≪≫ b₀) haj hbp
  have h₂ : IsIso (SquareMap.mk' x.hom a.hom (v ≪≫ b₀).hom haj hbp).fX := x.isIso_hom
  have h₃ : IsIso (SquareMap.mk' x.hom a.hom (v ≪≫ b₀).hom haj hbp).fU := a.isIso_hom
  have h₄ : IsIso (SquareMap.mk' x.hom a.hom (v ≪≫ b₀).hom haj hbp).fV := (v ≪≫ b₀).isIso_hom
  exact ⟨D₀, SquareMap.mk' x.hom a.hom (v ≪≫ b₀).hom haj hbp, h₂, h₃, h₄, h₁⟩

/-- The generating trivial cofibration of a square on representatives: the inclusion of the homotopy
pushout into the mapping cylinder of its comparison map. -/
lemma llp_mapCylι_hoPushoutπ (D₀ : SmFtSite.SmallDistSquare S) :
    (motivicJ S).rlp.llp (mapCylι (hoPushoutπ D₀.toDistSquare)) := by
  intro X Y p hp
  have gen : HasLiftingProperty (SPsh.gen (SmallGenIndex.square D₀ 0).toGenIndex).hom p :=
    (motivicJBase_le S).trans (MorphismProperty.le_llp_rlp (motivicJ S))
      _ (MorphismProperty.ofHoms.mk (f := fun g : (motivicFrame S).Gen ↦
        ((motivicFrame S).gen g).hom) (SmallGenIndex.square D₀ 0)) _ hp
  exact hasLiftingProperty_of_pushoutProduct_boundary_zero _ p gen

/-- *The comparison map of a square on representatives is an A¹-equivalence.* -/
lemma isA1Equiv_hoPushoutπ_small (D₀ : SmFtSite.SmallDistSquare S) :
    IsA1Equiv (hoPushoutπ D₀.toDistSquare) := by
  rw [← mapCylι_π (hoPushoutπ D₀.toDistSquare)]
  exact (isA1Equiv_of_llp (llp_mapCylι_hoPushoutπ D₀)).comp
    (isA1Equiv_of_objectwise _ (isWeakHomotopyEquivalence_mapCylπ _))

/-- *The comparison map of a square of two open subschemes is an A¹-equivalence.* -/
theorem isA1Equiv_hoPushoutπ (D : SmFtSite.DistSquare S) [IsOpenImmersion D.p.hom.left] :
    IsA1Equiv (hoPushoutπ D) := by
  obtain ⟨D₀, f, _, _, _, _⟩ := exists_smallDistSquare_iso D
  have : IsIso (hoMap f) := isIso_hoMap f
  refine IsA1Equiv.of_postcomp (g := (rep S).map f.fX) (isA1Equiv_of_isIso _) ?_
  rw [← hoMap_π]
  exact (isA1Equiv_of_isIso _).comp (isA1Equiv_hoPushoutπ_small D₀)

/-! ## The strict pushout and excision -/

section Excision

variable (D : SmFtSite.DistSquare S) [IsOpenImmersion D.p.hom.left]

/-- A morphism of the site whose underlying morphism of schemes is a monomorphism induces a
monomorphism of representable presheaves. -/
lemma mono_rep_map_app {U V : SmFtSite S} (g : U ⟶ V) (hg : Mono g.hom.left)
    (W : (SmFtSite S)ᵒᵖ) : Mono (((rep S).map g).app W) := by
  have : Mono g := ⟨fun a b h ↦ SmFtSite.hom_ext
    ((cancel_mono g.hom.left).1 (congrArg (fun t ↦ t.hom.left) h))⟩
  refine (NatTrans.mono_iff_mono_app _).2 fun n ↦ ?_
  rw [mono_iff_injective]
  intro a b h
  exact (cancel_mono g).1 h

omit [IsOpenImmersion D.p.hom.left] in
lemma mono_rep_j_app (W : (SmFtSite S)ᵒᵖ) : Mono (((rep S).map D.j).app W) :=
  mono_rep_map_app _ (by
    have : IsOpenImmersion D.j.hom.left := inferInstanceAs (IsOpenImmersion D.Q.j)
    infer_instance) W

lemma mono_rep_wu_app (W : (SmFtSite S)ᵒᵖ) : Mono (((rep S).map D.wu).app W) :=
  mono_rep_map_app _ (by
    have : IsOpenImmersion D.Q.p := inferInstanceAs (IsOpenImmersion D.p.hom.left)
    exact inferInstanceAs (Mono (pullback.fst D.Q.j D.Q.p))) W

omit [IsOpenImmersion D.p.hom.left] in
lemma mono_rep_wv_app (W : (SmFtSite S)ᵒᵖ) : Mono (((rep S).map D.wv).app W) :=
  mono_rep_map_app _ (by
    have : IsOpenImmersion D.Q.j := inferInstance
    exact inferInstanceAs (Mono (pullback.snd D.Q.j D.Q.p))) W

/-- *Zariski excision, the strict pushout*: for two open subschemes `U` and `V` that cover `X`, with
intersection `W`, the comparison map `y U ∪_{y W} y V ⟶ y X` is an A¹-equivalence. -/
theorem isA1Equiv_of_isPushout_distSquare {P : SPsh S} {l : (rep S).obj D.U ⟶ P}
    {r : (rep S).obj D.V ⟶ P} (sq : IsPushout ((rep S).map D.wu) ((rep S).map D.wv) l r)
    (q : P ⟶ (rep S).obj D.X) (hl : l ≫ q = (rep S).map D.j) (hr : r ≫ q = (rep S).map D.p) :
    IsA1Equiv q := by
  let w := (rep S).map D.wu
  -- the homotopy pushout maps to the strict one by an A¹-equivalence
  let c : hoPushout D ⟶ P := pushout.desc (mapCylπ w ≫ l) r (by
    rw [← Category.assoc, mapCylι_π]
    exact sq.w)
  have hc : IsA1Equiv c := by
    refine isA1Equiv_of_isPushout_of_isPushout (i := mapCylι w) (g := (rep S).map D.wv)
      (i' := w) (g' := (rep S).map D.wv) (IsPushout.of_hasPushout _ _) sq
      (mono_mapCylι_app w) (mono_rep_wu_app D) (a := 𝟙 _) (b := mapCylπ w) (c := 𝟙 _)
      (isA1Equiv_of_isIso _) (isA1Equiv_of_objectwise _ (isWeakHomotopyEquivalence_mapCylπ _))
      (isA1Equiv_of_isIso _) ?_ ?_ (pushout.inl_desc _ _ _) ?_
    · rw [mapCylι_π, Category.id_comp]
    · rw [Category.comp_id, Category.id_comp]
    · rw [Category.id_comp]
      exact pushout.inr_desc _ _ _
  have hcq : c ≫ q = hoPushoutπ D := by
    refine pushout.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ q) (pushout.inl_desc _ _ _)).trans ?_
      exact (Category.assoc _ _ _).trans ((congrArg (mapCylπ w ≫ ·) hl).trans
        (pushout.inl_desc _ _ _).symm)
    · refine (Category.assoc _ _ _).symm.trans ?_
      exact (congrArg (· ≫ q) (pushout.inr_desc _ _ _)).trans
        (hr.trans (pushout.inr_desc _ _ _).symm)
  exact hc.of_precomp (hcq ▸ isA1Equiv_hoPushoutπ D)

/-- *Zariski excision*: for two open subschemes `U` and `V` that cover `X`, with intersection `W`,
the map of cofibres `y V / y W ⟶ y X / y U` is an A¹-equivalence. -/
theorem isA1Equiv_excision {C C' : SPsh S} {l : (rep S).obj D.V ⟶ C} {r : ⊤_ (SPsh S) ⟶ C}
    (sq : IsPushout ((rep S).map D.wv) (terminal.from _) l r)
    {l' : (rep S).obj D.X ⟶ C'} {r' : ⊤_ (SPsh S) ⟶ C'}
    (sq' : IsPushout ((rep S).map D.j) (terminal.from _) l' r')
    (f : C ⟶ C') (hl : l ≫ f = (rep S).map D.p ≫ l') (hr : r ≫ f = r') : IsA1Equiv f := by
  let w := (rep S).map D.wu
  let v := (rep S).map D.wv
  let j := (rep S).map D.j
  let p := (rep S).map D.p
  have comm : w ≫ j = v ≫ p := by
    rw [← Functor.map_comp, ← Functor.map_comp, D.comm]
  let P := pushout w v
  have sqP : IsPushout w v (pushout.inl w v) (pushout.inr w v) := IsPushout.of_hasPushout _ _
  let q : P ⟶ (rep S).obj D.X := pushout.desc j p comm
  have hq : IsA1Equiv q := isA1Equiv_of_isPushout_distSquare D sqP q (pushout.inl_desc _ _ _)
    (pushout.inr_desc _ _ _)
  -- `C` is also `P / y U`
  have wt : v ≫ l = w ≫ terminal.from _ ≫ r :=
    sq.w.trans ((congrArg (· ≫ r) (terminal.hom_ext _ _)).trans (Category.assoc _ _ _))
  let φ : P ⟶ C := pushout.desc (terminal.from _ ≫ r) l wt.symm
  have big : IsPushout (w ≫ terminal.from _) v r (pushout.inr w v ≫ φ) := by
    have h₁ : w ≫ terminal.from _ = terminal.from _ := terminal.hom_ext _ _
    have h₂ : pushout.inr w v ≫ φ = l := pushout.inr_desc _ _ _
    rw [h₁, h₂]
    exact sq.flip
  have right : IsPushout (terminal.from _) (pushout.inl w v) r φ :=
    IsPushout.of_left big (pushout.inl_desc _ _ _).symm sqP
  have mono_l (V : (SmFtSite S)ᵒᵖ) : Mono ((pushout.inl w v).app V) := by
    have h := sqP.flip.map ((evaluation _ _).obj V)
    refine (NatTrans.mono_iff_mono_app _).2 fun n ↦ ?_
    have : Mono (((evaluation SimplexCategoryᵒᵖ (Type u)).obj n).map
        (((evaluation (SmFtSite S)ᵒᵖ SSet.{u}).obj V).map v)) :=
      (NatTrans.mono_iff_mono_app _).1 (mono_rep_wv_app D V) n
    exact Adhesive.mono_of_isPushout_of_mono_left (h.map ((evaluation _ _).obj n))
  refine isA1Equiv_of_isPushout_of_isPushout (i := pushout.inl w v) (g := terminal.from _)
    (i' := j) (g' := terminal.from _) right.flip sq' mono_l (mono_rep_j_app D) (a := 𝟙 _) (b := q)
    (c := 𝟙 _) (isA1Equiv_of_isIso _) hq (isA1Equiv_of_isIso _) ?_ (terminal.hom_ext _ _) ?_ ?_
  · exact (pushout.inl_desc _ _ _).trans (Category.id_comp _).symm
  · refine pushout.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ f) (pushout.inl_desc _ _ _)).trans ?_
      refine (Category.assoc _ _ _).trans ((congrArg (terminal.from _ ≫ ·) hr).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ l') (pushout.inl_desc _ _ _))).symm
      exact sq'.w.symm
    · refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ f) (pushout.inr_desc _ _ _)).trans (hl.trans ?_)
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ l') (pushout.inr_desc _ _ _))).symm
  · exact hr.trans (Category.id_comp _).symm

end Excision

end AtlasOfSpheres.SPsh
