import AtlasOfSpheres.Theory.Motivic.MotivicFlasque

/-!
# Motivically fibrant presheaves and disjoint unions

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `R` be a motivically fibrant simplicial presheaf on the smooth `S`-schemes of finite type.

* `SPsh.IsMotivicFibrant.isWeaklyContractible_empty`: `R` is contractible on empty schemes.
* `SPsh.IsMotivicFibrant.isWeakHomotopyEquivalence_prod`: if `X` is the disjoint union of two open
  subschemes `U` and `V`, then `R(X) ⟶ R(U) × R(V)` is a weak homotopy equivalence.
* `SPsh.IsMotivicFibrant.isWeakHomotopyEquivalence_pi`: the same for a finite family.

This is descent for the distinguished square of `U` and `V`, whose corner `U ×_X V` is empty. The
generating maps of the fibrant objects are indexed by squares over representatives of the site; a
square of open immersions is isomorphic to one of these.

## Generality

Every base scheme `S`.

## References

None was read for this file.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed AlgebraicGeometry Simplicial Opposite
  HomotopicalAlgebra SSet SSet.modelCategoryQuillen TauCeti.AlgebraicGeometry.Scheme
  TopologicalSpace

noncomputable section

namespace AtlasOfSpheres

/-! ## Products of weak equivalences of Kan complexes -/

/-- A product of two weak homotopy equivalences of Kan complexes is one. -/
lemma isWeakHomotopyEquivalence_prodMap {X X' Y Y' : SSet.{u}} [KanComplex X] [KanComplex X']
    [KanComplex Y] [KanComplex Y'] (f : X ⟶ X') (g : Y ⟶ Y') [IsWeakHomotopyEquivalence f]
    [IsWeakHomotopyEquivalence g] : IsWeakHomotopyEquivalence (prod.map f g) := by
  have : KanComplex (⊤_ SSet.{u}) := kanComplex_of_isTerminal terminalIsTerminal
  exact isWeakHomotopyEquivalence_of_isPullback_of_isPullback
    (IsPullback.of_hasBinaryProduct' X Y) (IsPullback.of_hasBinaryProduct' X' Y')
    (e := f) (x := 𝟙 _) (y := g) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    (prod.map_fst _ _) (prod.map_snd _ _)

/-- A pair of maps `A' ⟶ B`, `A' ⟶ C` isomorphic to a pair with a weak homotopy equivalence to the
product. -/
lemma isWeakHomotopyEquivalence_prodLift_of_iso {A A' B C B' C' : SSet.{u}} [KanComplex B]
    [KanComplex C] [KanComplex B'] [KanComplex C'] (x : A ⟶ A') [IsIso x] (f : A' ⟶ B)
    (g : A' ⟶ C) (f' : A ⟶ B') (g' : A ⟶ C') (a : B' ⟶ B) (b : C' ⟶ C) [IsIso a] [IsIso b]
    (h₁ : x ≫ f = f' ≫ a) (h₂ : x ≫ g = g' ≫ b)
    (h : IsWeakHomotopyEquivalence (prod.lift f' g')) :
    IsWeakHomotopyEquivalence (prod.lift f g) := by
  have := isWeakHomotopyEquivalence_prodMap a b
  have e : x ≫ prod.lift f g = prod.lift f' g' ≫ prod.map a b := by
    refine Limits.prod.hom_ext ?_ ?_ <;> simp [h₁, h₂]
  have : IsWeakHomotopyEquivalence (x ≫ prod.lift f g) := by
    rw [e]
    infer_instance
  exact .of_precomp x _

/-- A product over `Option ι`, as a product of two factors. -/
lemma isPullback_piOption {ι : Type u} (Y : Option ι → SSet.{u}) :
    IsPullback (Pi.lift fun i ↦ Pi.π Y (some i)) (Pi.π Y none) (terminal.from _)
      (terminal.from _) := by
  refine ⟨⟨Subsingleton.elim _ _⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ Pi.lift fun o ↦ match o with
      | none => s.snd
      | some i => s.fst ≫ Pi.π _ i) ?_ ?_ ?_⟩⟩
  · intro s
    refine Pi.hom_ext _ _ fun i ↦ ?_
    simp
  · intro s
    simp
  · intro s m h₁ h₂
    refine Pi.hom_ext _ _ fun o ↦ ?_
    cases o with
    | none => simpa using h₂
    | some i => simpa using congrArg (· ≫ Pi.π _ i) h₁

/-- A map to a product over `Option ι` is a weak homotopy equivalence when it factors through one to
`X' × Y none` and one from `X'` to the remaining product. -/
lemma isWeakHomotopyEquivalence_piOption {ι : Type u} {X X' : SSet.{u}} [KanComplex X']
    {Y : Option ι → SSet.{u}} [∀ o, KanComplex (Y o)] [KanComplex (∏ᶜ fun i ↦ Y (some i))]
    (f : ∀ o, X ⟶ Y o) (a : X ⟶ X') (b : ∀ i, X' ⟶ Y (some i)) (h : ∀ i, a ≫ b i = f (some i))
    (h₁ : IsWeakHomotopyEquivalence (prod.lift a (f none)))
    (h₂ : IsWeakHomotopyEquivalence (Pi.lift b)) : IsWeakHomotopyEquivalence (Pi.lift f) := by
  have : KanComplex (⊤_ SSet.{u}) := kanComplex_of_isTerminal terminalIsTerminal
  let g : X' ⨯ Y none ⟶ ∏ᶜ Y :=
    (isPullback_piOption Y).lift (prod.fst ≫ Pi.lift b) prod.snd (Subsingleton.elim _ _)
  have hg : IsWeakHomotopyEquivalence g :=
    isWeakHomotopyEquivalence_of_isPullback_of_isPullback
      (IsPullback.of_hasBinaryProduct' X' (Y none)) (isPullback_piOption Y)
      (e := Pi.lift b) (x := 𝟙 _) (y := 𝟙 _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      ((isPullback_piOption Y).lift_fst _ _ _)
      (((isPullback_piOption Y).lift_snd _ _ _).trans (Category.comp_id _).symm)
  have e : Pi.lift f = prod.lift a (f none) ≫ g := by
    refine (isPullback_piOption Y).hom_ext ?_ ?_
    · rw [Category.assoc, (isPullback_piOption Y).lift_fst, prod.lift_fst_assoc]
      refine Pi.hom_ext _ _ fun i ↦ ?_
      simp [h]
    · rw [Category.assoc, (isPullback_piOption Y).lift_snd, prod.lift_snd]
      exact limit.lift_π _ _
  rw [e]
  infer_instance

variable {S : Scheme.{u}}

namespace SPsh

open SSet.KanComplex

variable {R : SPsh S}

/-! ## The localizing maps -/

/-- If the generating maps of `s : A ⟶ B` lift against `R ⟶ *`, then `Map(B, R) ⟶ Map(A, R)` is a
weak homotopy equivalence: the converse of `SPsh.hasLiftingProperty_mapCylι`. -/
theorem isWeakHomotopyEquivalence_map_of_lift {A B : SPsh S} (s : A ⟶ B)
    [KanComplex ((maps R).obj (op A))] [KanComplex ((maps R).obj (op B))]
    (h : ∀ n : ℕ, HasLiftingProperty
      ((MonoidalCategory.Arrow.pushoutProduct.obj (Arrow.mk (mapCylι s))).obj
        (Arrow.mk ((const S).map (SSet.boundary.{u} n).ι))).hom (terminal.from R)) :
    IsWeakHomotopyEquivalence ((maps R).map s.op) := by
  have h₁ : (MorphismProperty.monomorphisms SSet.{u}).rlp ((maps R).map (mapCylι s).op) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact (MapObj.hasLiftingProperty_iff (constAdj S) (mapCylι s) (SSet.boundary.{u} n).ι).1 (h n)
  have h₂ := isWeakHomotopyEquivalence_of_rlp_monomorphisms h₁
  have h₃ := isWeakHomotopyEquivalence_map_mapCylπ (W := R) s
  rw [← map_comp_of_eq _ _ _ (mapCylι_π s)]
  infer_instance

/-- A motivically fibrant presheaf is contractible on empty schemes. -/
theorem IsMotivicFibrant.isWeaklyContractible_empty (hR : IsMotivicFibrant R) (V : SmFtSite S)
    [hV : IsEmpty V.obj.left] : IsWeaklyContractible (R.obj (op V)) := by
  have hE : IsEmpty (SmFtSite.empty S).obj.left := inferInstanceAs (IsEmpty (∅ : Scheme.{u}))
  let e : V ≅ SmFtSite.empty S :=
    { hom := SmFtSite.homMk (isInitialOfIsEmpty.to _) (isInitialOfIsEmpty.hom_ext _ _)
      inv := SmFtSite.homMk (isInitialOfIsEmpty.to _) (isInitialOfIsEmpty.hom_ext _ _)
      hom_inv_id := SmFtSite.hom_ext (isInitialOfIsEmpty.hom_ext _ _)
      inv_hom_id := SmFtSite.hom_ext (isInitialOfIsEmpty.hom_ext _ _) }
  have := kanComplex_maps_rep (W := R) hR.kanComplex (SmFtSite.empty S)
  have : KanComplex ((maps R).obj (op (⊥_ SPsh S))) := kanComplex_of_isTerminal isTerminalMapInitial
  have h := isWeakHomotopyEquivalence_map_of_lift (R := R)
    (initial.to ((rep S).obj (SmFtSite.empty S))) fun n ↦
      (motivicFrame S).rlp_JBase hR _ (MorphismProperty.ofHoms.mk (SmallGenIndex.empty n))
  let t := isTerminalMapInitial (W := R)
  have : IsWeakHomotopyEquivalence (stdSimplex.isTerminalObj₀.from (R.obj (op V))) := by
    have e' : stdSimplex.isTerminalObj₀.from (R.obj (op V)) =
        (R.mapIso e.op).inv ≫ (repIso R (SmFtSite.empty S)).inv ≫
          (maps R).map (initial.to ((rep S).obj (SmFtSite.empty S))).op ≫
            (t.uniqueUpToIso stdSimplex.isTerminalObj₀).hom :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [e']
    infer_instance
  exact (isWeaklyContractible_iff_isWeakHomotopyEquivalence _).2 this

/-! ## Two open subschemes -/

/-- Descent for a distinguished square with empty corner `W = U ×_X V`. -/
theorem IsMotivicFibrant.isWeakHomotopyEquivalence_prod_of_square (hR : IsMotivicFibrant R)
    (D : SmFtSite.DistSquare S) [IsEmpty D.W.obj.left]
    (h : ∀ n : ℕ, HasLiftingProperty
      ((MonoidalCategory.Arrow.pushoutProduct.obj (Arrow.mk (mapCylι (hoPushoutπ D)))).obj
        (Arrow.mk ((const S).map (SSet.boundary.{u} n).ι))).hom (terminal.from R)) :
    IsWeakHomotopyEquivalence (prod.lift (R.map D.j.op) (R.map D.p.op)) := by
  have hK (V : SmFtSite S) : KanComplex (R.obj (op V)) := hR.kanComplex V
  have hR' := kanComplex_maps_rep hK
  have := hR' D.X
  have := hR' D.U
  have := hR' D.V
  have := hR' D.W
  have hf : Fibration ((maps R).map (mapCylι ((rep S).map D.wu)).op) := fibration_map_mapCylι _
  have : KanComplex ((maps R).obj (op (hoPushout D))) := by
    have : Fibration ((maps R).map (hoInr D).op) :=
      have h := (fibration_iff _).1 hf
      (fibration_iff _).2 (MorphismProperty.of_isPullback (isPullback_hoPushout D) h)
    exact isFibrant_of_fibration ((maps R).map (hoInr D).op)
  have h₁ := isWeakHomotopyEquivalence_map_of_lift (hoPushoutπ D) h
  have : KanComplex (⊤_ SSet.{u}) := kanComplex_of_isTerminal terminalIsTerminal
  have hW : IsWeakHomotopyEquivalence (terminal.from ((maps R).obj (op ((rep S).obj D.W)))) := by
    have h₀ := (isWeaklyContractible_iff_isWeakHomotopyEquivalence
      (stdSimplex.isTerminalObj₀.from _)).1 (hR.isWeaklyContractible_empty D.W)
    have e : terminal.from ((maps R).obj (op ((rep S).obj D.W))) = (repIso R D.W).hom ≫
        stdSimplex.isTerminalObj₀.from _ ≫
          ((stdSimplex.isTerminalObj₀ : IsTerminal (Δ[0] : SSet.{u})).uniqueUpToIso
            terminalIsTerminal).hom :=
      Subsingleton.elim _ _
    rw [e]
    infer_instance
  have hr : IsWeakHomotopyEquivalence ((maps R).map (mapCylInr ((rep S).map D.wu)).op) := by
    have h₃ := isWeakHomotopyEquivalence_map_mapCylπ (W := R) ((rep S).map D.wu)
    have : IsWeakHomotopyEquivalence ((maps R).map (mapCylπ ((rep S).map D.wu)).op ≫
        (maps R).map (mapCylInr ((rep S).map D.wu)).op) := by
      rw [map_comp_of_eq _ _ _ (mapCylInr_π _), op_id, CategoryTheory.Functor.map_id]
      infer_instance
    exact .of_precomp ((maps R).map (mapCylπ ((rep S).map D.wu)).op) _
  have h₂ : IsWeakHomotopyEquivalence (prod.lift (hoU R D) (hoV R D)) := by
    refine isWeakHomotopyEquivalence_of_isPullback_of_isPullback (isPullback_hoPushout D)
      (IsPullback.of_hasBinaryProduct' (R.obj (op D.U)) (R.obj (op D.V)))
      (e := (maps R).map (mapCylInr ((rep S).map D.wu)).op ≫ (repIso R D.U).hom)
      (x := terminal.from _) (y := (repIso R D.V).hom) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) ?_ ?_
    · rw [prod.lift_fst]; rfl
    · rw [prod.lift_snd]; rfl
  have e : prod.lift (R.map D.j.op) (R.map D.p.op) =
      (repIso R D.X).inv ≫ (maps R).map (hoPushoutπ D).op ≫ prod.lift (hoU R D) (hoV R D) := by
    refine Limits.prod.hom_ext ?_ ?_
    · rw [prod.lift_fst, Category.assoc, Category.assoc, prod.lift_fst, map_hoPushoutπ_hoU,
        Iso.inv_hom_id_assoc]
    · rw [prod.lift_snd, Category.assoc, Category.assoc, prod.lift_snd, map_hoPushoutπ_hoV,
        Iso.inv_hom_id_assoc]
  rw [e]
  infer_instance

/-- *`R(X) ⟶ R(U) × R(V)` is a weak homotopy equivalence* for a motivically fibrant `R`, when `X` is
the disjoint union of the open subschemes `U` and `V`. -/
theorem IsMotivicFibrant.isWeakHomotopyEquivalence_prod (hR : IsMotivicFibrant R)
    {X U V : SmFtSite S} (j : U ⟶ X) (p : V ⟶ X) [IsOpenImmersion j.hom.left]
    [IsOpenImmersion p.hom.left] (hd : ∀ (a : U.obj.left) (b : V.obj.left),
      j.hom.left a ≠ p.hom.left b)
    (hc : ∀ x : X.obj.left, x ∈ Set.range j.hom.left ∨ x ∈ Set.range p.hom.left) :
    IsWeakHomotopyEquivalence (prod.lift (R.map j.op) (R.map p.op)) := by
  let E := equivSmallModel.{u} (SmFtSite S)
  let X₀ : SmFtSite.Sk S := E.functor.obj X
  let V₀ : SmFtSite.Sk S := E.functor.obj V
  let x : X ≅ (SmFtSite.sk S).obj X₀ := E.unitIso.app X
  let v : V ≅ (SmFtSite.sk S).obj V₀ := E.unitIso.app V
  have hiso {A B : SmFtSite S} (e : A ≅ B) : IsIso e.hom.hom.left :=
    ⟨e.inv.hom.left, congrArg (fun t ↦ t.hom.left) e.hom_inv_id,
      congrArg (fun t ↦ t.hom.left) e.inv_hom_id⟩
  have := hiso x
  have := hiso v
  have := hiso v.symm
  let j₀ : U ⟶ (SmFtSite.sk S).obj X₀ := j ≫ x.hom
  let p₀ : (SmFtSite.sk S).obj V₀ ⟶ (SmFtSite.sk S).obj X₀ := v.inv ≫ p ≫ x.hom
  have hj₀ : IsOpenImmersion j₀.hom.left :=
    inferInstanceAs (IsOpenImmersion (j.hom.left ≫ x.hom.hom.left))
  have hv : IsIso v.inv.hom.left := hiso v.symm
  have hp₀ : IsOpenImmersion p₀.hom.left :=
    inferInstanceAs (IsOpenImmersion (v.inv.hom.left ≫ p.hom.left ≫ x.hom.hom.left))
  let O := j₀.hom.left.opensRange
  let a₀ : U.obj.left ≅ O.toScheme := j₀.hom.left.isoOpensRange
  have ha₀ : a₀.hom ≫ O.ι = j₀.hom.left := j₀.hom.left.isoOpensRange_hom_ι
  have hinj : Function.Injective x.hom.hom.left :=
    (inferInstance : IsOpenImmersion x.hom.hom.left).base_open.injective
  have hd₀ (a : O.toScheme) (b : ((SmFtSite.sk S).obj V₀).obj.left) :
      O.ι a ≠ p₀.hom.left b := by
    intro h
    obtain ⟨a', ha'⟩ : O.ι a ∈ Set.range j₀.hom.left := by
      have : O.ι a ∈ O := by
        rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι]
        exact ⟨a, rfl⟩
      exact this
    exact hd a' (v.inv.hom.left b) (hinj (ha'.trans h))
  have hE : IsEmpty (Limits.pullback (C := Scheme.{u}) O.ι p₀.hom.left) := by
    refine ⟨fun z ↦ hd₀ (pullback.fst (C := Scheme.{u}) O.ι p₀.hom.left z)
      (pullback.snd (C := Scheme.{u}) O.ι p₀.hom.left z) ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]
  have hO : CompactSpace O.toScheme := a₀.schemeIsoToHomeo.compactSpace
  let D₀ : SmFtSite.SmallDistSquare S :=
    { X := X₀
      O := O
      V := V₀
      p := p₀
      isIso := by
        set I := AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal O.ι.opensRange.compl
        refine (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, ⟨fun z ↦ ?_⟩⟩
        have hzO : I.subschemeι z ∉ Set.range j₀.hom.left := by
          have :=
            (Scheme.IdealSheafData.mem_range_subschemeι_vanishingIdeal_opensRange_compl_iff
              O.ι _).1 ⟨z, rfl⟩
          rw [Scheme.Opens.range_ι] at this
          exact this
        obtain ⟨y, hy⟩ : I.subschemeι z ∈ Set.range p₀.hom.left := by
          have hsurj : Function.Surjective x.hom.hom.left := x.hom.hom.left.surjective
          obtain ⟨w, hw⟩ := hsurj (I.subschemeι z)
          rcases hc w with ⟨t, ht⟩ | ⟨t, ht⟩
          · refine (hzO ⟨t, ?_⟩).elim
            rw [← hw, ← ht]
            rfl
          · refine ⟨v.hom.hom.left t, ?_⟩
            rw [← hw, ← ht]
            have : v.hom ≫ p₀ = p ≫ x.hom := by simp [p₀]
            exact congrArg (fun q : V ⟶ (SmFtSite.sk S).obj X₀ ↦ q.hom.left t) this
        obtain ⟨w, -, hw⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback y z hy
        exact ⟨w, hw⟩
      compactSpace_O := hO
      compactSpace_W := inferInstance }
  let D := D₀.toDistSquare
  have hDW : IsEmpty D.W.obj.left := hE
  have h := hR.isWeakHomotopyEquivalence_prod_of_square D fun n ↦
    (motivicFrame S).rlp_JBase hR _ (MorphismProperty.ofHoms.mk (SmallGenIndex.square D₀ n))
  -- comparison of the two squares
  let a : U ≅ D.U :=
    { hom := SmFtSite.homMk a₀.hom (by
        refine (Category.assoc a₀.hom O.ι ((SmFtSite.sk S).obj X₀).obj.hom).symm.trans ?_
        exact (congrArg (· ≫ ((SmFtSite.sk S).obj X₀).obj.hom) ha₀).trans
          (j₀.hom.w.trans (Category.comp_id _)))
      inv := SmFtSite.homMk a₀.inv (by
        refine (Iso.inv_comp_eq a₀).2 (Eq.symm ?_)
        refine (Category.assoc a₀.hom O.ι ((SmFtSite.sk S).obj X₀).obj.hom).symm.trans ?_
        exact (congrArg (· ≫ ((SmFtSite.sk S).obj X₀).obj.hom) ha₀).trans
          (j₀.hom.w.trans (Category.comp_id _)))
      hom_inv_id := SmFtSite.hom_ext a₀.hom_inv_id
      inv_hom_id := SmFtSite.hom_ext a₀.inv_hom_id }
  have haj : a.hom ≫ D.j = j ≫ x.hom := SmFtSite.hom_ext ha₀
  let b : V ≅ D.V :=
    { hom := SmFtSite.homMk v.hom.hom.left (by
        change v.hom.hom.left ≫ p₀.hom.left ≫ _ = _
        have h₁ : p₀.hom.left ≫ ((SmFtSite.sk S).obj X₀).obj.hom =
          ((SmFtSite.sk S).obj V₀).obj.hom := p₀.hom.w.trans (Category.comp_id _)
        exact (congrArg (v.hom.hom.left ≫ ·) h₁).trans (v.hom.hom.w.trans (Category.comp_id _)))
      inv := SmFtSite.homMk v.inv.hom.left (by
        change _ = p₀.hom.left ≫ _
        have h₁ : p₀.hom.left ≫ ((SmFtSite.sk S).obj X₀).obj.hom =
          ((SmFtSite.sk S).obj V₀).obj.hom := p₀.hom.w.trans (Category.comp_id _)
        exact (v.inv.hom.w.trans (Category.comp_id _)).trans h₁.symm)
      hom_inv_id := SmFtSite.hom_ext (congrArg (fun t ↦ t.hom.left) v.hom_inv_id)
      inv_hom_id := SmFtSite.hom_ext (congrArg (fun t ↦ t.hom.left) v.inv_hom_id) }
  have hbp : b.hom ≫ D.p = p ≫ x.hom := by
    have h₁ : v.hom ≫ p₀ = p ≫ x.hom := by simp [p₀]
    exact SmFtSite.hom_ext (congrArg (fun t ↦ t.hom.left) h₁)
  have hK (V : SmFtSite S) : KanComplex (R.obj (op V)) := hR.kanComplex V
  have : IsIso (R.map a.hom.op) := (R.mapIso a.op).isIso_hom
  have : IsIso (R.map b.hom.op) := (R.mapIso b.op).isIso_hom
  have : IsIso (R.map x.hom.op) := (R.mapIso x.op).isIso_hom
  refine isWeakHomotopyEquivalence_prodLift_of_iso (R.map x.hom.op) _ _ _ _ (R.map a.hom.op)
    (R.map b.hom.op) ?_ ?_ h
  · exact (R.map_comp _ _).symm.trans ((congrArg (fun t ↦ R.map t.op) haj.symm).trans
      (R.map_comp _ _))
  · exact (R.map_comp _ _).symm.trans ((congrArg (fun t ↦ R.map t.op) hbp.symm).trans
      (R.map_comp _ _))

/-! ## Finite families -/

/-- *A disjoint union of open subschemes* `j i : Y i ⟶ X` of an object of the site. -/
structure IsDisjointCover {ι : Type u} {X : SmFtSite S} {Y : ι → SmFtSite S}
    (j : ∀ i, Y i ⟶ X) : Prop where
  isOpenImmersion (i : ι) : IsOpenImmersion (j i).hom.left
  eq_of_eq {i i' : ι} (a : (Y i).obj.left) (b : (Y i').obj.left) :
    (j i).hom.left a = (j i').hom.left b → i = i'
  exists_eq (x : X.obj.left) : ∃ i, x ∈ Set.range (j i).hom.left

/-- *`R(X) ⟶ ∏ R(Y i)` is a weak homotopy equivalence* for a motivically fibrant `R`, when `X` is
the disjoint union of finitely many open subschemes `Y i`. -/
theorem IsMotivicFibrant.isWeakHomotopyEquivalence_pi (hR : IsMotivicFibrant R) (ι : Type u)
    [Finite ι] : ∀ {X : SmFtSite S} {Y : ι → SmFtSite S} (j : ∀ i, Y i ⟶ X), IsDisjointCover j →
      KanComplex (∏ᶜ fun i ↦ R.obj (op (Y i))) ∧
        IsWeakHomotopyEquivalence (Pi.lift fun i ↦ R.map (j i).op) := by
  have hK (V : SmFtSite S) : KanComplex (R.obj (op V)) := hR.kanComplex V
  induction ι using Finite.induction_empty_option with
  | @of_equiv α β e ih =>
    intro X Y j h
    obtain ⟨h₁, h₂⟩ := ih (Y := fun i ↦ Y (e i)) (fun i ↦ j (e i))
      { isOpenImmersion i := h.isOpenImmersion _
        eq_of_eq a b hab := e.injective (h.eq_of_eq a b hab)
        exists_eq x := by
          obtain ⟨i, hi⟩ := h.exists_eq x
          obtain ⟨i, rfl⟩ := e.surjective i
          exact ⟨i, hi⟩ }
    let r : (∏ᶜ fun i ↦ R.obj (op (Y (e i)))) ≅ ∏ᶜ fun i ↦ R.obj (op (Y i)) :=
      Pi.reindex e fun i ↦ R.obj (op (Y i))
    have hr : IsFibrant (∏ᶜ fun i ↦ R.obj (op (Y i))) := by
      have : Fibration r.inv := inferInstance
      exact isFibrant_of_fibration r.inv
    refine ⟨hr, ?_⟩
    have e' : (Pi.lift fun i ↦ R.map (j i).op) = (Pi.lift fun i ↦ R.map (j (e i)).op) ≫ r.hom := by
      rw [← Iso.comp_inv_eq]
      refine Pi.hom_ext _ _ fun i ↦ (Category.assoc _ _ _).trans ?_
      exact (congrArg (_ ≫ ·) (Pi.reindex_inv_π e (fun i ↦ R.obj (op (Y i))) i)).trans
        ((limit.lift_π _ _).trans
          (limit.lift_π (Fan.mk _ fun i ↦ R.map (j (e i)).op) (Discrete.mk i)).symm)
    rw [e']
    infer_instance
  | h_empty =>
    intro X Y j h
    have hX : IsEmpty X.obj.left := ⟨fun x ↦ (h.exists_eq x).choose.elim⟩
    have hT : IsTerminal (∏ᶜ fun i ↦ R.obj (op (Y i))) :=
      IsTerminal.ofUniqueHom (fun _ ↦ Pi.lift fun i ↦ i.elim)
        fun _ _ ↦ Pi.hom_ext _ _ fun i ↦ i.elim
    refine ⟨kanComplex_of_isTerminal hT, ?_⟩
    have h₀ := (isWeaklyContractible_iff_isWeakHomotopyEquivalence
      (stdSimplex.isTerminalObj₀.from _)).1 (hR.isWeaklyContractible_empty X)
    have e : (Pi.lift fun i ↦ R.map (j i).op) = stdSimplex.isTerminalObj₀.from _ ≫
        ((stdSimplex.isTerminalObj₀ : IsTerminal (Δ[0] : SSet.{u})).uniqueUpToIso hT).hom :=
      hT.hom_ext _ _
    rw [e]
    infer_instance
  | @h_option α _ ih =>
    intro X Y j h
    have ho := h.isOpenImmersion
    -- the union of the members of the family other than the last
    let O : X.obj.left.Opens := ⨆ i, (j (some i)).hom.left.opensRange
    have hO (x : X.obj.left) : x ∈ O ↔ ∃ i, x ∈ Set.range (j (some i)).hom.left :=
      TopologicalSpace.Opens.mem_iSup
    have hcO : CompactSpace O.toScheme := by
      refine isCompact_iff_compactSpace.1 ?_
      have : (O : Set X.obj.left) = ⋃ i, Set.range (j (some i)).hom.left := by
        ext x
        rw [SetLike.mem_coe, hO, Set.mem_iUnion]
      rw [this]
      exact isCompact_iUnion fun i ↦ isCompact_range (j (some i)).hom.left.continuous
    have : O.toScheme.IsSeparated := .of_hom O.ι
    let X' : SmFtSite S := SmFtSite.mk' (O.ι ≫ X.obj.hom)
    let a : X' ⟶ X := SmFtSite.homMk O.ι rfl
    have ha : IsOpenImmersion a.hom.left := inferInstanceAs (IsOpenImmersion O.ι)
    have hr (i : α) : Set.range (j (some i)).hom.left ⊆ Set.range a.hom.left := by
      change _ ⊆ Set.range O.ι
      rw [Scheme.Opens.range_ι]
      exact fun x hx ↦ (hO x).2 ⟨i, hx⟩
    let b (i : α) : Y (some i) ⟶ X' :=
      SmFtSite.homMk (IsOpenImmersion.lift a.hom.left (j (some i)).hom.left (hr i)) (by
        have h₁ : IsOpenImmersion.lift a.hom.left (j (some i)).hom.left (hr i) ≫ a.hom.left =
          (j (some i)).hom.left := IsOpenImmersion.lift_fac _ _ _
        refine Eq.trans (Category.assoc _ _ _).symm ?_
        exact (congrArg (· ≫ X.obj.hom) h₁).trans ((j (some i)).hom.w.trans (Category.comp_id _)))
    have hb (i : α) : b i ≫ a = j (some i) := SmFtSite.hom_ext (IsOpenImmersion.lift_fac _ _ _)
    have hb' (i : α) (y : (Y (some i)).obj.left) :
        a.hom.left ((b i).hom.left y) = (j (some i)).hom.left y :=
      congrArg (fun t ↦ t.hom.left y) (hb i)
    obtain ⟨h₁, h₂⟩ := ih b
      { isOpenImmersion i := by
          have : IsOpenImmersion ((b i).hom.left ≫ a.hom.left) := by
            have e : (b i).hom.left ≫ a.hom.left = (j (some i)).hom.left :=
              congrArg (fun t ↦ t.hom.left) (hb i)
            rw [e]
            exact ho _
          exact IsOpenImmersion.of_comp _ a.hom.left
        eq_of_eq {i i'} y z hyz := Option.some_injective _ (h.eq_of_eq y z (by
          rw [← hb', ← hb', hyz]))
        exists_eq x := by
          have hx : a.hom.left x ∈ O := by
            have : a.hom.left x ∈ Set.range O.ι := ⟨x, rfl⟩
            rwa [Scheme.Opens.range_ι] at this
          obtain ⟨i, y, hy⟩ := (hO _).1 hx
          exact ⟨i, y, ha.base_open.injective ((hb' i y).trans hy)⟩ }
    have hp : IsWeakHomotopyEquivalence (prod.lift (R.map a.op) (R.map (j none).op)) := by
      refine hR.isWeakHomotopyEquivalence_prod a (j none) (fun y z hyz ↦ ?_) fun x ↦ ?_
      · have hx : a.hom.left y ∈ O := by
          have : a.hom.left y ∈ Set.range O.ι := ⟨y, rfl⟩
          rwa [Scheme.Opens.range_ι] at this
        obtain ⟨i, y', hy'⟩ := (hO _).1 hx
        exact Option.some_ne_none i (h.eq_of_eq y' z (hy'.trans hyz))
      · obtain ⟨i, hi⟩ := h.exists_eq x
        cases i with
        | none => exact Or.inr hi
        | some i => exact Or.inl (hr i hi)
    have hk : KanComplex (∏ᶜ fun i ↦ R.obj (op (Y i))) := by
      have : KanComplex (⊤_ SSet.{u}) := kanComplex_of_isTerminal terminalIsTerminal
      have h₃ : Fibration (terminal.from (∏ᶜ fun i ↦ R.obj (op (Y (some i))))) := inferInstance
      have h₄ := (HomotopicalAlgebra.fibration_iff _).1 h₃
      have : Fibration (Pi.π (fun i ↦ R.obj (op (Y i))) none) :=
        (HomotopicalAlgebra.fibration_iff _).2 (MorphismProperty.of_isPullback
          (isPullback_piOption fun i ↦ R.obj (op (Y i))) h₄)
      exact isFibrant_of_fibration (Pi.π (fun i ↦ R.obj (op (Y i))) none)
    refine ⟨hk, isWeakHomotopyEquivalence_piOption (Y := fun i ↦ R.obj (op (Y i))) _ (R.map a.op)
      (fun i ↦ R.map (b i).op) (fun i ↦ ?_) hp h₂⟩
    rw [← R.map_comp, ← op_comp, hb]

end SPsh

end AtlasOfSpheres

end
