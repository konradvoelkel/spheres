import AtlasOfSpheres.Theory.Motivic.A1PiEquivalence
import AtlasOfSpheres.Theory.Motivic.AffinePoints
import AtlasOfSpheres.Theory.Motivic.JoinSmash

/-!
# The punctured plane is the motivic sphere `S^{3,2}`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

* `exists_isA1Equiv_puncturedPlane`: there are a pointed space `M` over `S` and two maps
  `M ⟶ 𝔸² ∖ 0` and `M ⟶ S^{3,2} = S¹ ∧ 𝔾ₘ^{∧2}`, both A¹-equivalences.
* `nonempty_piZigzag_puncturedPlane`: so they have the same motivic homotopy sheaves, of sets and of
  groups.

Here `𝔸² ∖ 0` is the sheaf of pairs of functions that nowhere vanish together (the unit ideal,
locally), pointed at `(1, 0)`.
The space `M` is the homotopy pushout of the Zariski square of the opens `x ≠ 0` and `y ≠ 0`. Its
map to the punctured plane is an A¹-equivalence by excision. The two opens are `𝔾ₘ × 𝔸¹` and
`𝔸¹ × 𝔾ₘ`, so the square is A¹-equivalent to `𝔾ₘ ← 𝔾ₘ × 𝔾ₘ → 𝔾ₘ`, whose homotopy pushout is the
join, and the join collapses onto `S¹ ∧ 𝔾ₘ ∧ 𝔾ₘ` (`JoinSmash.lean`).

## Generality

Every quasi-compact and separated base scheme `S`, so that `𝔸²` is an object of the site.

## References

None was read for this file; the statement is classical (Morel and Voevodsky).
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Simplicial TauCeti
open AlgebraicGeometry SSet

noncomputable section

namespace AtlasOfSpheres

open SPsh MotSpaceFtOn Join Steinberg

namespace PuncturedPlane

variable (S : Scheme.{u}) [CompactSpace S] [S.IsSeparated]

/-! ## The punctured plane as an object of the site -/

/-- The affine plane over `S`. -/
abbrev plane : SmFtSite S := aff S (ULift.{u} (Fin 2))

/-- The coordinates of the plane. -/
abbrev c (i : Fin 2) : Fun (plane S) := crd (ULift.up i)

/-- The union of the opens where a coordinate is invertible. -/
def opens : (plane S).scheme.Opens :=
  (plane S).scheme.basicOpen (c S 0) ⊔ (plane S).scheme.basicOpen (c S 1)

/-- The punctured plane, as a smooth `S`-scheme of finite type. -/
def P : SmFtSite S :=
  haveI : CompactSpace (opens S) := isCompact_iff_compactSpace.mp
    ((isCompact_basicOpen _ isCompact_univ _).union (isCompact_basicOpen _ isCompact_univ _))
  haveI : (opens S : Scheme).IsSeparated := .of_hom (opens S).ι
  SmFtSite.mk' ((opens S).ι ≫ (plane S).str)

/-- The inclusion of the punctured plane in the plane. -/
def incl : P S ⟶ plane S := SmFtSite.homMk (opens S).ι rfl

instance : IsOpenImmersion (incl S).hom.left := inferInstanceAs (IsOpenImmersion (opens S).ι)

lemma incl_cancel {U : SmFtSite S} {g g' : U ⟶ P S} (h : g ≫ incl S = g' ≫ incl S) : g = g' :=
  SmFtSite.hom_ext ((cancel_mono (incl S).hom.left).1 (congrArg (fun t ↦ t.hom.left) h))

/-- The coordinates on the punctured plane. -/
abbrev x (i : Fin 2) : Fun (P S) := pull (incl S) (c S i)

variable {S}

lemma preimage_opens {U : SmFtSite S} (g : U ⟶ plane S) :
    g.hom.left ⁻¹ᵁ opens S =
      U.scheme.basicOpen (pull g (c S 0)) ⊔ U.scheme.basicOpen (pull g (c S 1)) := by
  rw [opens, Scheme.Hom.preimage_sup, Scheme.preimage_basicOpen_top,
    Scheme.preimage_basicOpen_top]
  rfl

/-- The coordinates of a point of the punctured plane generate the unit ideal. -/
lemma sup_x {U : SmFtSite S} (g : U ⟶ P S) :
    U.scheme.basicOpen (pull g (x S 0)) ⊔ U.scheme.basicOpen (pull g (x S 1)) = ⊤ := by
  have e := preimage_opens (g ≫ incl S)
  rw [pull_comp, pull_comp] at e
  rw [← e]
  refine top_le_iff.1 fun p _ ↦ ?_
  have h : (incl S).hom.left (g.hom.left p) ∈ (opens S).ι.opensRange := ⟨g.hom.left p, rfl⟩
  rw [Scheme.Opens.opensRange_ι] at h
  exact h

/-- The point of the punctured plane with coordinates that generate the unit ideal. -/
def pt {U : SmFtSite S} (v : Fin 2 → Fun U)
    (h : U.scheme.basicOpen (v 0) ⊔ U.scheme.basicOpen (v 1) = ⊤) : U ⟶ P S :=
  let g : U ⟶ plane S := affPt fun i ↦ v i.down
  SmFtSite.homMk (IsOpenImmersion.lift (incl S).hom.left g.hom.left (by
      rintro _ ⟨p, rfl⟩
      have hp : p ∈ g.hom.left ⁻¹ᵁ opens S := by
        rw [preimage_opens]
        simp only [g, c, pull_affPt]
        rw [h]
        trivial
      change g.hom.left p ∈ Set.range (opens S).ι
      rw [Scheme.Opens.range_ι]
      exact hp))
    ((IsOpenImmersion.lift_fac_assoc _ _ _ _).trans (MorphismProperty.Over.w g.hom))

lemma pt_incl {U : SmFtSite S} (v : Fin 2 → Fun U) (h) :
    pt v h ≫ incl S = affPt fun i : ULift.{u} (Fin 2) ↦ v i.down :=
  SmFtSite.hom_ext (IsOpenImmersion.lift_fac _ _ _)

@[simp]
lemma pull_pt {U : SmFtSite S} (v : Fin 2 → Fun U) (h) (i : Fin 2) : pull (pt v h) (x S i) = v i := by
  rw [← pull_comp, pt_incl]
  exact pull_affPt _ _

/-- A map to the punctured plane is determined by its coordinates. -/
lemma P_ext {U : SmFtSite S} {g g' : U ⟶ P S} (h : ∀ i, pull g (x S i) = pull g' (x S i)) :
    g = g' := by
  refine incl_cancel S (aff_ext fun ⟨i⟩ ↦ ?_)
  rw [pull_comp, pull_comp]
  exact h i

/-! ## The Zariski square -/

variable (S)

lemma sup_x_top : (P S).scheme.basicOpen (x S 0) ⊔ (P S).scheme.basicOpen (x S 1) = ⊤ := by
  have h := sup_x (𝟙 (P S))
  rwa [pull_id, pull_id] at h

open TauCeti.AlgebraicGeometry.Scheme in
/-- The square of the opens where a coordinate is invertible. -/
def square : SmFtSite.DistSquare S :=
  let Q := ElementaryDistinguishedSquare.ofZariski ((P S).scheme.basicOpen (x S 0))
    ((P S).scheme.basicOpen (x S 1)) (sup_x_top S)
  haveI : CompactSpace Q.U := inferInstanceAs (CompactSpace (away (P S) (x S 0)).scheme)
  haveI : CompactSpace Q.V := inferInstanceAs (CompactSpace (away (P S) (x S 1)).scheme)
  haveI : Q.V.IsSeparated := inferInstanceAs ((away (P S) (x S 1)).scheme.IsSeparated)
  haveI : Q.U.IsSeparated := inferInstanceAs ((away (P S) (x S 0)).scheme.IsSeparated)
  haveI : QuasiCompact Q.j := quasiCompact_of_compactSpace _
  haveI : CompactSpace (Limits.pullback (C := Scheme.{u}) Q.j Q.p) :=
    QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.snd (C := Scheme.{u}) Q.j Q.p)
  { X := P S, Q := Q }

instance : IsOpenImmersion (square S).p.hom.left :=
  inferInstanceAs (IsOpenImmersion ((P S).scheme.basicOpen (x S 1)).ι)

/-! ## `𝔾ₘ` -/

/-- `𝔾ₘ`, as the pointed presheaf of points over the smooth `S`-schemes of finite type. -/
def A : (SmFtSite S)ᵒᵖ ⥤ Pointed.{u} := (SmFtSite.toSm S).op ⋙ pointedYoneda (gmSm S) (gmOne S)

/-- The multiplicative group over `S`, as an object of the site. -/
abbrev G : SmFtSite S := (base S).gmProdObj

/-- The coordinate of `𝔾ₘ`. -/
def t : (Fun (G S))ˣ := gmTautUnit (base S).str

variable {S}

/-- A map to `𝔾ₘ` is determined by the unit. -/
lemma G_ext {U : SmFtSite S} {g g' : U ⟶ G S}
    (h : unitsMap g.hom.left (t S) = unitsMap g'.hom.left (t S)) : g = g' := by
  refine SmFtSite.hom_ext (gmProd_ext h ?_)
  have w (g : U ⟶ G S) : g.hom.left ≫ pullback.snd (gmScheme S).hom (base S).str = U.str :=
    (congrArg (g.hom.left ≫ ·) (Category.comp_id _).symm).trans (MorphismProperty.Over.w g.hom)
  exact (w g).trans (w g').symm

/-- The invertible function of a point of `𝔾ₘ`. -/
abbrev val (V : (SmFtSite S)ᵒᵖ) (a : ((A S).obj V).X) : Γ(V.unop.scheme, ⊤)ˣ :=
  gmPointsEquiv V.unop a

/-- The point of `𝔾ₘ` of an invertible function. -/
abbrev ofUnit (V : (SmFtSite S)ᵒᵖ) (v : Γ(V.unop.scheme, ⊤)ˣ) : ((A S).obj V).X :=
  (gmPointsEquiv V.unop).symm v

lemma ofUnit_one (V : (SmFtSite S)ᵒᵖ) : ofUnit (S := S) V 1 = ((A S).obj V).point := by
  refine (gmPointsEquiv V.unop).symm_apply_eq.2 ?_
  exact ((gmVertexIso S).point (op V.unop)).symm

lemma ofUnit_map {V W : (SmFtSite S)ᵒᵖ} (f : V ⟶ W) (v : Γ(V.unop.scheme, ⊤)ˣ) :
    ofUnit W (unitsMap f.unop.hom.left v) = ((A S).map f).toFun (ofUnit V v) := by
  refine (gmPointsEquiv W.unop).symm_apply_eq.2 ?_
  have h := (gmVertexIso S).naturality f (ofUnit V v)
  exact (congrArg (unitsMap f.unop.hom.left) ((gmPointsEquiv V.unop).apply_symm_apply v)).symm.trans
    h.symm

/-- The map of presheaves to `𝔾ₘ` given by an invertible function on `X`. -/
def unitMap (X : SmFtSite S) (f : (Fun X)ˣ) : (rep S).obj X ⟶ disc (A S) where
  app V :=
    { app := fun _ ↦ TypeCat.ofHom fun h : V.unop ⟶ X ↦ ofUnit V (unitsMap h.hom.left f)
      naturality := fun _ _ _ ↦ rfl }
  naturality V W g := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun h : V.unop ⟶ X ↦ ?_)
    change ofUnit W (unitsMap (g.unop ≫ h).hom.left f) =
      ((A S).map g).toFun (ofUnit V (unitsMap h.hom.left f))
    rw [← ofUnit_map]
    exact congrArg (ofUnit W) (unitsMap_comp g.unop.hom.left h.hom.left f)

/-! ## The two opens are `𝔾ₘ × 𝔸¹` -/

/-- **The projection of the affine line is an A¹-equivalence**, on representatives. -/
lemma isA1Equiv_affineLine (U₀ : SmFtSite.Sk S) :
    IsA1Equiv ((rep S).map ((SmFtSite.sk S).obj U₀).affineLineπ) := by
  let s := (rep S).map ((SmFtSite.sk S).obj U₀).affineLineπ
  have llp : (motivicJ S).rlp.llp (mapCylι s) := by
    intro X Y p hp
    have gen : HasLiftingProperty (SPsh.gen (SmallGenIndex.affineLine U₀ 0).toGenIndex).hom p :=
      (motivicJBase_le S).trans (MorphismProperty.le_llp_rlp (motivicJ S))
        _ (MorphismProperty.ofHoms.mk (f := fun g : (motivicFrame S).Gen ↦
          ((motivicFrame S).gen g).hom) (SmallGenIndex.affineLine U₀ 0)) _ hp
    exact hasLiftingProperty_of_pushoutProduct_boundary_zero _ p gen
  change IsA1Equiv s
  rw [← mapCylι_π s]
  exact (isA1Equiv_of_llp llp).comp
    (isA1Equiv_of_objectwise _ (isWeakHomotopyEquivalence_mapCylπ _))

/-- **A coordinate is an A¹-equivalence** from the open where it is invertible to `𝔾ₘ`: the open
is `𝔾ₘ × 𝔸¹`. -/
theorem isA1Equiv_unitMap (i j : Fin 2) (hij : i ≠ j) (f : (Fun (away (P S) (x S i)))ˣ)
    (hf : (f : Fun (away (P S) (x S i))) = pull (awayι (P S) (x S i)) (x S i)) :
    IsA1Equiv (unitMap (away (P S) (x S i)) f) := by
  let U := away (P S) (x S i)
  let y : Fun U := pull (awayι (P S) (x S i)) (x S j)
  let U₀ : SmFtSite.Sk S := (equivSmallModel (SmFtSite S)).functor.obj (G S)
  let G' := (SmFtSite.sk S).obj U₀
  let ι : G' ≅ G S := ((equivSmallModel (SmFtSite S)).unitIso.app (G S)).symm
  -- `U ⟶ 𝔾ₘ × 𝔸¹`: the unit and the other coordinate
  let γ : U ⟶ G' := gmLift f (toBase S U) ≫ ι.inv
  let e : U ⟶ G'.affineLine :=
    SmFtSite.homMk (AffineSpace.homOfVector γ.hom.left fun _ ↦ y)
      ((AffineSpace.homOfVector_over_assoc _ _ _).trans (MorphismProperty.Over.w γ.hom))
  have eπ : e ≫ G'.affineLineπ = γ := SmFtSite.hom_ext (AffineSpace.homOfVector_over _ _)
  have ey : pull e (lineCrd G') = y := AffineSpace.homOfVector_appTop_coord _ _ _
  -- the inverse
  let w : Fun G'.affineLine := pull (G'.affineLineπ ≫ ι.hom) (t S : Fun (G S))
  have hw : IsUnit w := (t S).isUnit.map _
  let z : Fun G'.affineLine := lineCrd G'
  let v : Fin 2 → Fun G'.affineLine := fun k ↦ if k = i then w else z
  have hvi : v i = w := ite_eq_left rfl
  have hvj : v j = z := ite_eq_right hij.symm
  have hv : G'.affineLine.scheme.basicOpen (v 0) ⊔ G'.affineLine.scheme.basicOpen (v 1) = ⊤ := by
    have top : G'.affineLine.scheme.basicOpen (v i) = ⊤ := by
      rw [hvi]
      exact Scheme.basicOpen_of_isUnit _ hw
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [top, top_sup_eq]
    · rw [top, sup_top_eq]
  let d : G'.affineLine ⟶ U := awayLift (pt v hv) (x S i) (by rw [pull_pt, hvi]; exact hw)
  have dι : d ≫ awayι (P S) (x S i) = pt v hv := awayLift_ι _ _ _
  have dx : pull d (pull (awayι (P S) (x S i)) (x S i)) = w := by
    rw [← pull_comp, dι, pull_pt, hvi]
  have dy : pull d y = z := by
    rw [← pull_comp, dι, pull_pt, hvj]
  have ed : e ≫ d = 𝟙 U := by
    refine away_ext (P_ext fun k ↦ ?_)
    have key : pull (e ≫ d) (pull (awayι (P S) (x S i)) (x S i)) =
        pull (awayι (P S) (x S i)) (x S i) := by
      rw [pull_comp, dx]
      change pull e (pull (G'.affineLineπ ≫ ι.hom) (t S : Fun (G S))) = _
      rw [← pull_comp, ← Category.assoc, eπ]
      have : γ ≫ ι.hom = gmLift f (toBase S U) := by
        rw [Category.assoc, ι.inv_hom_id, Category.comp_id]
      rw [this, ← hf]
      exact congrArg Units.val (unitsMap_gmLift f (toBase S U))
    have other : pull (e ≫ d) y = y := by rw [pull_comp, dy, ey]
    rw [Category.id_comp, pull_comp (e ≫ d)]
    obtain rfl | rfl : k = i ∨ k = j := by omega
    exacts [key, other]
  have de : d ≫ e = 𝟙 _ := by
    have hπ : (d ≫ e) ≫ G'.affineLineπ = G'.affineLineπ := by
      rw [Category.assoc, eπ, ← cancel_mono ι.hom]
      refine G_ext ?_
      have : (d ≫ γ) ≫ ι.hom = d ≫ gmLift f (toBase S U) := by
        rw [Category.assoc, Category.assoc, ι.inv_hom_id, Category.comp_id]
      rw [this]
      refine Units.ext ?_
      change pull (d ≫ gmLift f (toBase S U)) (t S : Fun (G S)) = w
      rw [pull_comp]
      have e₁ : pull (gmLift f (toBase S U)) (t S : Fun (G S)) = f :=
        congrArg Units.val (unitsMap_gmLift f (toBase S U))
      rw [e₁, hf, dx]
    refine SmFtSite.hom_ext (AffineSpace.hom_ext
      (congrArg (fun m ↦ m.hom.left) (hπ.trans (Category.id_comp _).symm)) fun k ↦ ?_)
    change pull (d ≫ e) (lineCrd G') = pull (𝟙 _) (lineCrd G')
    rw [pull_comp, ey, dy, pull_id]
  let E : U ≅ G'.affineLine := ⟨e, d, ed, de⟩
  -- the unit map is the projection, up to isomorphisms
  let τ := unitMap (G S) (t S)
  have : IsIso τ := by
    have : ∀ V, IsIso (τ.app V) := fun V ↦ by
      have : ∀ n, IsIso ((τ.app V).app n) := fun n ↦ by
        refine (isIso_iff_bijective _).2 ⟨fun a b h ↦ ?_, fun q ↦ ?_⟩
        · exact G_ext ((gmPointsEquiv V.unop).symm.injective h)
        · refine ⟨gmLift (val V q) (toBase S V.unop), ?_⟩
          change ofUnit V (unitsMap (gmLift (val V q) (toBase S V.unop)).hom.left (t S)) = q
          rw [show unitsMap (gmLift (val V q) (toBase S V.unop)).hom.left (t S) = val V q from
            unitsMap_gmLift (val V q) (toBase S V.unop)]
          exact (gmPointsEquiv V.unop).symm_apply_apply q
      exact NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  have hfac : unitMap U f = (rep S).map (E.hom ≫ G'.affineLineπ ≫ ι.hom) ≫ τ := by
    have hg : E.hom ≫ G'.affineLineπ ≫ ι.hom = gmLift f (toBase S U) := by
      change e ≫ G'.affineLineπ ≫ ι.hom = _
      rw [← Category.assoc, eπ, Category.assoc, ι.inv_hom_id, Category.comp_id]
    rw [hg]
    refine NatTrans.ext (funext fun V ↦ NatTrans.ext (funext fun n ↦
      ConcreteCategory.hom_ext _ _ fun h : V.unop ⟶ U ↦ ?_))
    change ofUnit V (unitsMap h.hom.left f) =
      ofUnit V (unitsMap (h ≫ gmLift f (toBase S U)).hom.left (t S))
    refine congrArg (ofUnit V) ?_
    refine Eq.symm ((unitsMap_comp h.hom.left (gmLift f (toBase S U)).hom.left (t S)).trans ?_)
    exact congrArg (unitsMap h.hom.left) (unitsMap_gmLift f (toBase S U))
  rw [hfac, Functor.map_comp, Functor.map_comp]
  exact ((isA1Equiv_of_isIso ((rep S).mapIso E).hom).comp
    ((isA1Equiv_affineLine U₀).comp (isA1Equiv_of_isIso ((rep S).mapIso ι).hom))).comp
    (isA1Equiv_of_isIso τ)

/-! ## The punctured plane as a representable presheaf -/

variable (S) in
/-- The points of `P` are the pairs of functions that generate the unit ideal. -/
def repToPunctured :
    (rep S).obj (P S) ⟶ (MotSpaceFtOn.forget S).obj (puncturedSpace S (0 : Fin 2)) where
  app V :=
    { app := fun _ ↦ TypeCat.ofHom fun g : V.unop ⟶ P S ↦
        (⟨fun i ↦ pull g (x S i), by
          exact top_le_iff.1 ((sup_x g).ge.trans
            (sup_le (le_iSup (fun i ↦ V.unop.scheme.basicOpen (pull g (x S i))) 0)
              (le_iSup (fun i ↦ V.unop.scheme.basicOpen (pull g (x S i))) 1)))⟩ : {f : Fin 2 → Γ(V.unop.scheme, ⊤) //
            ⨆ i, V.unop.scheme.basicOpen (f i) = ⊤})
      naturality := fun _ _ _ ↦ rfl }
  naturality V W h := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun g : V.unop ⟶ P S ↦
      Subtype.ext (funext fun i ↦ ?_))
    exact pull_comp h.unop g (x S i)

instance isIso_repToPunctured : IsIso (repToPunctured S) := by
  have : ∀ V, IsIso ((repToPunctured S).app V) := fun V ↦ by
    have : ∀ n, IsIso (((repToPunctured S).app V).app n) := fun n ↦ by
      refine (isIso_iff_bijective _).2 ⟨fun g g' h ↦ P_ext fun i ↦ ?_, fun f ↦ ?_⟩
      · exact congrFun (congrArg (fun z : {f : Fin 2 → Γ(V.unop.scheme, ⊤) //
          ⨆ i, V.unop.scheme.basicOpen (f i) = ⊤} ↦ z.1) h) i
      · let f' : {f : Fin 2 → Γ(V.unop.scheme, ⊤) //
          ⨆ i, V.unop.scheme.basicOpen (f i) = ⊤} := f
        have h : V.unop.scheme.basicOpen (f'.1 0) ⊔ V.unop.scheme.basicOpen (f'.1 1) = ⊤ := by
          refine top_le_iff.1 (f'.2.ge.trans (iSup_le fun i ↦ ?_))
          obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
          exacts [le_sup_left, le_sup_right]
        exact ⟨pt f'.1 h, Subtype.ext (funext fun i ↦ pull_pt f'.1 h i)⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-! ## The square and the join -/

variable (S) in
/-- The first coordinate, a unit on the open where it is invertible. -/
def uX : (Fun (away (P S) (x S 0)))ˣ := (isUnit_pull_awayι (P S) (x S 0)).unit

variable (S) in
/-- The second coordinate, a unit on the open where it is invertible. -/
def uY : (Fun (away (P S) (x S 1)))ˣ := (isUnit_pull_awayι (P S) (x S 1)).unit

variable (S) in
/-- The coordinate `x`, as a map from the first open to `𝔾ₘ`. -/
abbrev mX : (rep S).obj (square S).U ⟶ disc (A S) := unitMap (away (P S) (x S 0)) (uX S)

variable (S) in
/-- The coordinate `y`, as a map from the second open to `𝔾ₘ`. -/
abbrev mY : (rep S).obj (square S).V ⟶ disc (A S) := unitMap (away (P S) (x S 1)) (uY S)

variable (S) in
/-- `x` on the intersection. -/
abbrev q₁ : (rep S).obj (square S).W ⟶ disc (A S) := (rep S).map (square S).wu ≫ mX S

variable (S) in
/-- `y` on the intersection. -/
abbrev q₂ : (rep S).obj (square S).W ⟶ disc (A S) := (rep S).map (square S).wv ≫ mY S

/-- A map to the first open is determined by its coordinates. -/
lemma U_ext {V : SmFtSite S} {g g' : V ⟶ (square S).U}
    (h : ∀ i, pull (g ≫ (square S).j) (x S i) = pull (g' ≫ (square S).j) (x S i)) : g = g' :=
  away_ext (X := P S) (f := x S 0) (P_ext h)

/-- **On the intersection, the two coordinates are all there is**: it is `𝔾ₘ × 𝔾ₘ`. -/
lemma bijective_q (V : (SmFtSite S)ᵒᵖ) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective fun h : V.unop ⟶ (square S).W ↦
      ((((q₁ S).app V).app n h : ((A S).obj V).X),
        (((q₂ S).app V).app n h : ((A S).obj V).X)) := by
  have val₁ (h : V.unop ⟶ (square S).W) : (unitsMap (h ≫ (square S).wu).hom.left (uX S)).val =
      pull (h ≫ (square S).wu ≫ (square S).j) (x S 0) := by
    change pull (h ≫ (square S).wu) (pull (awayι (P S) (x S 0)) (x S 0)) = _
    exact ((pull_comp (h ≫ (square S).wu) (awayι (P S) (x S 0)) (x S 0)).symm.trans
      (congrArg (fun m ↦ pull m (x S 0)) (Category.assoc _ _ _)))
  have val₂ (h : V.unop ⟶ (square S).W) : (unitsMap (h ≫ (square S).wv).hom.left (uY S)).val =
      pull (h ≫ (square S).wv ≫ (square S).p) (x S 1) := by
    change pull (h ≫ (square S).wv) (pull (awayι (P S) (x S 1)) (x S 1)) = _
    exact ((pull_comp (h ≫ (square S).wv) (awayι (P S) (x S 1)) (x S 1)).symm.trans
      (congrArg (fun m ↦ pull m (x S 1)) (Category.assoc _ _ _)))
  constructor
  · intro h h' e
    have e₁ : (unitsMap (h ≫ (square S).wu).hom.left (uX S)).val =
        (unitsMap (h' ≫ (square S).wu).hom.left (uX S)).val :=
      congrArg Units.val ((gmPointsEquiv V.unop).symm.injective (congrArg Prod.fst e))
    have e₂ : (unitsMap (h ≫ (square S).wv).hom.left (uY S)).val =
        (unitsMap (h' ≫ (square S).wv).hom.left (uY S)).val :=
      congrArg Units.val ((gmPointsEquiv V.unop).symm.injective (congrArg Prod.snd e))
    rw [val₁, val₁] at e₁
    rw [val₂, val₂, ← (square S).comm] at e₂
    have hj : (h ≫ (square S).wu) ≫ (square S).j = (h' ≫ (square S).wu) ≫ (square S).j := by
      refine P_ext fun i ↦ ?_
      rw [Category.assoc, Category.assoc]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      exacts [e₁, e₂]
    have hu : h ≫ (square S).wu = h' ≫ (square S).wu := away_ext (X := P S) (f := x S 0) hj
    have hv : h ≫ (square S).wv = h' ≫ (square S).wv := by
      refine away_ext (X := P S) (f := x S 1) ?_
      change (h ≫ (square S).wv) ≫ (square S).p = (h' ≫ (square S).wv) ≫ (square S).p
      rw [Category.assoc, Category.assoc, ← (square S).comm, ← Category.assoc, ← Category.assoc,
        hu]
    refine SmFtSite.hom_ext (pullback.hom_ext ?_ ?_)
    exacts [congrArg (fun t ↦ t.hom.left) hu, congrArg (fun t ↦ t.hom.left) hv]
  · rintro ⟨a, b⟩
    let v : Fin 2 → Fun V.unop := ![(val V a : Fun V.unop), (val V b : Fun V.unop)]
    have h₀ : v 0 = (val V a : Fun V.unop) := rfl
    have h₁ : v 1 = (val V b : Fun V.unop) := rfl
    have hv : V.unop.scheme.basicOpen (v 0) ⊔ V.unop.scheme.basicOpen (v 1) = ⊤ := by
      rw [h₀, Scheme.basicOpen_of_isUnit _ (val V a).isUnit, top_sup_eq]
    let g := pt v hv
    let gU : V.unop ⟶ (square S).U := awayLift g (x S 0) (by
      change IsUnit (pull (pt v hv) (x S 0))
      rw [pull_pt, h₀]
      exact (val V a).isUnit)
    let gV : V.unop ⟶ (square S).V := awayLift g (x S 1) (by
      change IsUnit (pull (pt v hv) (x S 1))
      rw [pull_pt, h₁]
      exact (val V b).isUnit)
    have hU : gU ≫ (square S).j = g := awayLift_ι _ _ _
    have hV : gV ≫ (square S).p = g := awayLift_ι _ _ _
    let h := interLift (square S) gU gV (hU.trans hV.symm)
    refine ⟨h, Prod.ext ?_ ?_⟩
    · change ofUnit V (unitsMap (h ≫ (square S).wu).hom.left (uX S)) = a
      refine (congrArg (ofUnit V) (Units.ext ?_)).trans ((gmPointsEquiv V.unop).symm_apply_apply a)
      rw [val₁, ← Category.assoc, interLift_wu, hU]
      exact (pull_pt v hv 0).trans h₀
    · change ofUnit V (unitsMap (h ≫ (square S).wv).hom.left (uY S)) = b
      refine (congrArg (ofUnit V) (Units.ext ?_)).trans ((gmPointsEquiv V.unop).symm_apply_apply b)
      rw [val₂, ← Category.assoc, interLift_wv, hV]
      exact (pull_pt v hv 1).trans h₁

variable (S) in
/-- The cylinder part of the join. -/
def cylToJoin : cyl ((rep S).obj (square S).W) ⟶ join (A S) (A S) where
  app V :=
    { app := fun n ↦ TypeCat.ofHom
        fun z : (V.unop ⟶ (square S).W) × (Δ[1] : SSet.{u}).obj n ↦
          (mk (A := A S) (B := A S) (V := V) (((q₁ S).app V).app n z.1)
            (((q₂ S).app V).app n z.1) z.2 : Simplices (A S) (A S) V n)
      naturality := fun n m θ ↦ ConcreteCategory.hom_ext _ _
        fun z : (V.unop ⟶ (square S).W) × (Δ[1] : SSet.{u}).obj n ↦
          (mk_face (A := A S) (B := A S) θ _ _ z.2).symm }
  naturality V W f := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _
      fun z : (V.unop ⟶ (square S).W) × (Δ[1] : SSet.{u}).obj n ↦ ?_)
    have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app ((q₁ S).naturality f) n) z.1
    have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app ((q₂ S).naturality f) n) z.1
    refine Simplices.ext ?_ ?_ rfl
    · refine Eq.trans ?_ (mk_map_fst (A := A S) (B := A S) f _ _ z.2)
      exact congrArg₂ (fun a b ↦ (mk (A := A S) (B := A S) (V := W) a b z.2).1.1) e₁ e₂
    · refine Eq.trans ?_ (mk_map_snd (A := A S) (B := A S) f _ _ z.2)
      exact congrArg₂ (fun a b ↦ (mk (A := A S) (B := A S) (V := W) a b z.2).1.2.1) e₁ e₂

variable (S) in
/-- The first end of the join: `𝔾ₘ`, where `b` is trivial. -/
def leftEnd : disc (A S) ⟶ join (A S) (A S) where
  app V :=
    { app := fun n ↦ TypeCat.ofHom fun a : ((A S).obj V).X ↦
        (mk (A := A S) (B := A S) (V := V) a ((A S).obj V).point (end' 0 n) :
          Simplices (A S) (A S) V n)
      naturality := fun n m θ ↦ ConcreteCategory.hom_ext _ _ fun a : ((A S).obj V).X ↦
        (mk_face (A := A S) (B := A S) θ a _ (end' 0 n)).symm }
  naturality V W f := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _
      fun a : ((A S).obj V).X ↦ ?_)
    refine Simplices.ext ?_ ?_ rfl
    · refine Eq.trans ?_ (mk_map_fst (A := A S) (B := A S) f a _ (end' 0 n))
      rw [map_point (A S) f]
      rfl
    · refine Eq.trans ?_ (mk_map_snd (A := A S) (B := A S) f a _ (end' 0 n))
      rw [map_point (A S) f]
      rfl

variable (S) in
/-- The second end of the join: `𝔾ₘ`, where `a` is trivial. -/
def rightEnd : disc (A S) ⟶ join (A S) (A S) where
  app V :=
    { app := fun n ↦ TypeCat.ofHom fun b : ((A S).obj V).X ↦
        (mk (A := A S) (B := A S) (V := V) ((A S).obj V).point b (end' 1 n) :
          Simplices (A S) (A S) V n)
      naturality := fun n m θ ↦ ConcreteCategory.hom_ext _ _ fun b : ((A S).obj V).X ↦
        (mk_face (A := A S) (B := A S) θ _ b (end' 1 n)).symm }
  naturality V W f := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _
      fun b : ((A S).obj V).X ↦ ?_)
    refine Simplices.ext ?_ ?_ rfl
    · refine Eq.trans ?_ (mk_map_fst (A := A S) (B := A S) f _ b (end' 1 n))
      rw [map_point (A S) f]
      rfl
    · refine Eq.trans ?_ (mk_map_snd (A := A S) (B := A S) f _ b (end' 1 n))
      rw [map_point (A S) f]
      rfl

variable (S) in
/-- The mapping cylinder of `x`, in the join. -/
def mapCylToJoin : mapCyl (q₁ S) ⟶ join (A S) (A S) :=
  pushout.desc (cylToJoin S) (leftEnd S) (by
    refine NatTrans.ext (funext fun V ↦ NatTrans.ext (funext fun n ↦
      ConcreteCategory.hom_ext _ _ fun h : V.unop ⟶ (square S).W ↦ ?_))
    refine Simplices.ext ?_ ?_ rfl
    · rfl
    · change (mk (A := A S) (B := A S) (V := V) _ _ (end' 0 n)).1.2.1 =
        (mk (A := A S) (B := A S) (V := V) _ _ (end' 0 n)).1.2.1
      exact (ite_eq_left (show IsAt (end' 0 n) 0 from rfl)).trans
        (ite_eq_left (show IsAt (end' 0 n) 0 from rfl)).symm)

/-- **The join is the double mapping cylinder** of `𝔾ₘ ← D.W ⟶ 𝔾ₘ`. -/
lemma isPushout_join : IsPushout (mapCylι (q₁ S)) (q₂ S) (mapCylToJoin S) (rightEnd S) := by
  refine (IsPushout.flip (isPushout_of_app fun V n ↦ ?_))
  have cylPO := (isPushout_mapCyl (q₁ S)).map
    ((evaluation _ _).obj V ⋙ (evaluation _ _).obj n)
  have hl (z : (V.unop ⟶ (square S).W) × (Δ[1] : SSet.{u}).obj n) :
      ((mapCylToJoin S).app V).app n (((pushout.inl (cylι ((rep S).obj (square S).W) 1)
        (q₁ S)).app V).app n z) = ((cylToJoin S).app V).app n z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (pushout.inl_desc (cylToJoin S) (leftEnd S) _) V) n) z
  have hr (a : ((A S).obj V).X) :
      ((mapCylToJoin S).app V).app n (((pushout.inr (cylι ((rep S).obj (square S).W) 1)
        (q₁ S)).app V).app n a) = ((leftEnd S).app V).app n a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (pushout.inr_desc (cylToJoin S) (leftEnd S) _) V) n) a
  have mono₀ : Mono (((mapCylι (q₁ S)).app V).app n) := by
    have := mono_mapCylι_app (q₁ S) V
    exact (NatTrans.mono_iff_mono_app _).1 this n
  refine isPushout_types ?_ ?_ ?_ ?_ ?_ ?_
  · intro h
    change ((rightEnd S).app V).app n (((q₂ S).app V).app n h) =
      ((mapCylToJoin S).app V).app n (((mapCylι (q₁ S)).app V).app n h)
    refine Eq.trans ?_ (hl (h, end' 1 n)).symm
    refine Simplices.ext ?_ ?_ rfl
    · exact (ite_eq_left (show IsAt (end' 1 n) 1 from rfl)).trans
        (ite_eq_left (show IsAt (end' 1 n) 1 from rfl)).symm
    · rfl
  · intro a b e
    have e' := congrArg (fun z : Simplices (A S) (A S) V n ↦ z.1.2.1) e
    have v (a : ((A S).obj V).X) : (mk (A := A S) (B := A S) (V := V) ((A S).obj V).point a
        (end' 1 n)).1.2.1 = a :=
      ite_eq_right fun c ↦ not_isAt_both c (show IsAt (end' 1 n) 1 from rfl)
    exact (v a).symm.trans (e'.trans (v b))
  · intro h h' _ e
    exact (mono_iff_injective _).1 mono₀ e
  · intro b m e
    rcases Types.eq_or_eq_of_isPushout cylPO m with ⟨z, rfl⟩ | ⟨a, rfl⟩
    · have e' := e.trans (hl z)
      have hs : z.2 = end' 1 n :=
        (congrArg (fun w : Simplices (A S) (A S) V n ↦ w.1.2.2) e').symm
      refine ⟨z.1, ?_, ?_⟩
      · have h2 := congrArg (fun w : Simplices (A S) (A S) V n ↦ w.1.2.1) e'
        have v (c : ((A S).obj V).X) (d : ((A S).obj V).X) (s) (hs : s = end' 1 n) :
            (mk (A := A S) (B := A S) (V := V) c d s).1.2.1 = d :=
          ite_eq_right fun k ↦ not_isAt_both k hs
        exact ((v _ _ _ rfl).symm.trans (h2.trans (v _ _ _ hs))).symm
      · change ((pushout.inl (cylι ((rep S).obj (square S).W) 1) (q₁ S)).app V).app n
          (z.1, end' 1 n) = _
        rw [← hs]
        rfl
    · have e' := e.trans (hr a)
      have hs : end' 1 n = end' 0 n :=
        congrArg (fun w : Simplices (A S) (A S) V n ↦ w.1.2.2) e'
      exact (not_isAt_both (s := end' 1 n) hs rfl).elim
  · rintro ⟨⟨a, b, s⟩, h0, h1⟩
    by_cases hs1 : IsAt s 1
    · refine .inl ⟨b, Simplices.ext ?_ ?_ hs1.symm⟩
      · exact (ite_eq_left (show IsAt (end' 1 n) 1 from rfl)).trans (h1 hs1).symm
      · exact ite_eq_right fun c ↦ not_isAt_both c (show IsAt (end' 1 n) 1 from rfl)
    by_cases hs0 : IsAt s 0
    · refine .inr ⟨((pushout.inr (cylι ((rep S).obj (square S).W) 1) (q₁ S)).app V).app n a,
        (hr a).trans (Simplices.ext ?_ ?_ hs0.symm)⟩
      · exact ite_eq_right fun c ↦ not_isAt_both (show IsAt (end' 0 n) 0 from rfl) c
      · exact (ite_eq_left (show IsAt (end' 0 n) 0 from rfl)).trans (h0 hs0).symm
    obtain ⟨h, e⟩ := (bijective_q V n).2 (a, b)
    refine .inr ⟨((pushout.inl (cylι ((rep S).obj (square S).W) 1) (q₁ S)).app V).app n (h, s),
      (hl (h, s)).trans (Simplices.ext ?_ ?_ rfl)⟩
    · exact (ite_eq_right hs1).trans (congrArg Prod.fst e)
    · exact (ite_eq_right hs0).trans (congrArg Prod.snd e)
  · intro m m' hm hm' e
    have normal (m : ((mapCyl (q₁ S)).obj V).obj n)
        (hm : m ∉ Set.range (((mapCylι (q₁ S)).app V).app n)) :
        (∃ a, m = ((pushout.inr (cylι ((rep S).obj (square S).W) 1) (q₁ S)).app V).app n a) ∨
        ∃ h s, ¬IsAt s 0 ∧ ¬IsAt s 1 ∧
          m = ((pushout.inl (cylι ((rep S).obj (square S).W) 1) (q₁ S)).app V).app n (h, s) := by
      rcases Types.eq_or_eq_of_isPushout cylPO m with ⟨⟨h, s⟩, rfl⟩ | ⟨a, rfl⟩
      · by_cases hs0 : IsAt s 0
        · refine .inl ⟨((q₁ S).app V).app n h, ?_⟩
          have w := ConcreteCategory.congr_hom cylPO.w h
          rw [hs0]
          exact w
        by_cases hs1 : IsAt s 1
        · refine (hm ⟨h, ?_⟩).elim
          rw [hs1]
          rfl
        exact .inr ⟨h, s, hs0, hs1, rfl⟩
      · exact .inl ⟨a, rfl⟩
    have lv (a : ((A S).obj V).X) : (((leftEnd S).app V).app n a :
        Simplices (A S) (A S) V n).1.1 = a :=
      ite_eq_right fun c ↦ not_isAt_both (show IsAt (end' 0 n) 0 from rfl) c
    rcases normal m hm with ⟨a, rfl⟩ | ⟨h, s, hs0, hs1, rfl⟩ <;>
      rcases normal m' hm' with ⟨a', rfl⟩ | ⟨h', s', hs0', hs1', rfl⟩
    · have e' := congrArg (fun w : Simplices (A S) (A S) V n ↦ w.1.1)
        ((hr a).symm.trans (e.trans (hr a')))
      have : a = a' := (lv a).symm.trans (e'.trans (lv a'))
      rw [this]
    · have e' : end' 0 n = s' := congrArg (fun w : Simplices (A S) (A S) V n ↦ w.1.2.2)
        ((hr a).symm.trans (e.trans (hl (h', s'))))
      exact (hs0' e'.symm).elim
    · have e' : s = end' 0 n := congrArg (fun w : Simplices (A S) (A S) V n ↦ w.1.2.2)
        ((hl (h, s)).symm.trans (e.trans (hr a')))
      exact (hs0 e').elim
    · have e' := (hl (h, s)).symm.trans (e.trans (hl (h', s')))
      have hs : s = s' := congrArg (fun w : Simplices (A S) (A S) V n ↦ w.1.2.2) e'
      have ha := congrArg (fun w : Simplices (A S) (A S) V n ↦ w.1.1) e'
      have hb := congrArg (fun w : Simplices (A S) (A S) V n ↦ w.1.2.1) e'
      subst hs
      have hh : h = h' := (bijective_q V n).1 (Prod.ext
        ((ite_eq_right hs1).symm.trans (ha.trans (ite_eq_right hs1)))
        ((ite_eq_right hs0).symm.trans (hb.trans (ite_eq_right hs0))))
      rw [hh]

/-! ## The base point -/

variable (S) in
/-- The functions `(1, 0)` on `V`. -/
abbrev oneZero (V : SmFtSite S) : Fin 2 → Fun V := Pi.single 0 1

lemma sup_oneZero (V : SmFtSite S) :
    V.scheme.basicOpen (oneZero S V 0) ⊔ V.scheme.basicOpen (oneZero S V 1) = ⊤ := by
  have h : V.scheme.basicOpen (oneZero S V 0) = ⊤ :=
    Scheme.basicOpen_of_isUnit _ (by simp)
  rw [h, top_sup_eq]

variable (S) in
/-- The point `(1, 0)`, in the open where `x` is invertible. -/
def basePt (V : SmFtSite S) : V ⟶ (square S).U :=
  awayLift (pt (oneZero S V) (sup_oneZero V)) (x S 0) (by
    rw [pull_pt]
    simp)

lemma pull_basePt (V : SmFtSite S) (i : Fin 2) :
    pull (basePt S V ≫ (square S).j) (x S i) = oneZero S V i := by
  have h : basePt S V ≫ (square S).j = pt (oneZero S V) (sup_oneZero V) := awayLift_ι _ _ _
  rw [h]
  exact pull_pt _ _ _

lemma comp_basePt {V W : SmFtSite S} (g : W ⟶ V) : g ≫ basePt S V = basePt S W := by
  refine U_ext fun i ↦ ?_
  refine (congrArg (fun m ↦ pull m (x S i)) (Category.assoc _ _ _)).trans
    ((pull_comp g (basePt S V ≫ (square S).j) (x S i)).trans
      ((congrArg (pull g) (pull_basePt V i)).trans (Eq.trans ?_ (pull_basePt W i).symm)))
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact map_one (pull g)
  · exact map_zero (pull g)

variable (S) in
/-- The base point of the representable presheaf of the first open. -/
def baseU : ((rep S).obj (square S).U).BasePoint where
  pt V := basePt S V.unop
  map_pt f := comp_basePt f.unop

variable (S) in
/-- The first open, in the homotopy pushout of the square. -/
def uToHoPushout : (rep S).obj (square S).U ⟶ hoPushout (square S) :=
  pushout.inr (cylι ((rep S).obj (square S).W) 1) ((rep S).map (square S).wu) ≫
    pushout.inl (mapCylι ((rep S).map (square S).wu)) ((rep S).map (square S).wv)

/-! ## The theorem -/

/-- Removing the two units of `S¹ ∧ 𝔾ₘ^{∧2}` is natural. -/
lemma unit_naturality {C : Type*} [Category C] [MonoidalCategory C] (K : C) {X X' Y Y' : C}
    (u : X ⟶ X') (v : Y ⟶ Y') :
    (𝟙 (K ⊗ 𝟙_ C) ⊗ₘ ((𝟙 (𝟙_ C) ⊗ₘ u) ⊗ₘ v)) ≫ ((ρ_ K).hom ⊗ₘ ((λ_ X').hom ⊗ₘ 𝟙 Y')) =
      ((ρ_ K).hom ⊗ₘ ((λ_ X).hom ⊗ₘ 𝟙 Y)) ≫ (𝟙 K ⊗ₘ (u ⊗ₘ v)) := by
  simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [id_tensorHom, leftUnitor_naturality]

variable (S) in
/-- `S¹ ∧ 𝔾ₘ^{∧2}`, as the atlas writes it, is `S¹ ∧ (𝔾ₘ ∧ 𝔾ₘ)`. -/
def sphereIso : motSphereFt S 1 2 ≅ suspSmash (A S) (A S) :=
  NatIso.ofComponents (fun V ↦
    MonoidalCategory.tensorIso (ρ_ PtSSet.circle.{u})
      (MonoidalCategory.tensorIso (λ_ (discretePointedSSet.obj ((A S).obj V)))
        (Iso.refl (discretePointedSSet.obj ((A S).obj V)))))
    fun {V W} f ↦ unit_naturality PtSSet.circle.{u}
      (discretePointedSSet.map ((A S).map f)) (discretePointedSSet.map ((A S).map f))

set_option maxHeartbeats 1000000 in
variable (S) in
/-- **The punctured plane is the motivic sphere `S^{3,2}`**: a pointed space maps to both by
A¹-equivalences. -/
theorem exists_isA1Equiv_puncturedPlane :
    ∃ (M : MotSpaceFtOn S) (l : M ⟶ puncturedSpace S (0 : Fin 2)) (r : M ⟶ motSphereFt S 1 2),
      IsA1Equiv ((MotSpaceFtOn.forget S).map l) ∧ IsA1Equiv ((MotSpaceFtOn.forget S).map r) := by
  let D := square S
  let wu := (rep S).map D.wu
  let wv := (rep S).map D.wv
  have hmX : IsA1Equiv (mX S) :=
    isA1Equiv_unitMap 0 1 (by decide) (uX S) (IsUnit.unit_spec _)
  have hmY : IsA1Equiv (mY S) :=
    isA1Equiv_unitMap 1 0 (by decide) (uY S) (IsUnit.unit_spec _)
  -- the homotopy pushout of the square maps to the join
  let b : mapCyl wu ⟶ mapCyl (q₁ S) :=
    pushout.desc (pushout.inl (cylι ((rep S).obj D.W) 1) (q₁ S))
      (mX S ≫ pushout.inr (cylι ((rep S).obj D.W) 1) (q₁ S))
      (pushout.condition.trans (Category.assoc _ _ _))
  have bl : pushout.inl (cylι ((rep S).obj D.W) 1) wu ≫ b =
      pushout.inl (cylι ((rep S).obj D.W) 1) (q₁ S) := pushout.inl_desc _ _ _
  have br : pushout.inr (cylι ((rep S).obj D.W) 1) wu ≫ b =
      mX S ≫ pushout.inr (cylι ((rep S).obj D.W) 1) (q₁ S) := pushout.inr_desc _ _ _
  have wi : mapCylι wu ≫ b = mapCylι (q₁ S) :=
    (Category.assoc _ _ _).trans (congrArg (cylι ((rep S).obj D.W) 0 ≫ ·) bl)
  have bπ : b ≫ mapCylπ (q₁ S) = mapCylπ wu ≫ mX S := by
    refine pushout.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ mapCylπ (q₁ S)) bl).trans
        ((pushout.inl_desc _ _ _).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ mX S) (pushout.inl_desc _ _ _)).symm.trans (Category.assoc _ _ _)))))
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ mapCylπ (q₁ S)) br).trans
        ((Category.assoc _ _ _).trans ((congrArg (mX S ≫ ·) (pushout.inr_desc _ _ _)).trans
          ((Category.comp_id _).trans ((Category.id_comp _).symm.trans
            ((congrArg (· ≫ mX S) (pushout.inr_desc _ _ _)).symm.trans
              (Category.assoc _ _ _)))))))
  have hb : IsA1Equiv b :=
    IsA1Equiv.of_postcomp (isA1Equiv_of_objectwise _ (isWeakHomotopyEquivalence_mapCylπ _)) (by
      rw [bπ]
      exact (isA1Equiv_of_objectwise _ (isWeakHomotopyEquivalence_mapCylπ _)).comp hmX)
  have hpo : IsPushout (mapCylι wu) wv (pushout.inl (mapCylι wu) wv)
      (pushout.inr (mapCylι wu) wv) := IsPushout.of_hasPushout _ _
  let f : hoPushout D ⟶ join (A S) (A S) :=
    pushout.desc (b ≫ mapCylToJoin S) (mY S ≫ rightEnd S) (by
      rw [← Category.assoc, wi, (isPushout_join (S := S)).w]
      exact Category.assoc _ _ _)
  have wl : pushout.inl (mapCylι wu) wv ≫ f = b ≫ mapCylToJoin S := pushout.inl_desc _ _ _
  have wr : pushout.inr (mapCylι wu) wv ≫ f = mY S ≫ rightEnd S := pushout.inr_desc _ _ _
  have hf : IsA1Equiv f :=
    isA1Equiv_of_isPushout_of_isPushout hpo (isPushout_join (S := S)) (mono_mapCylι_app _)
      (mono_mapCylι_app _) (a := 𝟙 _) (b := b) (c := mY S) (isA1Equiv_of_isIso _) hb hmY
      (wi.trans (Category.id_comp _).symm) (Category.id_comp _).symm wl wr
  -- the two maps
  let L : hoPushout D ⟶ (MotSpaceFtOn.forget S).obj (puncturedSpace S (0 : Fin 2)) :=
    hoPushoutπ D ≫ repToPunctured S
  let R : hoPushout D ⟶ (MotSpaceFtOn.forget S).obj (suspSmash (A S) (A S)) :=
    f ≫ collapse (A S) (A S)
  have hL : IsA1Equiv L :=
    (isA1Equiv_hoPushoutπ D).comp
      (@isA1Equiv_of_isIso _ _ _ (repToPunctured S) isIso_repToPunctured)
  have hR : IsA1Equiv R := hf.comp (isA1Equiv_collapse (A S) (A S))
  -- the base points
  let y := (baseU S).map (uToHoPushout S)
  let M : MotSpaceFtOn S := y.toPointed
  have hM : M.basePoint = y := BasePoint.basePoint_toPointed _
  have kπ : uToHoPushout S ≫ hoPushoutπ D = (rep S).map D.j := by
    exact (Category.assoc _ _ _).trans
      ((congrArg (pushout.inr (cylι ((rep S).obj D.W) 1) wu ≫ ·) (pushout.inl_desc _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (rep S).map D.j) (pushout.inr_desc _ _ _)).trans (Category.id_comp _))))
  have kf : uToHoPushout S ≫ f = mX S ≫ leftEnd S := by
    exact (Category.assoc _ _ _).trans
      ((congrArg (pushout.inr (cylι ((rep S).obj D.W) 1) wu ≫ ·) wl).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ mapCylToJoin S) br).trans
          ((Category.assoc _ _ _).trans (congrArg (mX S ≫ ·) (pushout.inr_desc _ _ _))))))
  have pL : M.basePoint.map L = (puncturedSpace S (0 : Fin 2)).basePoint := by
    rw [hM]
    ext V
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app kπ V)
      (op ⦋0⦌)) (basePt S V.unop)
    refine (congrArg (((repToPunctured S).app V).app (op ⦋0⦌)) h).trans ?_
    exact Subtype.ext (funext fun i ↦ pull_basePt V.unop i)
  have pR : M.basePoint.map R =
      MotSpaceFtOn.basePoint (S := S) (suspSmash (A S) (A S)) := by
    rw [hM]
    ext V
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app kf V)
      (op ⦋0⦌)) (basePt S V.unop)
    exact (congrArg (((collapse (A S) (A S)).app V).app (op ⦋0⦌)) h).trans
      (collapse_app_mk_point (A S) (A S) V (op ⦋0⦌)
        (((mX S).app V).app (op ⦋0⦌) (basePt S V.unop)) (end' 0 (op ⦋0⦌)))
  let r : M ⟶ suspSmash (A S) (A S) := MotSpaceFtOn.homOfUnderlying M _ R pR
  have hr : IsA1Equiv ((MotSpaceFtOn.forget S).map (r ≫ (sphereIso S).inv)) := by
    rw [Functor.map_comp]
    exact IsA1Equiv.comp hR
      (isA1Equiv_of_isIso ((MotSpaceFtOn.forget S).mapIso (sphereIso S).symm).hom)
  exact ⟨M, MotSpaceFtOn.homOfUnderlying M _ L pL, r ≫ (sphereIso S).inv, hL, hr⟩

variable (S) in
/-- **The punctured plane and `S^{3,2}` have the same motivic homotopy sheaves**, of sets and of
groups, through a zigzag of π-equivalences. -/
theorem nonempty_piZigzag_puncturedPlane :
    Nonempty (PiZigzag (puncturedSpace S (0 : Fin 2)) (motSphereFt S 1 2)) := by
  obtain ⟨M, l, r, hl, hr⟩ := exists_isA1Equiv_puncturedPlane S
  exact ⟨⟨M, l, r, .of_isA1Equiv l hl, .of_isA1Equiv r hr⟩⟩

end PuncturedPlane

end AtlasOfSpheres
