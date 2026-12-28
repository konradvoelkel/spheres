import AtlasOfSpheres.Theory.Motivic.SteinbergRelation
import AtlasOfSpheres.Theory.Motivic.MotivicMayerVietoris

/-!
# The Steinberg relation for motivic spaces

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

*Let `Z` be a pointed motivically fibrant space over a quasi-compact and separated scheme, and
$`\alpha \in \pi_{n+1}(Z(\mathbb{G}_m \times \mathbb{G}_m))` a class that is trivial on both axes.
Then $`\alpha` is trivial at each point $`(a, b)` with $`a + b = 1`*
(`MotSpaceFtOn.steinbergRelation`). There are no hypotheses on `Z` besides fibrancy.

The proof puts together `SteinbergRelation.lean`, which derives the relation from Mayer–Vietoris
and invariance under the affine line, and the two properties of the homotopy groups of a fibrant
space:

* `SPsh.mayerVietoris`, from `MotivicMayerVietoris.lean` and descent for two opens
  (`SPsh.IsMotivicFibrant.isWeakHomotopyEquivalence_hoPushoutπ`);
* `SPsh.lineInvariant`.

Fibrancy is defined by lifting against generating maps over representatives of the site. The file
carries descent for two opens, and the surjectivity of
$`\pi_n(Z(U)) \to \pi_n(Z(U \times \mathbb{A}^1))`, over to all objects.

## What follows, and what is not proved

`MotivicSteinbergNull.lean` derives from the case $`n = 0` that the suspension of
$`(\mathbb{A}^1 \smallsetminus \{0, 1\})_+ \to \mathbb{G}_m \wedge \mathbb{G}_m`,
$`a \mapsto (a, 1 - a)`, is null: pointed homotopic to the constant map in a fibrant replacement.
Hoyois states it in the pointed motivic homotopy category. That the two are the same uses that the
fibrant spaces of this library are those of the motivic model structure, which is not formalized.

## Generality

Every quasi-compact and separated base scheme, every `n`.

## References

* M. Hoyois, _The Steinberg relation_ (2018), for the theorem and the idea of the proof.
* P. Hu, I. Kriz, _The Steinberg relation in A¹-stable homotopy_, IMRN 2001, 907–912.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial
  HomotopicalAlgebra SSet SSet.KanComplex SSet.modelCategoryQuillen

noncomputable section

namespace AtlasOfSpheres

open Steinberg

variable {S : Scheme.{u}}

namespace SPsh

/-! ## Descent for two open subschemes -/

section Descent
variable {W : SPsh S}

/-- Whether maps to `W` see the comparison map of a square as a weak equivalence depends only on the
isomorphism class of the square. -/
lemma isWeakHomotopyEquivalence_hoPushoutπ_of_iso {D D' : SmFtSite.DistSquare S}
    (f : SquareMap D D') [IsIso f.fX]
    [IsIso f.fU] [IsIso f.fV] [IsIso f.fW]
    (h : IsWeakHomotopyEquivalence ((maps W).map (hoPushoutπ D').op)) :
    IsWeakHomotopyEquivalence ((maps W).map (hoPushoutπ D).op) := by
  have : IsIso (hoMap f) := isIso_hoMap f
  have e : (maps W).map ((rep S).map f.fX).op ≫ (maps W).map (hoPushoutπ D).op =
      (maps W).map (hoPushoutπ D').op ≫ (maps W).map (hoMap f).op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hoMap_π]
  have : IsWeakHomotopyEquivalence
      ((maps W).map ((rep S).map f.fX).op ≫ (maps W).map (hoPushoutπ D).op) := by
    rw [e]
    infer_instance
  exact .of_precomp ((maps W).map ((rep S).map f.fX).op) _

/-- A map of squares from its maps on the three schemes. -/
def SquareMap.mk' {D D' : SmFtSite.DistSquare S} (fX : D.X ⟶ D'.X) (fU : D.U ⟶ D'.U)
    (fV : D.V ⟶ D'.V) (hU : fU ≫ D'.j = D.j ≫ fX) (hV : fV ≫ D'.p = D.p ≫ fX) :
    SquareMap D D' where
  fX := fX
  fU := fU
  fV := fV
  fW := interLift D' (D.wu ≫ fU) (D.wv ≫ fV) (by
    rw [Category.assoc, Category.assoc, hU, hV, ← Category.assoc, D.comm, Category.assoc])
  hU := hU
  hV := hV
  hWU := interLift_wu _ _ _ _
  hWV := interLift_wv _ _ _ _

/-- Two maps to the corner of a distinguished square are equal if their components are. -/
lemma interLift_ext (D : SmFtSite.DistSquare S) {U : SmFtSite S} {a b : U ⟶ D.W}
    (h₁ : a ≫ D.wu = b ≫ D.wu) (h₂ : a ≫ D.wv = b ≫ D.wv) : a = b :=
  SmFtSite.hom_ext (pullback.hom_ext (congrArg (fun t ↦ t.hom.left) h₁)
    (congrArg (fun t ↦ t.hom.left) h₂))

/-- The map on corners of an isomorphism of squares is an isomorphism. -/
lemma isIso_mk'_fW {D D' : SmFtSite.DistSquare S} (x : D.X ≅ D'.X) (a : D.U ≅ D'.U)
    (b : D.V ≅ D'.V) (hU : a.hom ≫ D'.j = D.j ≫ x.hom) (hV : b.hom ≫ D'.p = D.p ≫ x.hom) :
    IsIso (SquareMap.mk' x.hom a.hom b.hom hU hV).fW := by
  let f := SquareMap.mk' x.hom a.hom b.hom hU hV
  let g := SquareMap.mk' (D := D') (D' := D) x.inv a.inv b.inv
    (by rw [Iso.inv_comp_eq, ← Category.assoc, hU, Category.assoc, x.hom_inv_id, Category.comp_id])
    (by rw [Iso.inv_comp_eq, ← Category.assoc, hV, Category.assoc, x.hom_inv_id, Category.comp_id])
  have hfu : f.fW ≫ D'.wu = D.wu ≫ a.hom := f.hWU
  have hfv : f.fW ≫ D'.wv = D.wv ≫ b.hom := f.hWV
  have hgu : g.fW ≫ D.wu = D'.wu ≫ a.inv := g.hWU
  have hgv : g.fW ≫ D.wv = D'.wv ≫ b.inv := g.hWV
  refine ⟨g.fW, interLift_ext _ ?_ ?_, interLift_ext _ ?_ ?_⟩
  · rw [Category.assoc, hgu, reassoc_of% hfu, a.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, hgv, reassoc_of% hfv, b.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, hfu, reassoc_of% hgu, a.inv_hom_id, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, hfv, reassoc_of% hgv, b.inv_hom_id, Category.comp_id, Category.id_comp]

end Descent

variable {R : SPsh S}

/-- *Descent for two open subschemes*: maps to a motivically fibrant `R` see the comparison map of
the square of two open subschemes that cover as a weak equivalence.

Proof: the square is isomorphic to one on representatives of the site (`openSquare`), whose
comparison map is one of the localizing maps; `isWeakHomotopyEquivalence_hoPushoutπ_of_iso` carries
this over. -/
theorem IsMotivicFibrant.isWeakHomotopyEquivalence_hoPushoutπ (hR : IsMotivicFibrant R)
    (D : SmFtSite.DistSquare S)
    [IsOpenImmersion D.p.hom.left] :
    IsWeakHomotopyEquivalence ((maps R).map (hoPushoutπ D).op) := by
  have hK (V : (SmFtSite S)ᵒᵖ) : KanComplex (R.obj V) := hR.kanComplex V.unop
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
  have : IsWeakHomotopyEquivalence ((maps R).map (hoPushoutπ D').op) :=
    isWeakHomotopyEquivalence_map_of_lift (hoPushoutπ D') fun n ↦
      (motivicFrame S).rlp_JBase hR _ (MorphismProperty.ofHoms.mk (SmallGenIndex.square D₀ n))
  have h₁ : IsIso (SquareMap.mk' x.hom a.hom (v ≪≫ b₀).hom haj hbp).fW :=
    isIso_mk'_fW x a (v ≪≫ b₀) haj hbp
  have h₂ : IsIso (SquareMap.mk' x.hom a.hom (v ≪≫ b₀).hom haj hbp).fX := x.isIso_hom
  have h₃ : IsIso (SquareMap.mk' x.hom a.hom (v ≪≫ b₀).hom haj hbp).fU := a.isIso_hom
  have h₄ : IsIso (SquareMap.mk' x.hom a.hom (v ≪≫ b₀).hom haj hbp).fV := (v ≪≫ b₀).isIso_hom
  exact isWeakHomotopyEquivalence_hoPushoutπ_of_iso
    (SquareMap.mk' x.hom a.hom (v ≪≫ b₀).hom haj hbp) this

/-! ## Invariance under the affine line -/

/-- Maps to a motivically fibrant `R` see $`U \times \mathbb{A}^1 \to U` as a weak equivalence, for
the chosen representatives `U`. -/
theorem IsMotivicFibrant.isWeakHomotopyEquivalence_affineLineπ_sk (hR : IsMotivicFibrant R)
    (U : SmFtSite.Sk S) :
    IsWeakHomotopyEquivalence
      ((maps R).map ((rep S).map ((SmFtSite.sk S).obj U).affineLineπ).op) := by
  have hK (V : (SmFtSite S)ᵒᵖ) : KanComplex (R.obj V) := hR.kanComplex V.unop
  have := kanComplex_maps_rep (W := R) hR.kanComplex
  exact isWeakHomotopyEquivalence_map_of_lift _ fun n ↦
    (motivicFrame S).rlp_JBase hR _ (MorphismProperty.ofHoms.mk (SmallGenIndex.affineLine U n))

/-- The map $`f \times \mathbb{A}^1`. -/
def lineMap {U V : SmFtSite S} (f : U ⟶ V) : U.affineLine ⟶ V.affineLine :=
  SmFtSite.homMk (AffineSpace.homOfVector (U.affineLineπ ≫ f).hom.left fun _ ↦ lineCrd U)
    ((AffineSpace.homOfVector_over_assoc _ _ _).trans
      (MorphismProperty.Over.w (U.affineLineπ ≫ f).hom))

/-- $`f \times \mathbb{A}^1` lies over `f`. -/
@[reassoc]
lemma lineMap_π {U V : SmFtSite S} (f : U ⟶ V) :
    lineMap f ≫ V.affineLineπ = U.affineLineπ ≫ f :=
  SmFtSite.hom_ext (AffineSpace.homOfVector_over _ _)

/-- $`f \times \mathbb{A}^1` preserves the coordinate of the line. -/
lemma pull_lineMap {U V : SmFtSite S} (f : U ⟶ V) : pull (lineMap f) (lineCrd V) = lineCrd U :=
  AffineSpace.homOfVector_appTop_coord _ _ _

/-- Two maps to an affine line are equal if their projections and their coordinates are. -/
lemma line_ext {U V : SmFtSite S} {g g' : U ⟶ V.affineLine}
    (h₁ : g ≫ V.affineLineπ = g' ≫ V.affineLineπ)
    (h₂ : pull g (lineCrd V) = pull g' (lineCrd V)) : g = g' :=
  SmFtSite.hom_ext (AffineSpace.hom_ext (congrArg (fun t ↦ t.hom.left) h₁) fun _ ↦ h₂)

/-- $`f \times \mathbb{A}^1` for an isomorphism `f`, followed by the one for its inverse. -/
lemma lineMap_comp_inv {U V : SmFtSite S} (e : U ≅ V) : lineMap e.hom ≫ lineMap e.inv = 𝟙 _ := by
  refine line_ext ?_ ?_
  · rw [Category.assoc, lineMap_π, lineMap_π_assoc, e.hom_inv_id, Category.comp_id,
      Category.id_comp]
  · rw [pull_comp, pull_lineMap, pull_lineMap, pull_id]

/-! ## The Steinberg relation -/

section Steinberg
variable [CompactSpace S] [S.IsSeparated] (hR : IsMotivicFibrant R) (y : R.BasePoint)
  [hK : ∀ V, KanComplex (R.obj V)]

include hR in
/-- Every class of a homotopy group over $`U \times \mathbb{A}^1` comes from `U`. -/
lemma surjective_line (n : ℕ) (U : SmFtSite S) :
    Function.Surjective (π.map ((maps R).map ((rep S).map U.affineLineπ).op)
      (map_mapsPt y _) : π n _ _ → π n _ _) := by
  intro a
  let e : U ≅ (SmFtSite.sk S).obj ((equivSmallModel.{u} (SmFtSite S)).functor.obj U) :=
    (equivSmallModel.{u} (SmFtSite S)).unitIso.app U
  have := hR.isWeakHomotopyEquivalence_affineLineπ_sk
    ((equivSmallModel.{u} (SmFtSite S)).functor.obj U)
  obtain ⟨b, hb⟩ := (bijective_π_map ((maps R).map ((rep S).map
    ((SmFtSite.sk S).obj ((equivSmallModel.{u} (SmFtSite S)).functor.obj U)).affineLineπ).op) n
    (map_mapsPt y _)).2 (π.map ((maps R).map ((rep S).map (lineMap e.inv)).op) (map_mapsPt y _) a)
  refine ⟨π.map ((maps R).map ((rep S).map e.hom).op) (map_mapsPt y _) b, ?_⟩
  have h := congrArg (π.map ((maps R).map ((rep S).map (lineMap e.hom)).op) (map_mapsPt y _)) hb
  rw [maps_π_comp, maps_π_comp] at h
  rw [maps_π_comp]
  refine (pi_map_congr ?_ _ _).trans (h.trans ((pi_map_congr ?_ _ _).trans (π.map_id a)))
  · rw [← Functor.map_comp, ← Functor.map_comp, lineMap_π]
  · rw [← Functor.map_comp, lineMap_comp_inv, CategoryTheory.Functor.map_id, op_id,
      CategoryTheory.Functor.map_id]

/-- *Mayer–Vietoris for the homotopy groups of a motivically fibrant space*, with
$`\pi_{n+1}(V) \to \pi_n(X)` as its boundary. -/
def mayerVietoris (n : ℕ) :
    MayerVietoris (SPsh.piGrp (mapsRep R) (mapsRepPt y) n) (SPsh.piSet (mapsRep R) (mapsRepPt y) n)
    where
  d D _ := sqδ y D (hR.isWeakHomotopyEquivalence_hoPushoutπ D) n
  d_natural {D D'} _ _ fX fU fV fW hU hV hWU hWV w :=
    sqδ_natural y (SquareMap.mk (D := D) (D' := D') fX fU fV fW hU hV hWU hWV) _ _ n w
  d_left D _ u := sqδ_left y D _ n u
  exists_mul_of_d_eq D _ w hw := exists_mul_of_sqδ_eq y D _ n w hw
  glue D _ u v h := exists_glue_sq y D (hR.isWeakHomotopyEquivalence_hoPushoutπ D) n u v h

include hR in
/-- *The homotopy groups of a motivically fibrant space are invariant under the affine line.* -/
lemma lineInvariant (n : ℕ) :
    LineInvariant (SPsh.piGrp (mapsRep R) (mapsRepPt y) n)
      (SPsh.piSet (mapsRep R) (mapsRepPt y) n) where
  group U := surjective_line hR y (n + 1) U
  set U := surjective_line hR y n U

include hR in

/-- *The Steinberg relation for a motivically fibrant simplicial presheaf with a base point.*

Proof: `Steinberg.steinbergRelation` for the presheaf of the maps from representables, with
`mayerVietoris` and `lineInvariant`; the comparison with the values of `R` is a natural isomorphism
on homotopy groups. -/
theorem steinbergRelation_piGrp (n : ℕ) : SteinbergRelation (SPsh.piGrp R y n) := by
  have key := steinbergRelation (mayerVietoris hR y n) (lineInvariant hR y n)
  -- the comparison `π(Map(y V, R)) ⟶ π(R(V))`
  let φ (V : SmFtSite S) : (SPsh.piGrp (mapsRep R) (mapsRepPt y) n).obj (op V) →*
      (SPsh.piGrp R y n).obj (op V) := π.mapHom (repIso R V).hom (repIso_mapsPt y V)
  have hφ (V : SmFtSite S) : Function.Bijective (φ V) :=
    bijective_π_map (repIso R V).hom (n + 1) (repIso_mapsPt y V)
  have nat {U V : SmFtSite S} (g : U ⟶ V) (a) :
      φ U ((SPsh.piGrp (mapsRep R) (mapsRepPt y) n).map g.op a) =
        (SPsh.piGrp R y n).map g.op (φ V a) :=
    π_map_map_eq _ _ _ _ (map_repIso_hom g) _ _ _ _ a
  intro α h₁ h₂ U g hg
  obtain ⟨β, rfl⟩ := (hφ _).2 α
  have tr {V : SmFtSite S} (g : V ⟶ gmTwo S)
      (h : (SPsh.piGrp R y n).map g.op (φ _ β) = 1) :
      (SPsh.piGrp (mapsRep R) (mapsRepPt y) n).map g.op β = 1 :=
    (hφ V).1 ((nat g β).trans (h.trans (map_one (φ V)).symm))
  rw [← nat, key β (fun V g h ↦ tr g (h₁ V g h)) (fun V g h ↦ tr g (h₂ V g h)) U g hg, map_one]

end Steinberg

end SPsh

/-- *The Steinberg relation for motivic spaces*: for a pointed motivically fibrant space `Z`, a
class in $`\pi_{n+1}(Z(\mathbb{G}_m \times \mathbb{G}_m))` that is trivial on both axes is trivial
at each point $`(a, b)` with $`a + b = 1` (Hoyois; Hu and Kriz). -/
theorem MotSpaceFtOn.steinbergRelation [CompactSpace S] [S.IsSeparated] (Z : MotSpaceFtOn S)
    [hZ : Z.IsFibrant] (n : ℕ) : SteinbergRelation (Z.piGrp n) :=
  SPsh.steinbergRelation_piGrp (MotSpaceFtOn.IsFibrant.out (Z := Z)) Z.basePoint n

end AtlasOfSpheres

