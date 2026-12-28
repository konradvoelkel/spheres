import AtlasOfSpheres.Theory.Motivic.MotivicSteinberg
import AtlasOfSpheres.Theory.Motivic.MotivicGm
import AtlasOfSpheres.Theory.Motivic.MotivicLoopsPi
import AtlasOfSpheres.Theory.Presheaf.SPshPlus
import AtlasOfSpheres.Theory.Simplicial.PointedLoopsZero

/-!
# The suspended Steinberg map is null

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `S` be a quasi-compact and separated scheme, and
$$`\mathrm{st} \colon (\mathbb{A}^1 \smallsetminus \{0, 1\})_+ \to
  \mathbb{G}_m \wedge \mathbb{G}_m, \qquad a \mapsto a \wedge (1 - a)`
(`steinbergMap`, a map of pointed simplicial presheaves). The file proves

* *$`S^1 \wedge \mathrm{st}` is null* (`isNull_circle_steinbergMap`): followed by the map to the
  fibrant replacement of $`S^1 \wedge \mathbb{G}_m \wedge \mathbb{G}_m` it is pointed homotopic to
  the constant map; and so is $`(S^1 \wedge \mathrm{st})` followed by any map to a motivically
  fibrant space (`nonempty_ptHomotopy_circle_steinbergMap`);
* *$`[a][1 - a] = 0`* (`symbol_eq_one`): for units $`a, b` on a smooth `U` with $`a + b = 1` the
  loop $`s \mapsto s \wedge a \wedge b` is trivial in $`\pi_1` of the values at `U` of the fibrant
  replacement of $`S^1 \wedge \mathbb{G}_m \wedge \mathbb{G}_m`.

Both follow from the relation for one fibrant space at a time, `MotSpaceFtOn.steinbergRelation`.

## The argument

Let `Z` be fibrant and $`\varphi \colon S^1 \wedge \mathbb{G}_m \wedge \mathbb{G}_m \to Z`. Its
adjoint $`\mathbb{G}_m \wedge \mathbb{G}_m \to \Omega Z` sends the pair of the two coordinates of
$`\mathbb{G}_m \times \mathbb{G}_m` to a vertex of $`\Omega Z`, so to a class $`\alpha` in
$`\pi_0(\Omega Z) = \pi_1(Z)` over $`\mathbb{G}_m \times \mathbb{G}_m` (`loopClass`). It is trivial
where a coordinate is 1, since there the smash product is the base point. By the relation it is
trivial at $`(a, 1 - a)`. So over $`\mathbb{A}^1 \smallsetminus \{0, 1\}` the vertex
$`a \wedge (1 - a)` is joined to the base point by an edge of $`\Omega Z`. By Yoneda this edge is a
homotopy (`SPshFrame.ptHomotopyOfEdge`), and its adjoint is the null homotopy.

## What is not proved

`IsNull` is defined by a homotopy to the fibrant replacement. That it says that the map is zero in
the pointed motivic homotopy category is on paper: the source is cofibrant in the projective
structure, so maps from it in the homotopy category are the homotopy classes of maps to a fibrant
replacement; and the fibrant spaces of this library are those of the literature. Neither is
formalized, because the library has no model structure on motivic spaces. That the symbols
generate $`\pi_1` as a sheaf (Morel) is not proved either.

## Generality

Every quasi-compact and separated base scheme. `loopClass` and its properties hold for maps
$`S^1 \wedge A \to Z` from any pointed `A`, over any base.

## References

* M. Hoyois, _The Steinberg relation_ (2018), for the theorem.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti
open SSet SSet.KanComplex

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

namespace MotSpaceFtOn

open PtSSet

/-! ## The class of a loop -/

/-- The class of a vertex in $`\pi_0`, and a map. -/
lemma π_map_mk_vertex {X Y : SSet.{u}} {x : X _⦋0⦌} {y : Y _⦋0⦌} (f : X ⟶ Y)
    (h : f.app _ x = y) (v : X _⦋0⦌) :
    π.map f h (π.mk ((PtSimplex.equiv₀ x).symm v)) =
      π.mk ((PtSimplex.equiv₀ y).symm (f.app _ v)) := by
  apply (π.zeroEquiv Y y).injective
  rw [π.zeroEquiv_map, π.zeroEquiv_mk, π.zeroEquiv_mk, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  rfl

/-- A map of pointed spaces is natural on vertices. -/
lemma app_map_vertex {A W : MotSpaceFtOn S} (ψ : A ⟶ W) {V V' : (SmFtSite S)ᵒᵖ} (g : V ⟶ V')
    (x : (A.obj V).right _⦋0⦌) :
    (W.map g).right.app _ ((ψ.app V).right.app _ x) =
      (ψ.app V').right.app _ ((A.map g).right.app _ x) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg CommaMorphism.right (ψ.naturality g)) (op ⦋0⦌)) x).symm

section LoopClass
variable {A Z : MotSpaceFtOn S} [Z.IsFibrant] (φ : circle S ⊗ A ⟶ Z)

/-- The class in $`\pi_0(\Omega Z(U))` of the loop $`s \mapsto \varphi(s \wedge x)`, for a vertex
`x` of `A(U)`. -/
def loopClassZero {U : SmFtSite S} (x : (A.obj (op U)).right _⦋0⦌) :
    π 0 (((loops S).obj Z).obj (op U)).right ((((loops S).obj Z).obj (op U)).point (op ⦋0⦌)) :=
  π.mk ((PtSimplex.equiv₀ _).symm (((curryConst PtSSet.circle φ).app (op U)).right.app _ x))

/-- The class in $`\pi_1(Z(U))` of the loop $`s \mapsto \varphi(s \wedge x)`, for a map
$`\varphi \colon S^1 \wedge A \to Z` and a vertex `x` of `A(U)`. -/
def loopClass {U : SmFtSite S} (x : (A.obj (op U)).right _⦋0⦌) : (Z.piGrp 0).obj (op U) :=
  loopPiZero (Z.obj (op U)) circleQuotient boundaryIntervalι_circleQuotient (loopClassZero φ x)

/-- The class of a loop is natural in `U`. -/
lemma map_loopClass {U V : SmFtSite S} (f : U ⟶ V) (x : (A.obj (op V)).right _⦋0⦌) :
    (Z.piGrp 0).map f.op (loopClass φ x) = loopClass φ ((A.map f.op).right.app _ x) := by
  refine (loopPiZero_natural (Z.map f.op) circleQuotient boundaryIntervalι_circleQuotient
    (loopClassZero φ x)).symm.trans (congrArg (loopPiZero _ _ _) ?_)
  refine (π_map_mk_vertex _ _ _).trans (congrArg (fun v ↦ π.mk ((PtSimplex.equiv₀ _).symm v)) ?_)
  exact app_map_vertex (curryConst PtSSet.circle φ) f.op x

/-- `loopPiZero` for the circle preserves the trivial class. -/
lemma loopPiZero_circle_one (K : PointedSSet.{u}) [SSet.KanComplex K.right] :
    loopPiZero K circleQuotient boundaryIntervalι_circleQuotient 1 = 1 := by
  have h : (δIsoZero K).symm 1 = 1 := (δIsoZero K).injective
    ((Equiv.apply_symm_apply _ _).trans (HomotopySequence.δ_one (p := (pathMap K).right)
      (he := pathMap_app_point K) 0).symm)
  rw [loopPiZero, Function.comp_apply, Function.comp_apply, π.map_one, h, π.map_one]

/-- The class of a loop is trivial if and only if its class in $`\pi_0(\Omega Z(U))` is. -/
lemma loopClass_eq_one_iff {U : SmFtSite S} (x : (A.obj (op U)).right _⦋0⦌) :
    loopClass φ x = 1 ↔ loopClassZero φ x = 1 := by
  have h := loopPiZero_circle_one (Z.obj (op U))
  constructor
  · intro hx
    exact (loopPiZero_circle_bijective (Z.obj (op U))).1
      (hx.trans (π.one_eq_group_one.symm.trans h.symm))
  · intro hx
    exact (congrArg (loopPiZero _ _ _) hx).trans (h.trans π.one_eq_group_one)

/-- The loop of the base point is trivial. -/
lemma loopClass_point (U : SmFtSite S) : loopClass φ ((A.obj (op U)).point (op ⦋0⦌)) = 1 := by
  rw [loopClass_eq_one_iff, loopClassZero, PointedSSet.app_point]
  apply (π.zeroEquiv _ _).injective
  exact (congrArg π₀.mk (Equiv.apply_symm_apply _ _)).trans π.zeroEquiv_one.symm

/-- *A loop with trivial class is null*: its vertex of $`\Omega Z(U)` is the end `δ 0` of an edge
whose end `δ 1` is the base point. -/
lemma exists_edge_of_loopClass_eq_one {U : SmFtSite S} (x : (A.obj (op U)).right _⦋0⦌)
    (hx : loopClass φ x = 1) :
    ∃ e : (Δ[1] : SSet.{u}) ⟶ (((loops S).obj Z).obj (op U)).right,
      SSet.stdSimplex.δ 0 ≫ e =
        yonedaEquiv.symm (((curryConst PtSSet.circle φ).app (op U)).right.app _ x) ∧
      SSet.stdSimplex.δ 1 ≫ e = SSet.const ((((loops S).obj Z).obj (op U)).point (op ⦋0⦌)) := by
  obtain ⟨h⟩ := (π.mk_eq_one_iff _).1 ((loopClass_eq_one_iff φ x).1 hx)
  exact ⟨h.map, h.δ_castSucc_map, h.δ_succ_map⟩

end LoopClass

/-! ## The vertices of the smash product of two copies of the multiplicative group -/

/-- The vertex of $`\mathbb{G}_m` over `U` of a unit `a` on `U`. -/
def gmVertex {U : SmFtSite S} (a : (Steinberg.Fun U)ˣ) : ((gm S).obj (op U)).right _⦋0⦌ :=
  ((gmVertexIso S).equiv (op U)).symm a

/-- The vertex of 1 is the base point. -/
lemma gmVertex_one (U : SmFtSite S) :
    gmVertex (1 : (Steinberg.Fun U)ˣ) = ((gm S).obj (op U)).point _ :=
  (Equiv.symm_apply_eq _).2 ((gmVertexIso S).point (op U)).symm

/-- Restriction of the vertex of a unit. -/
lemma map_gmVertex {U V : SmFtSite S} (f : U ⟶ V) (a : (Steinberg.Fun V)ˣ) :
    ((gm S).map f.op).right.app _ (gmVertex a) = gmVertex (unitsMap f.hom.left a) := by
  apply ((gmVertexIso S).equiv (op U)).injective
  refine ((gmVertexIso S).naturality f.op _).trans ?_
  exact (congrArg ((unitsFt S).map f.op) (Equiv.apply_symm_apply _ _)).trans
    (Equiv.apply_symm_apply ((gmVertexIso S).equiv (op U)) _).symm

/-- The vertex $`a \wedge b` of $`\mathbb{G}_m \wedge \mathbb{G}_m` over `U`, for units `a`, `b`
on `U`. -/
def gmWedge {U : SmFtSite S} (a b : (Steinberg.Fun U)ˣ) :
    ((gm S ⊗ gm S).obj (op U)).right _⦋0⦌ :=
  PointedSSet.smashMk (gmVertex a) (gmVertex b)

/-- $`1 \wedge b` is the base point. -/
lemma gmWedge_one_left {U : SmFtSite S} (b : (Steinberg.Fun U)ˣ) :
    gmWedge 1 b = ((gm S ⊗ gm S).obj (op U)).point _ := by
  rw [gmWedge, gmVertex_one]
  exact PointedSSet.smashMk_point_left _

/-- $`a \wedge 1` is the base point. -/
lemma gmWedge_one_right {U : SmFtSite S} (a : (Steinberg.Fun U)ˣ) :
    gmWedge a 1 = ((gm S ⊗ gm S).obj (op U)).point _ := by
  rw [gmWedge, gmVertex_one]
  exact PointedSSet.smashMk_point_right _

/-- Restriction of $`a \wedge b`. -/
lemma map_gmWedge {U V : SmFtSite S} (f : U ⟶ V) (a b : (Steinberg.Fun V)ˣ) :
    ((gm S ⊗ gm S).map f.op).right.app _ (gmWedge a b) =
      gmWedge (unitsMap f.hom.left a) (unitsMap f.hom.left b) := by
  rw [gmWedge, gmWedge, ← map_gmVertex, ← map_gmVertex]
  rfl

/-! ## The relation for loops -/

section Steinberg
variable [CompactSpace S] [S.IsSeparated]

open Steinberg

/-- *The Steinberg relation for loops*: for a map
$`\varphi \colon S^1 \wedge \mathbb{G}_m \wedge \mathbb{G}_m \to Z` to a motivically fibrant
space and units with $`a + b = 1` the loop $`s \mapsto \varphi(s \wedge a \wedge b)` is trivial in
$`\pi_1(Z(U))`.

Proof: `MotSpaceFtOn.steinbergRelation` for the class of the pair of the two coordinates of
$`\mathbb{G}_m \times \mathbb{G}_m`. It is trivial where a coordinate is 1 (`gmWedge_one_left`,
`gmWedge_one_right`, `loopClass_point`). -/
theorem loopClass_gmWedge_eq_one {Z : MotSpaceFtOn S} [Z.IsFibrant]
    (φ : circle S ⊗ (gm S ⊗ gm S) ⟶ Z) {U : SmFtSite S} (a b : (Fun U)ˣ)
    (h : (a : Fun U) + b = 1) : loopClass φ (gmWedge a b) = 1 := by
  have key {V : SmFtSite S} (g : V ⟶ gmTwo S) :
      (Z.piGrp 0).map g.op (loopClass φ (gmWedge (coordFst S) (coordSnd S))) =
        loopClass φ (gmWedge (fstUnit g) (sndUnit g)) :=
    (map_loopClass φ g _).trans (congrArg (loopClass φ) (map_gmWedge g _ _))
  have hg := Z.steinbergRelation 0 (loopClass φ (gmWedge (coordFst S) (coordSnd S)))
    (fun V g hg ↦ by rw [key, hg, gmWedge_one_left, loopClass_point])
    (fun V g hg ↦ by rw [key, hg, gmWedge_one_right, loopClass_point])
    U (gmPt a b) (by rw [fstUnit, sndUnit, fst_gmPt, snd_gmPt, h])
  rwa [key, fstUnit, sndUnit, fst_gmPt, snd_gmPt] at hg

/-! ## The symbols -/

variable (S) in
/-- The space $`S^1 \wedge \mathbb{G}_m \wedge \mathbb{G}_m`. -/
abbrev circleGmGm : MotSpaceFtOn S := circle S ⊗ (gm S ⊗ gm S)

/-- *The symbol $`[a][b]`*: the class of the loop $`s \mapsto s \wedge a \wedge b` in $`\pi_1` of
the values at `U` of the fibrant replacement of $`S^1 \wedge \mathbb{G}_m \wedge \mathbb{G}_m`,
for units `a`, `b` on `U`. -/
def symbol {U : SmFtSite S} (a b : (Fun U)ˣ) :
    ((circleGmGm S).fibrantReplacement.piGrp 0).obj (op U) :=
  loopClass (circleGmGm S).toFibrantReplacement (gmWedge a b)

omit [CompactSpace S] [S.IsSeparated] in
/-- The symbols are natural in `U`. -/
lemma map_symbol {U V : SmFtSite S} (f : U ⟶ V) (a b : (Fun V)ˣ) :
    ((circleGmGm S).fibrantReplacement.piGrp 0).map f.op (symbol a b) =
      symbol (unitsMap f.hom.left a) (unitsMap f.hom.left b) :=
  (map_loopClass _ f _).trans (congrArg (loopClass _) (map_gmWedge f a b))

omit [CompactSpace S] [S.IsSeparated] in
/-- The symbol $`[1][b]` is trivial. -/
lemma symbol_one_left {U : SmFtSite S} (b : (Fun U)ˣ) : symbol 1 b = 1 := by
  rw [symbol, gmWedge_one_left, loopClass_point]

omit [CompactSpace S] [S.IsSeparated] in
/-- The symbol $`[a][1]` is trivial. -/
lemma symbol_one_right {U : SmFtSite S} (a : (Fun U)ˣ) : symbol a 1 = 1 := by
  rw [symbol, gmWedge_one_right, loopClass_point]

/-- *$`[a][1 - a] = 0`* in $`\pi_1` of the fibrant replacement of
$`S^1 \wedge \mathbb{G}_m \wedge \mathbb{G}_m`: the symbol of two units with $`a + b = 1` is
trivial. The group is written multiplicatively. -/
theorem symbol_eq_one {U : SmFtSite S} (a b : (Fun U)ˣ) (h : (a : Fun U) + b = 1) :
    symbol a b = 1 :=
  loopClass_gmWedge_eq_one _ a b h

/-! ## Null maps -/

omit [CompactSpace S] [S.IsSeparated] in
/-- A map $`f \colon X \to Y` of pointed motivic spaces is *null* if, followed by the map from `Y`
to its fibrant replacement, it is pointed homotopic to the constant map at the base point. -/
def IsNull {X Y : MotSpaceFtOn S} (f : X ⟶ Y) : Prop :=
  Nonempty (SPshFrame.PtHomotopy (SmFtSite S) (f ≫ Y.toFibrantReplacement) 0)

omit [CompactSpace S] [S.IsSeparated] in
/-- *A map is null if and only if it is pointed homotopic to the constant map after every map to a
motivically fibrant space.* So the notion does not depend on the choice of the replacement. -/
theorem isNull_iff {X Y : MotSpaceFtOn S} (f : X ⟶ Y) :
    IsNull f ↔ ∀ (Z : MotSpaceFtOn S) [Z.IsFibrant] (φ : Y ⟶ Z),
      Nonempty (SPshFrame.PtHomotopy (SmFtSite S) (f ≫ φ) 0) := by
  refine ⟨fun ⟨P⟩ Z _ φ ↦ ?_, fun h ↦ h _ _⟩
  obtain ⟨l, hl⟩ := exists_fibrantReplacement_lift Y Z IsFibrant.out φ
  have Q := P.compRight l
  rw [Category.assoc, hl, zero_comp] at Q
  exact ⟨Q⟩

/-! ## The Steinberg map -/

variable (S) in
/-- The function $`t (1 - t)` on the affine line. -/
def lineFun : Fun (aff S PUnit.{u + 1}) := crd PUnit.unit * (1 - crd PUnit.unit)

variable (S) in
/-- $`\mathbb{A}^1 \smallsetminus \{0, 1\}`, as an object of the site: the open of the affine line
where $`t (1 - t)` is invertible. -/
def lineMinusTwo : SmFtSite S := away (aff S PUnit.{u + 1}) (lineFun S)

variable (S) in
/-- The unit `t` on $`\mathbb{A}^1 \smallsetminus \{0, 1\}`. -/
def lineUnit : (Fun (lineMinusTwo S))ˣ :=
  (isUnit_of_mul_isUnit_left (y := pull (awayι _ (lineFun S)) (1 - crd PUnit.unit))
    (by rw [← map_mul]; exact isUnit_pull_awayι _ (lineFun S))).unit

variable (S) in
/-- The unit $`1 - t` on $`\mathbb{A}^1 \smallsetminus \{0, 1\}`. -/
def lineUnit' : (Fun (lineMinusTwo S))ˣ :=
  (isUnit_of_mul_isUnit_right (x := pull (awayι _ (lineFun S)) (crd PUnit.unit))
    (by rw [← map_mul]; exact isUnit_pull_awayι _ (lineFun S))).unit

variable (S) in
/-- The two units on $`\mathbb{A}^1 \smallsetminus \{0, 1\}` have the sum 1. -/
lemma lineUnit_add : (lineUnit S : Fun (lineMinusTwo S)) + lineUnit' S = 1 := by
  change pull (awayι _ (lineFun S)) (crd PUnit.unit) +
    pull (awayι _ (lineFun S)) (1 - crd PUnit.unit) = 1
  rw [← map_add, add_sub_cancel, map_one]

/-- *$`\mathbb{A}^1 \smallsetminus \{0, 1\}` represents the pairs of units with the sum 1.* -/
theorem existsUnique_lineMinusTwo {U : SmFtSite S} (a b : (Fun U)ˣ) (h : (a : Fun U) + b = 1) :
    ∃! g : U ⟶ lineMinusTwo S,
      unitsMap g.hom.left (lineUnit S) = a ∧ unitsMap g.hom.left (lineUnit' S) = b := by
  have hb : (b : Fun U) = 1 - a := eq_sub_of_add_eq' h
  have hp : pull (affPt fun _ ↦ (a : Fun U)) (lineFun S) = a * b := by
    rw [lineFun, map_mul, map_sub, map_one, pull_affPt, hb]
  let g : U ⟶ lineMinusTwo S := awayLift (affPt fun _ ↦ (a : Fun U)) (lineFun S)
    (by rw [hp]; exact a.isUnit.mul b.isUnit)
  have hg (f : Fun (aff S PUnit.{u + 1})) :
      pull g (pull (awayι _ (lineFun S)) f) = pull (affPt fun _ ↦ (a : Fun U)) f :=
    (pull_comp _ _ _).symm.trans (congrArg (pull · f) (awayLift_ι _ _ _))
  have hc : pull (affPt fun _ : PUnit.{u + 1} ↦ (a : Fun U)) (crd PUnit.unit) = a :=
    pull_affPt _ _
  refine ⟨g, ⟨Units.ext ?_, Units.ext ?_⟩, fun g' ⟨h', _⟩ ↦ away_ext (aff_ext fun _ ↦ ?_)⟩
  · exact (hg _).trans hc
  · exact (hg _).trans (by rw [map_sub, map_one, pull_affPt, hb])
  · exact (pull_comp _ _ _).trans ((congrArg Units.val h').trans
      (hc.symm.trans (congrArg (pull · (crd PUnit.unit)) (awayLift_ι _ _ _).symm)))

variable (S) in
/-- *The Steinberg map*
$`(\mathbb{A}^1 \smallsetminus \{0, 1\})_+ \to \mathbb{G}_m \wedge \mathbb{G}_m`,
$`a \mapsto a \wedge (1 - a)`: the based map of the vertex $`t \wedge (1 - t)`. -/
def steinbergMap : SPshFrame.plus (SPshFrame.repSpace (lineMinusTwo S)) ⟶ gm S ⊗ gm S :=
  SPshFrame.plusDesc (SPshFrame.repDesc
    (Y := (SPshFrame.forget (SmFtSite S)).obj (gm S ⊗ gm S))
    (yonedaEquiv.symm (gmWedge (lineUnit S) (lineUnit' S))))

/-- The Steinberg map sends the point `g` of $`\mathbb{A}^1 \smallsetminus \{0, 1\}` over `U` to
$`a \wedge (1 - a)`, where `a` is the coordinate of `g`. -/
lemma steinbergMap_app {U : SmFtSite S} (g : U ⟶ lineMinusTwo S) :
    ((steinbergMap S).app (op U)).right.app (op ⦋0⦌) (some g) =
      gmWedge (unitsMap g.hom.left (lineUnit S)) (unitsMap g.hom.left (lineUnit' S)) := by
  exact (SPshFrame.repDesc_app_vertex (Y := (SPshFrame.forget (SmFtSite S)).obj (gm S ⊗ gm S))
    (gmWedge (lineUnit S) (lineUnit' S)) g).trans (map_gmWedge g (lineUnit S) (lineUnit' S))

/-- *$`S^1 \wedge \mathrm{st}`, followed by any map to a motivically fibrant space, is pointed
homotopic to the constant map.*

Proof: the loop of $`t \wedge (1 - t)` is trivial (`loopClass_gmWedge_eq_one`), so its vertex in the
loop space is joined to the base point by an edge; the edge is a homotopy
(`SPshFrame.ptHomotopyOfEdge`), and its adjoint is the one wanted. -/
theorem nonempty_ptHomotopy_circle_steinbergMap {Z : MotSpaceFtOn S} [Z.IsFibrant]
    (φ : circleGmGm S ⟶ Z) :
    Nonempty (SPshFrame.PtHomotopy (SmFtSite S) (circle S ◁ steinbergMap S ≫ φ) 0) := by
  obtain ⟨e, h₀, h₁⟩ := exists_edge_of_loopClass_eq_one φ _
    (loopClass_gmWedge_eq_one φ (lineUnit S) (lineUnit' S) (lineUnit_add S))
  refine ⟨SPshFrame.PtHomotopy.zeroOfCurryConst PtSSet.circle _ ?_⟩
  refine SPshFrame.ptHomotopyOfEdge _ _ e (h₀.trans ?_) (h₁.trans ?_)
  · refine Eq.trans ?_ (congrArg (fun t ↦ SPshFrame.repVertex (SPshFrame.plusRestrict t))
      (SPshFrame.comp_curryConst PtSSet.circle (steinbergMap S) φ))
    refine Eq.symm ((congrArg SPshFrame.repVertex ((SPshFrame.plusRestrict_plusDesc_comp _ _).trans
      (SPshFrame.repDesc_comp _ _))).trans ((SPshFrame.repVertex_repDesc _).trans ?_))
    exact yonedaEquiv_symm_comp _ _
  · rfl

variable (S) in
/-- *The suspended Steinberg map is null*:
$`S^1 \wedge (\mathbb{A}^1 \smallsetminus \{0, 1\})_+ \to
  S^1 \wedge \mathbb{G}_m \wedge \mathbb{G}_m`, $`s \wedge a \mapsto s \wedge a \wedge (1 - a)`,
is null (`IsNull`), over every quasi-compact and separated base. -/
theorem isNull_circle_steinbergMap : IsNull (circle S ◁ steinbergMap S) :=
  nonempty_ptHomotopy_circle_steinbergMap _

end Steinberg

end MotSpaceFtOn

end AtlasOfSpheres
