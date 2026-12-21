import AtlasOfSpheres.ForMathlib.Algebra.Category.GrpColimits
import AtlasOfSpheres.Theory.Motivic.MotivicFibrant
import AtlasOfSpheres.Theory.Presheaf.SPshPointed
import AtlasOfSpheres.Theory.Simplicial.PointedPaths
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.MonCat.Colimits
import Mathlib.CategoryTheory.Monad.Limits
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup

/-!
# The motivic homotopy sheaves `π_{a,b}`, for `a ≥ b + 1`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The sixth step towards a real `π_{a,b}`: the homotopy sheaves of a pointed space `X` over `S`, as
Nisnevich sheaves of groups on `Sm/S` (`motivicPiGrp X n w`, the sheaf `π_{n+1+w, w}(X)`) and of
abelian groups (`motivicPiAb X n w`). The construction, for `s = n + 1 ≥ 1` and `w ≥ 0`:

1. `R X` (`MotSpaceFtOn.fibrantReplacement`): the fibrant replacement (`SPsh.fibrantReplacement`,
   `MotivicFibrant.lean`) of the underlying simplicial presheaf of `X`, pointed by the image of
   the base point of `X`. Its values are Kan complexes.
2. `V ↦ π_s(R X(V))`: TauCeti's simplicial homotopy groups of the values, a presheaf of groups on
   the site (`SPsh.piGrp`, `MotSpaceFtOn.piGrp`).
3. `𝔾ₘ`-loops, `w` times (`gmLoops`): `P ↦ (V ↦ ker (P(𝔾ₘ × V) ⟶ P(V)))`, the restriction along
   the unit section `V ⟶ 𝔾ₘ × V` (`SmFtSite.gmProd`, `SmFtSite.gmUnit`).
4. Nisnevich sheafification (`nisSheafify`, `grpSheafify`): on the affine smooth `S`-schemes,
carried to `Sm/S`
   by the equivalence of the sheaves on the two sites (`SmoothNisnevich.lean`).

## What is and is not proved

Morel's `π_{a,b}(X)` is the Nisnevich sheaf of `V ↦ [S^{a-b} ∧ 𝔾ₘ^{∧b} ∧ V₊, X]`, the maps in the
pointed motivic homotopy category. That the construction above is this sheaf rests on three
statements, the first two not formalized:

* `R X` is fibrant in the motivic model structure and `X ⟶ R X` is a motivic weak equivalence
  (Hirschhorn 4.2.4 and 4.3.1 for the localization; Dugger–Hollander–Isaksen and Blander for
  the description of the local objects by distinguished squares, over a noetherian base of
  finite Krull dimension). Then `[S^s ∧ V₊, X] = π_s(R X(V))`.
* The cofibre sequence `V₊ ⟶ (𝔾ₘ × V)₊ ⟶ 𝔾ₘ ∧ V₊` is split by the projection, so the long exact
  sequence of the fibration `R X(𝔾ₘ × V) ⟶ R X(V)` splits into short exact sequences and
  `[S^s ∧ 𝔾ₘ ∧ V₊, X]` is the kernel of `π_s(R X(𝔾ₘ × V)) ⟶ π_s(R X(V))`, for `s ≥ 1`. For
  `s = 0` this fails in general (away from the base component the map on `π₁` need not be
  surjective). The sheaves of sets, `π_{b,b}` included, are in `MotivicHomotopySet.lean`.
* `π_s` of a Kan complex is commutative for `s ≥ 2` (proved,
  `ForTauCeti/AlgebraicTopology/KanComplex/Commutative.lean`). The abelian level is defined as the
  sheaf of the abelianizations (`motivicPiAb`): for `n ≥ 1` the groups of the presheaf are
  commutative already (`isCommPresheaf_motivicPiPresheaf`, `EtaMotivic.lean`), for `n = 0` it is the
  abelianization.

The site is the smooth `S`-schemes of finite type; that the sheaf on all of `Sm/S` obtained from
the affine smooth schemes is the one of the literature (smooth of finite type) is not formalized
either. Functoriality in `X` is in `MotivicNaturality.lean`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite


noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-! ### The homotopy groups of an objectwise Kan presheaf -/

/-- A base point of a simplicial presheaf: a vertex of every value, compatible with restriction
(the frame's, `SPshFrame.BasePoint`). -/
abbrev SPsh.BasePoint (Y : SPsh S) := SPshFrame.BasePoint Y

/-- The image of a base point. -/
abbrev SPsh.BasePoint.map {Y Z : SPsh S} (y : Y.BasePoint) (φ : Y ⟶ Z) : Z.BasePoint :=
  SPshFrame.BasePoint.map y φ

/-- The map of homotopy groups along equal maps, with the proof that the base point goes to the base
point carried along. -/
lemma pi_map_congr {n : ℕ} {X Y : SSet.{u}} {x : X _⦋0⦌} {y : Y _⦋0⦌} {f g : X ⟶ Y} (h : f = g)
    (hf : f.app _ x = y) (a : SSet.KanComplex.π n X x) :
    SSet.KanComplex.π.map f hf a = SSet.KanComplex.π.map g (h ▸ hf) a := by
  subst h
  rfl

/-- The presheaf of groups `V ↦ π_{n+1}(Y(V), y)` of an objectwise Kan simplicial presheaf. -/
def SPsh.piGrp (Y : SPsh S) [∀ V, SSet.KanComplex (Y.obj V)] (y : Y.BasePoint) (n : ℕ) :
    (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u} where
  obj V := GrpCat.of (SSet.KanComplex.π (n + 1) (Y.obj V) (y.pt V))
  map f := GrpCat.ofHom (SSet.KanComplex.π.mapHom (Y.map f) (y.map_pt f))
  map_id V := by
    ext a
    exact (pi_map_congr (Y.map_id V) _ a).trans (SSet.KanComplex.π.map_id a)
  map_comp f g := by
    ext a
    exact (pi_map_congr (Y.map_comp f g) _ a).trans
      (SSet.KanComplex.π.map_map (Y.map f) (y.map_pt f) (Y.map g) (y.map_pt g) a).symm

/-! ### `𝔾ₘ`-loops of a presheaf of groups -/

/-- The `𝔾ₘ`-loops of a presheaf of groups: `V ↦ ker (P(𝔾ₘ × V) ⟶ P(V))`, the restriction along
the unit section. -/
def gmLoops (P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u} where
  obj V := GrpCat.of (P.map ((SmFtSite.gmUnit S).app V.unop).op).hom.ker
  map {V W} f := GrpCat.ofHom
    (((P.map ((SmFtSite.gmProd S).map f.unop).op).hom.comp (Subgroup.subtype _)).codRestrict _
      fun x ↦ by
        have h : P.map ((SmFtSite.gmProd S).map f.unop).op ≫
            P.map ((SmFtSite.gmUnit S).app W.unop).op =
            P.map ((SmFtSite.gmUnit S).app V.unop).op ≫ P.map f := by
          rw [← P.map_comp, ← P.map_comp]
          exact congrArg P.map (congrArg Quiver.Hom.op ((SmFtSite.gmUnit S).naturality f.unop).symm)
        have hx := congrArg (fun g ↦ g.hom x.val) h
        simpa [MonoidHom.mem_ker.1 x.property] using hx)
  map_id V := by
    ext x
    have h : P.map ((SmFtSite.gmProd S).map (𝟙 V.unop)).op = 𝟙 _ :=
      (congrArg (fun g ↦ P.map g.op) ((SmFtSite.gmProd S).map_id V.unop)).trans (P.map_id _)
    exact congrArg (fun g ↦ g.hom x.val) h
  map_comp f g := by
    ext x
    have h : P.map ((SmFtSite.gmProd S).map (g.unop ≫ f.unop)).op =
        P.map ((SmFtSite.gmProd S).map f.unop).op ≫ P.map ((SmFtSite.gmProd S).map g.unop).op :=
      (congrArg (fun g ↦ P.map g.op) ((SmFtSite.gmProd S).map_comp g.unop f.unop)).trans
        (P.map_comp _ _)
    exact congrArg (fun g ↦ g.hom x.val) h

/-- The `w`-fold `𝔾ₘ`-loops `gmLoops (⋯ (gmLoops P))` of a presheaf of groups, by recursion on the
innermost loop: `gmLoopsIter (w + 1) P` is `gmLoopsIter w (gmLoops P)` by definition. This is
`gmLoops^[w] P` (`gmLoopsIter_eq_iterate`), but Lean's `Nat.iterate` recurses on the outermost
application, so `gmLoops^[w + 1] P` unfolds to `gmLoops (gmLoops^[w] P)` instead. The suspension
maps and the loop-space isomorphisms add a loop on the inside, and are built on this unfolding. -/
def gmLoopsIter : ℕ → ((SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) → (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}
  | 0, P => P
  | w + 1, P => gmLoopsIter w (gmLoops P)

@[simp]
lemma gmLoopsIter_zero (P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) : gmLoopsIter 0 P = P :=
  rfl

lemma gmLoopsIter_succ (w : ℕ) (P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) :
    gmLoopsIter (w + 1) P = gmLoopsIter w (gmLoops P) :=
  rfl

/-- The outermost loop of `gmLoopsIter (w + 1) P` can be taken last. -/
lemma gmLoopsIter_succ' : ∀ (w : ℕ) (P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}),
    gmLoopsIter (w + 1) P = gmLoops (gmLoopsIter w P)
  | 0, _ => rfl
  | w + 1, P => gmLoopsIter_succ' w (gmLoops P)

/-- `gmLoopsIter w` is the `w`-th iterate of `gmLoops`. -/
lemma gmLoopsIter_eq_iterate : ∀ (w : ℕ) (P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}),
    gmLoopsIter w P = gmLoops^[w] P
  | 0, _ => rfl
  | w + 1, P => (gmLoopsIter_succ' w P).trans (congrArg gmLoops (gmLoopsIter_eq_iterate w P))

/-! ### Pointed spaces -/

/-- The underlying simplicial presheaf of a pointed space. -/
abbrev MotSpaceFtOn.forget (S : Scheme.{u}) : MotSpaceFtOn S ⥤ SPsh S := SPshFrame.forget _

/-- The base point of a pointed space. -/
abbrev MotSpaceFtOn.basePoint (X : MotSpaceFtOn S) : ((MotSpaceFtOn.forget S).obj X).BasePoint :=
  SPshFrame.basePoint X

/-! ### The fibrant replacement of a pointed space

The frame's pointed layer (`Theory/Presheaf/SPshPointed.lean`) with the motivic frame. -/

lemma SPsh.BasePoint.ext {Y : SPsh S} {y y' : Y.BasePoint} (h : ∀ V, y.pt V = y'.pt V) :
    y = y' :=
  SPshFrame.BasePoint.ext h

/-- A simplicial presheaf with a base point, as a pointed space. -/
abbrev SPsh.BasePoint.toPointed {Y : SPsh S} (y : Y.BasePoint) : MotSpaceFtOn S :=
  SPshFrame.BasePoint.toPointed y

lemma SPsh.BasePoint.forget_toPointed {Y : SPsh S} (y : Y.BasePoint) :
    (MotSpaceFtOn.forget S).obj y.toPointed = Y := rfl

/-- The base point of the pointed space of a base point. -/
lemma SPsh.BasePoint.basePoint_toPointed {Y : SPsh S} (y : Y.BasePoint) :
    y.toPointed.basePoint = y :=
  SPshFrame.BasePoint.basePoint_toPointed y

namespace MotSpaceFtOn

open SPsh

/-- The motivic fibrant replacement of a pointed space: the fibrant replacement of the underlying
presheaf, pointed by the image of the base point. -/
def fibrantReplacement (X : MotSpaceFtOn S) : MotSpaceFtOn S :=
  (motivicFrame S).pointedFibrantReplacement X

/-- The fibrant replacement of a pointed space is motivically fibrant. -/
theorem isMotivicFibrant_fibrantReplacement (X : MotSpaceFtOn S) :
    IsMotivicFibrant ((forget S).obj X.fibrantReplacement) :=
  (motivicFrame S).isFibrant_pointedFibrantReplacement X

/-- A pointed space is fibrant when its underlying presheaf is motivically fibrant. -/
abbrev IsFibrant (Z : MotSpaceFtOn S) : Prop := (motivicFrame S).PointedFibrant Z

/-- The underlying presheaf of a fibrant pointed space is motivically fibrant. -/
theorem IsFibrant.out {Z : MotSpaceFtOn S} [h : Z.IsFibrant] :
    IsMotivicFibrant ((forget S).obj Z) :=
  SPshFrame.PointedFibrant.out (self := h)

/-- The values of the underlying presheaf of a fibrant pointed space are Kan complexes. -/
instance (Z : MotSpaceFtOn S) [Z.IsFibrant] (V : (SmFtSite S)ᵒᵖ) :
    SSet.KanComplex (((forget S).obj Z).obj V) :=
  (IsFibrant.out (Z := Z)).kanComplex V.unop

/-- The values of a fibrant pointed space are Kan complexes. -/
instance (Z : MotSpaceFtOn S) [Z.IsFibrant] (V : (SmFtSite S)ᵒᵖ) :
    SSet.KanComplex (Z.obj V).right :=
  (IsFibrant.out (Z := Z)).kanComplex V.unop

/-- The fibrant replacement of a pointed space is fibrant. -/
instance (X : MotSpaceFtOn S) : X.fibrantReplacement.IsFibrant :=
  ⟨isMotivicFibrant_fibrantReplacement X⟩

/-- The presheaf of groups `V ↦ π_{n+1}(Z(V))` of a fibrant pointed space. -/
def piGrp (Z : MotSpaceFtOn S) [Z.IsFibrant] (n : ℕ) : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u} :=
  SPsh.piGrp ((forget S).obj Z) Z.basePoint n

end MotSpaceFtOn

/-! ### The homotopy sheaves -/

/-- Affine smooth `S`-schemes are quasi-compact and separated: the inclusion into the site of finite
type. -/
def AffSmSite.toSmFt (S : Scheme.{u}) : AffSmSite S ⥤ SmFtSite S :=
  ObjectProperty.lift _ (AffSmSite.toSm S) fun U ↦
    ⟨(inferInstance : CompactSpace (Spec U.left.unop)),
      (inferInstance : (Spec U.left.unop).IsSeparated)⟩

variable (S) in
/-- The Nisnevich sheaf on `Sm/S` of a presheaf on the site of finite type, as a functor, for any
coefficients `A`: restricted to the affine smooth schemes, sheafified there, and carried to `Sm/S`
by the equivalence of the sheaves on the two sites. -/
def nisSheafify (A : Type (u + 1)) [Category.{u} A]
    [HasSheafify (AffSmSite.nisnevichTopology S) A]
    [((AffSmSite.toSm S).sheafPushforwardContinuous A
      (AffSmSite.nisnevichTopology S) (smNisnevichTopology S)).IsEquivalence] :
    ((SmFtSite S)ᵒᵖ ⥤ A) ⥤ Sheaf (smNisnevichTopology S) A :=
  (Functor.whiskeringLeft _ _ _).obj (AffSmSite.toSmFt S).op ⋙
    presheafToSheaf (AffSmSite.nisnevichTopology S) A ⋙
    ((AffSmSite.toSm S).sheafPushforwardContinuous A
      (AffSmSite.nisnevichTopology S) (smNisnevichTopology S)).inv

/-- The Nisnevich sheaf of groups on `Sm/S`, written additively, of a presheaf of groups on the site
of finite type. -/
def grpSheafify (P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) :
    Sheaf (smNisnevichTopology S) AddGrpCat.{u} :=
  (nisSheafify S AddGrpCat.{u}).obj (P ⋙ GrpCat.toAddGrp)

variable (S) in
/-- The Nisnevich sheaf of abelian groups on `Sm/S` of the abelianization of a presheaf of groups
on the site of finite type, as a functor. -/
def abSheafifyFunctor : ((SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) ⥤ AbSheafOn S :=
  (Functor.whiskeringRight _ _ _).obj (GrpCat.abelianize ⋙ CommGrpCat.toAddCommGrp) ⋙
    nisSheafify S AddCommGrpCat.{u}

/-- The Nisnevich sheaf of abelian groups on `Sm/S` of the abelianization of a presheaf of groups
on the site of finite type. -/
def abSheafify (P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) : AbSheafOn S :=
  (abSheafifyFunctor S).obj P

/-- The presheaf of groups `V ↦ π_{n+1}` of the `w`-fold `𝔾ₘ`-loops of the fibrant replacement of
a pointed space `X`: the intersection of the kernels of the `w` restrictions
`π_{n+1}(R X(𝔾ₘ^w × V)) ⟶ π_{n+1}(R X(𝔾ₘ^{w-1} × V))` along the unit sections. -/
def motivicPiPresheaf (X : MotSpaceFtOn S) (n w : ℕ) : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u} :=
  gmLoopsIter w (X.fibrantReplacement.piGrp n)

instance (X : SPsh S) (V : (SmFtSite S)ᵒᵖ) :
    SSet.KanComplex (((SPsh.fibrantReplacement S).obj X).obj V) :=
  (SPsh.isMotivicFibrant_fibrantReplacement X).kanComplex V.unop

/-- The same presheaf from the fibrant replacement of the underlying simplicial presheaf, with the
image of the base point of `X` as its base point: the definition until 2026-12-16. -/
theorem motivicPiPresheaf_eq_piGrp_basePoint_map (X : MotSpaceFtOn S) (n w : ℕ) :
    motivicPiPresheaf X n w =
      gmLoopsIter w (SPsh.piGrp ((SPsh.fibrantReplacement S).obj ((MotSpaceFtOn.forget S).obj X))
        (X.basePoint.map ((SPsh.toFibrantReplacement S).app _)) n) :=
  congrArg (fun y ↦ gmLoopsIter w (SPsh.piGrp _ y n)) (SPsh.BasePoint.basePoint_toPointed _)

/-- The motivic homotopy sheaf `π_{n+1+w, w}(X)`, as a Nisnevich sheaf of groups. -/
def motivicPiGrp (X : MotSpaceFtOn S) (n w : ℕ) : Sheaf (smNisnevichTopology S) AddGrpCat.{u} :=
  grpSheafify (motivicPiPresheaf X n w)

/-- The abelianization of the motivic homotopy sheaf `π_{n+1+w, w}(X)`, as a Nisnevich sheaf of
abelian groups. -/
def motivicPiAb (X : MotSpaceFtOn S) (n w : ℕ) : AbSheafOn S :=
  abSheafify (motivicPiPresheaf X n w)

end AtlasOfSpheres
