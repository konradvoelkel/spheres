import AtlasOfSpheres.Theory.Motivic.GmLaurent
import AtlasOfSpheres.Theory.Motivic.GmSheaf
import AtlasOfSpheres.Theory.Motivic.MotivicDiscreteLoops
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Sites.Nisnevich.DistinguishedSquare.Sheaf
/-!
# `𝔾ₘ` is a local discrete space

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Over a reduced scheme `S` the pointed space `𝔾ₘ` satisfies the conditions of `MotivicDiscrete.lean`
(`isLocalDiscrete_gm`): its values are discrete, it sends distinguished squares to pullback squares
because it is representable, and it is `𝔸¹`-invariant because every invertible function on
`𝔸¹ × U` comes from the reduced scheme `U`. Its vertices are the invertible functions
(`gmVertexIso`), and the sphere `S^{1,1}` of the atlas is `𝔾ₘ` (`motSphereFtIsoGm`).

So the presheaf of sets behind `π_{w,w}(S^{1,1})` is the one of the `w`-fold `𝔾ₘ`-loops of the
invertible functions (`motivicPiSetPresheafSphereIso`). The sheaves are in `MotivicGmValues.lean`.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti
open TauCeti.AlgebraicGeometry.Scheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-! ### `𝔾ₘ` is local -/

/-- A scheme over `S` that is smooth over the reduced scheme `S` is reduced. -/
instance [AlgebraicGeometry.IsReduced S] (V : SmFtSite S) :
    AlgebraicGeometry.IsReduced V.scheme :=
  V.str.isReduced_of_smooth

/-- The points of a smooth `S`-scheme `G`, on the site of finite type. -/
def pointsFt (G : SmSite S) : (SmFtSite S)ᵒᵖ ⥤ Type u := (SmFtSite.toSm S).op ⋙ yoneda.obj G

/-- A representable presheaf sends distinguished squares to pullback squares. -/
lemma isPullback_pointsFt (G : SmSite S) (D : SmFtSite.DistSquare S) :
    IsPullback ((pointsFt G).map D.j.op) ((pointsFt G).map D.p.op) ((pointsFt G).map D.wu.op)
      ((pointsFt G).map D.wv.op) := by
  have hF : Presieve.IsSheaf nisnevichTopology (yoneda.obj G.left) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have hS : Presieve.IsSheaf nisnevichTopology (yoneda.obj S) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have sq := (Types.isPullback_iff _ _ _ _).1 (D.Q.isPullback_of_isSheaf hF)
  have sq' := (Types.isPullback_iff _ _ _ _).1 (D.Q.isPullback_of_isSheaf hS)
  refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, fun s t h ↦ ?_, fun a b h ↦ ?_⟩
  · rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, D.comm]
  · exact MorphismProperty.Over.Hom.ext (sq.2.1 _ _
      ⟨congrArg (fun x ↦ x.left) h.1, congrArg (fun x ↦ x.left) h.2⟩)
  · obtain ⟨x, hx₁, hx₂⟩ := sq.2.2 a.left b.left (congrArg (fun x ↦ x.left) h)
    have w : x ≫ G.hom = D.X.str := sq'.2.1 _ _
      ⟨(Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ G.hom) hx₁).trans (MorphismProperty.Over.w a)),
        (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ G.hom) hx₂).trans (MorphismProperty.Over.w b))⟩
    exact ⟨MorphismProperty.Over.homMk x w, MorphismProperty.Over.Hom.ext hx₁,
      MorphismProperty.Over.Hom.ext hx₂⟩

/-- The zero section of the affine line. -/
def SmFtSite.affineLineZero (U : SmFtSite S) : U ⟶ U.affineLine :=
  SmFtSite.homMk (AffineSpace.homOfVector (𝟙 _) 0)
    ((AffineSpace.homOfVector_over_assoc _ _ _).trans (Category.id_comp _))

/-- The zero section of the affine line is a section of its projection. -/
lemma SmFtSite.affineLineZero_π (U : SmFtSite S) : U.affineLineZero ≫ U.affineLineπ = 𝟙 U :=
  SmFtSite.hom_ext (AffineSpace.homOfVector_over _ _)

/-- **`𝔾ₘ` is `𝔸¹`-invariant on reduced schemes.** -/
lemma isIso_pointsFt_gmSm_affineLine [AlgebraicGeometry.IsReduced S] (U : SmFtSite S) :
    IsIso ((pointsFt (gmSm S)).map U.affineLineπ.op) := by
  rw [isIso_iff_bijective]
  constructor
  · intro x y h
    have h' (z : (pointsFt (gmSm S)).obj (op U)) : (pointsFt (gmSm S)).map U.affineLineZero.op
        ((pointsFt (gmSm S)).map U.affineLineπ.op z) = z :=
      MorphismProperty.Over.Hom.ext (AffineSpace.homOfVector_over_assoc _ _ _ |>.trans
        (Category.id_comp _))
    rw [← h' x, h, h' y]
  · intro x
    refine ⟨(pointsFt (gmSm S)).map U.affineLineZero.op x, ?_⟩
    let a : U.affineLine.scheme ⟶ (gmScheme S).left := x.left
    let z : U.scheme ⟶ U.affineLine.scheme := U.affineLineZero.hom.left
    let q : U.affineLine.scheme ⟶ U.scheme := U.affineLineπ.hom.left
    have ha : a ≫ (gmScheme S).hom = U.affineLine.str := MorphismProperty.Over.w x
    have hz : z ≫ U.affineLine.str = U.str := MorphismProperty.Over.w U.affineLineZero.hom
    have hq : q ≫ U.str = U.affineLine.str := MorphismProperty.Over.w U.affineLineπ.hom
    have hzq : z ≫ q = 𝟙 _ := congrArg (fun t ↦ t.hom.left) U.affineLineZero_π
    have key : q ≫ z ≫ a = a := by
      refine gmPoint_ext (by rw [Category.assoc, Category.assoc, ha, hz, hq]) ?_
      refine div_eq_one.1 (eq_one_of_unitsMap_zero PUnit.{u + 1} _ ?_)
      change unitsMap z (unitsMap (q ≫ z ≫ a) _ / unitsMap a _) = 1
      rw [map_div, ← unitsMap_comp, ← unitsMap_comp, reassoc_of% hzq, div_self']
    exact MorphismProperty.Over.Hom.ext key

/-- A pullback square of sets is a pullback square of discrete simplicial sets. -/
lemma isPullback_const {P Q R T : Type u} {a : P ⟶ Q} {b : P ⟶ R} {c : Q ⟶ T} {d : R ⟶ T}
    (h : IsPullback a b c d) :
    IsPullback ((Functor.const SimplexCategoryᵒᵖ).map a) ((Functor.const SimplexCategoryᵒᵖ).map b)
      ((Functor.const _).map c) ((Functor.const _).map d) :=
  h.map _

/-- **`𝔾ₘ` is a local discrete space**, over a reduced scheme: descent for distinguished squares,
because it is representable, and `𝔸¹`-invariance. -/
instance isLocalDiscrete_gm [AlgebraicGeometry.IsReduced S] :
    (MotSpaceFtOn.gm S).IsLocalDiscrete where
  out :=
    { discrete := fun V ↦ inferInstanceAs (IsDiscreteSSet
        ((Functor.const SimplexCategoryᵒᵖ).obj ((pointsFt (gmSm S)).obj V)))
      empty := fun V hV ↦ by
        have h₀ : IsInitial V.scheme := isInitialOfIsEmpty
        have : Unique ((pointsFt (gmSm S)).obj (op V)) :=
          { default := MorphismProperty.Over.homMk (h₀.to _) (h₀.hom_ext _ _)
            uniq := fun x ↦ MorphismProperty.Over.Hom.ext (h₀.hom_ext _ _) }
        exact ⟨((Types.isTerminalEquivUnique _).symm this).isTerminalObj
          (Functor.const SimplexCategoryᵒᵖ)⟩
      square := fun D ↦ isPullback_const (isPullback_pointsFt (gmSm S) D)
      affineLine := fun U ↦
        have := isIso_pointsFt_gmSm_affineLine U
        inferInstanceAs (IsIso ((Functor.const SimplexCategoryᵒᵖ).map
          ((pointsFt (gmSm S)).map U.affineLineπ.op))) }

/-! ### The points of `𝔾ₘ` -/

variable (S) in
/-- The presheaf of invertible functions on the site of finite type. -/
def unitsFt : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u} where
  obj V := GrpCat.of Γ(V.unop.scheme, ⊤)ˣ
  map f := GrpCat.ofHom (unitsMap f.unop.hom.left)
  map_id V := by
    ext x : 2
    exact unitsMap_id x
  map_comp f g := by
    ext x : 2
    exact unitsMap_comp g.unop.hom.left f.unop.hom.left x

/-- The points of `𝔾ₘ` are the invertible functions. -/
def gmPointsEquiv (V : SmFtSite S) :
    ((SmFtSite.toSm S).obj V ⟶ gmSm S) ≃ Γ(V.scheme, ⊤)ˣ where
  toFun x := unitsMap x.left (gmFunOn S)
  invFun v := MorphismProperty.Over.homMk
    ((GroupScheme.Gm.pointsMulEquiv (Over.mk V.str)).symm v).left
    (Over.w ((GroupScheme.Gm.pointsMulEquiv (Over.mk V.str)).symm v))
  left_inv x := MorphismProperty.Over.Hom.ext (gmPoint_ext
    ((Over.w ((GroupScheme.Gm.pointsMulEquiv (Over.mk V.str)).symm _)).trans
      (MorphismProperty.Over.w x).symm)
    ((pointsMulEquiv_eq _).symm.trans (MulEquiv.apply_symm_apply _ _)))
  right_inv v := (pointsMulEquiv_eq _).symm.trans (MulEquiv.apply_symm_apply _ _)

variable (S) in
/-- The vertices of `𝔾ₘ` are the invertible functions. -/
def gmVertexIso : MotSpaceFtOn.VertexIso (MotSpaceFtOn.gm S) (unitsFt S) where
  equiv V := gmPointsEquiv V.unop
  naturality f x := unitsMap_comp f.unop.hom.left x.left (gmFunOn S)
  point V := by
    refine (unitsMap_comp V.unop.str (gmE S) (gmFunOn S)).trans ?_
    exact (congrArg (unitsMap V.unop.str) (gmE_unit S)).trans (map_one _)

/-! ### The spheres of weight one -/

namespace MotSpaceFtOn

/-- Being local and discrete is invariant under isomorphism. -/
lemma IsLocalDiscrete.of_iso {X Y : MotSpaceFtOn S} (e : X ≅ Y) [h : X.IsLocalDiscrete] :
    Y.IsLocalDiscrete := by
  let e' : (forget S).obj X ≅ (forget S).obj Y := (forget S).mapIso e
  exact ⟨{
    discrete := fun V ↦ have := h.out.discrete V; .of_iso (e'.app V)
    empty := fun V hV ↦ (h.out.empty V hV).map fun t ↦ t.ofIso (e'.app _)
    square := fun D ↦ (h.out.square D).of_iso (e'.app _) (e'.app _) (e'.app _) (e'.app _)
      (e'.hom.naturality _) (e'.hom.naturality _) (e'.hom.naturality _) (e'.hom.naturality _)
    affineLine := fun U ↦ by
      have := h.out.affineLine U
      have h' := e'.hom.naturality U.affineLineπ.op
      have : IsIso (e'.hom.app (op U) ≫ ((forget S).obj Y).map U.affineLineπ.op) := by
        rw [← h']
        infer_instance
      exact IsIso.of_isIso_comp_left (e'.hom.app (op U)) _ }⟩

/-- The vertices along an isomorphism of pointed spaces. -/
def VertexIso.ofIso {X Y : MotSpaceFtOn S} {P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}}
    (v : VertexIso X P) (e : Y ≅ X) : VertexIso Y P where
  equiv V := (((Under.forget _ ⋙ (evaluation _ _).obj (op ⦋0⦌)).mapIso (e.app V)).toEquiv).trans
    (v.equiv V)
  naturality {V V'} f x := by
    have h := congrArg (fun t : Y.obj V ⟶ X.obj V' ↦ t.right.app (op ⦋0⦌) x) (e.hom.naturality f)
    exact (congrArg (v.equiv V') h).trans (v.naturality f _)
  point V := (congrArg (v.equiv V) (PointedSSet.app_point (e.hom.app V) _)).trans (v.point V)

end MotSpaceFtOn

variable (S) in
/-- The sphere `S^{1,1}` is `𝔾ₘ`: smashing with `S⁰` changes nothing. -/
def motSphereFtIsoGm : motSphereFt S 0 1 ≅ MotSpaceFtOn.gm S :=
  (MotSpaceOn.restrictFt S).mapIso
    ((λ_ (𝟙_ (MotSpaceOn S) ⊗ gmSpace S)) ≪≫ λ_ (gmSpace S))

/-- Over a reduced base, the sphere `S^{0,1} = 𝔾ₘ` is local discrete. -/
instance [AlgebraicGeometry.IsReduced S] : (motSphereFt S 0 1).IsLocalDiscrete :=
  .of_iso (motSphereFtIsoGm S).symm

/-- The presheaf of sets behind `π_{w,w}(𝔾ₘ)`: the `w`-fold `𝔾ₘ`-loops of the units. -/
def motivicPiSetPresheafSphereIso [AlgebraicGeometry.IsReduced S] (w : ℕ) :
    MotSpaceFtOn.motivicPiSetPresheaf (motSphereFt S 0 1) 0 w ≅
      gmLoopsIter w (unitsFt S) ⋙ forget GrpCat.{u} :=
  MotSpaceFtOn.motivicPiSetPresheafZeroIso _ ((gmVertexIso S).ofIso (motSphereFtIsoGm S)) w

end AtlasOfSpheres
