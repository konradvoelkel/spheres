import AtlasOfSpheres.Theory.Presheaf.SPshCotensor
import AtlasOfSpheres.Theory.Presheaf.SPshPointed
import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Closed

/-!
# Pointed mapping spaces and homotopy fibres in the frame

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The loop objects of fibrant pointed spaces in the frame of `SPshFrame.lean`, common to the motivic
spaces (`Theory/Motivic/MotivicLoops.lean`) and the `C₂`-spaces (`Theory/Stable/C2/C2Loops.lean`).
Everything is objectwise TauCeti's pointed mapping simplicial set `Map_*(K, -)`
(`PointedSSet.ihom`), so that its fibration sequences apply to the values.

## Main definitions and results

* `SPshFrame.mapsFrom C K`: `Z ↦ Map_*(K, Z(-))`, for a pointed simplicial set `K`. Its underlying
  presheaf is the fibre of the restriction `Z ^ K ⟶ Z ^ Δ[0]` to the base point of `K` over the base
  point of `Z` (TauCeti's `basedMaps_isPullback`, objectwise), so it is fibrant when `Z` is
  (`SPshFrame.isFibrant_mapsFrom`), by the cotensor theorem (`SPshCotensor.lean`) and base change.
* For a based monomorphism `i : K ⟶ L`, the restriction `Map_*(L, Z) ⟶ Map_*(K, Z)` has the right
  lifting property against `J` (`SPshFrame.rlp_mapsFromPre`): it is the base change of
  `Z ^ L ⟶ Z ^ K` along the inclusion of the based maps (`PointedSSet.basedMaps_isPullback_pre`).
* `SPshFrame.homotopyFiber f`: the homotopy fibre of a map `f : Z ⟶ W` of pointed spaces, the
  pullback of the based paths `Map_*(Δ[1], W) ⟶ Map_*(∂Δ[1], W)` (`Δ[1]` and `∂Δ[1]` pointed at the
  vertex `1`) along `Z ⟶ W ⟶ Map_*(∂Δ[1], W)`, the second map `w ↦ (0 ↦ w, 1 ↦ *)`
  (`SPshFrame.toMapsFromBoundary`). Over `V`: a point `z` of `Z(V)` with a path in `W(V)` from
  `f z` to the base point. Fibrant when `Z` and `W` are (`SPshFrame.isFibrant_homotopyFiber`): the
  map to `Z` is a base change of the path fibration of `W`. A map to `Z` that composes to the base
  point gives a map to the homotopy fibre, with the constant path
  (`SPshFrame.homotopyFiberLift`).
* `SPshFrame.homotopyFiberMap` on commutative squares, with identities and composition.
* `SPshFrame.curryConst K`: a map `K ∧ E ⟶ F` from the smash product with a constant pointed
  simplicial set as a map `E ⟶ Map_*(K, F)`, objectwise TauCeti's adjunction, with its
  naturality (`curryConst_comp`, `comp_curryConst`, `curryConst_mapsFromPre`) and the map
  `w ↦ (0 ↦ w, 1 ↦ *)` as such an adjoint (`comp_toMapsFromBoundary`).
* `SPshFrame.loops C`: simplicial loops `Map_*(S¹, -)`, `S¹ = Δ[1]/∂Δ[1]`.

## Generality

As `SPshCotensor.lean`.

## References

None read for this file: everything is objectwise TauCeti's pointed mapping simplicial set.
-/

universe w u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial TauCeti

noncomputable section

namespace AtlasOfSpheres

namespace SPshFrame

variable {C : Type w} [Category.{u} C]

variable (C) in
/-- `Z ↦ Map_*(K, Z)`: the pointed mapping space from a pointed simplicial set, objectwise. -/
def mapsFrom (K : PointedSSet.{u}) : (Cᵒᵖ ⥤ PointedSSet.{u}) ⥤ Cᵒᵖ ⥤ PointedSSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj (PointedSSet.ihom K)

variable (C) in
/-- The constant presheaf at a point is terminal. -/
def isTerminalConstPoint : IsTerminal ((const C).obj (Δ[0] : SSet.{u})) :=
  IsTerminal.ofUniqueHom
    (fun X ↦ { app _ := SSet.stdSimplex.isTerminalObj₀.from _
               naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ })
    (fun X m ↦ by ext U : 2; exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The inclusion of the based maps into all maps. -/
def basedMapsι (K : PointedSSet.{u}) (Z : Cᵒᵖ ⥤ PointedSSet.{u}) :
    (forget C).obj ((mapsFrom C K).obj Z) ⟶ ((cotensor C).obj (op K.right)).obj ((forget C).obj Z)
    where
  app U := (PointedSSet.basedMaps K (Z.obj U)).ι
  naturality _ _ f := PointedSSet.ihom_map_right_comp_ι K (Z.map f)

/-- The constant map at the base point, as a map from the point. -/
def pointRestriction (Z : Cᵒᵖ ⥤ PointedSSet.{u}) :
    (const C).obj (Δ[0] : SSet.{u}) ⟶
      ((cotensor C).obj (op Δ[0])).obj ((forget C).obj Z) where
  app U := PointedSSet.pointRestriction (Z.obj U) Δ[0]
  naturality _ _ f := (Category.id_comp _).trans
    (PointedSSet.pointRestriction_comp_ihom_map (Z.map f) Δ[0]).symm

/-- The based maps are the fibre of the restriction to the base point of `K`, over the base
point of `Z`. -/
lemma isPullback_basedMapsι (K : PointedSSet.{u}) (Z : Cᵒᵖ ⥤ PointedSSet.{u}) :
    IsPullback (basedMapsι K Z) ((isTerminalConstPoint C).from _)
      (((cotensor C).map K.hom.op).app ((forget C).obj Z)) (pointRestriction Z) :=
  IsPullback.of_forall_isPullback_app fun U ↦ PointedSSet.basedMaps_isPullback K (Z.obj U)

/-- The base point of a pointed simplicial set is a monomorphism. -/
instance (K : PointedSSet.{u}) : Mono K.hom :=
  SSet.stdSimplex.isTerminalObj₀.mono_from _

/-- Restriction of based maps along a based map `i : K ⟶ L`, objectwise. -/
def mapsFromPre {K L : PointedSSet.{u}} (i : K ⟶ L) : mapsFrom C L ⟶ mapsFrom C K :=
  (Functor.whiskeringRight _ _ _).map (MonoidalClosed.pre i)

/-- Based maps from `L` are the maps from `L` whose restriction to `K` is based. -/
lemma _root_.TauCeti.PointedSSet.basedMaps_isPullback_pre {K L : PointedSSet.{u}} (i : K ⟶ L)
    (E : PointedSSet.{u}) :
    IsPullback (PointedSSet.basedMaps L E).ι ((MonoidalClosed.pre i).app E).right
      ((MonoidalClosed.pre i.right).app E.right) (PointedSSet.basedMaps K E).ι := by
  have hw := (PointedSSet.pre_right_comp_ι i E).symm
  have hL : L.hom = K.hom ≫ i.right := (Under.w i).symm
  let lift (s : PullbackCone ((MonoidalClosed.pre i.right).app E.right)
      (PointedSSet.basedMaps K E).ι) : s.pt ⟶ (PointedSSet.basedMaps L E).toSSet :=
    SSet.Subcomplex.lift s.fst ((PointedSSet.range_le_basedMaps_iff L E _).2 (by
      rw [hL, MonoidalClosed.pre_map, NatTrans.comp_app, ← Category.assoc, s.condition,
        Category.assoc, PointedSSet.basedMaps_ι_comp_pre, PointedSSet.comp_pointRestriction]))
  exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw lift
    (fun _ ↦ SSet.Subcomplex.lift_ι _ _)
    (fun s ↦ (cancel_mono (PointedSSet.basedMaps K E).ι).1
      ((Category.assoc _ _ _).trans
        ((congrArg (lift s ≫ ·) (PointedSSet.pre_right_comp_ι i E)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (SSet.Subcomplex.lift_ι _ _)).trans s.condition)))))
    (fun s m hm _ ↦ (cancel_mono (PointedSSet.basedMaps L E).ι).1
      (hm.trans (SSet.Subcomplex.lift_ι _ _).symm)))

/-- Based maps from `L` are the maps from `L` whose restriction to `K` is based, objectwise. -/
lemma isPullback_basedMapsι_pre {K L : PointedSSet.{u}} (i : K ⟶ L) (Z : Cᵒᵖ ⥤ PointedSSet.{u}) :
    IsPullback (basedMapsι L Z) ((forget C).map ((mapsFromPre i).app Z))
      (((cotensor C).map i.right.op).app ((forget C).obj Z)) (basedMapsι K Z) :=
  IsPullback.of_forall_isPullback_app fun U ↦
    PointedSSet.basedMaps_isPullback_pre i (Z.obj U)

/-- `z ↦ (0 ↦ z, 1 ↦ *)`: a point of `Z` as a based map from the boundary of the interval. -/
def toMapsFromBoundary (Z : Cᵒᵖ ⥤ PointedSSet.{u}) :
    Z ⟶ (mapsFrom C PtSSet.boundaryInterval).obj Z :=
  Functor.whiskerLeft Z PtSSet.toEnds

/-- `w ↦ (0 ↦ w, 1 ↦ *)` is natural. -/
lemma toMapsFromBoundary_naturality {Z W : Cᵒᵖ ⥤ PointedSSet.{u}} (φ : Z ⟶ W) :
    φ ≫ toMapsFromBoundary W = toMapsFromBoundary Z ≫ (mapsFrom C PtSSet.boundaryInterval).map φ :=
  NatTrans.ext (funext fun V ↦ PtSSet.toEnds.naturality (φ.app V))

/-- **The homotopy fibre of a map of pointed spaces** `f : Z ⟶ W`: over `V`, a point `z` of
`Z(V)` with a path in `W(V)` from `f z` to the base point. -/
def homotopyFiber {Z W : Cᵒᵖ ⥤ PointedSSet.{u}} (f : Z ⟶ W) : Cᵒᵖ ⥤ PointedSSet.{u} :=
  pullback ((mapsFromPre PtSSet.boundaryIntervalι).app W) (f ≫ toMapsFromBoundary W)

/-- The map from the homotopy fibre of `f : Z ⟶ W` to `Z`. -/
def homotopyFiberπ {Z W : Cᵒᵖ ⥤ PointedSSet.{u}} (f : Z ⟶ W) : homotopyFiber f ⟶ Z :=
  pullback.snd _ _

/-- A map to `Z` that composes with `f` to the base point, as a map to the homotopy fibre: with
the constant path at the base point. -/
def homotopyFiberLift {A Z W : Cᵒᵖ ⥤ PointedSSet.{u}} (f : Z ⟶ W) (g : A ⟶ Z) (hg : g ≫ f = 0) :
    A ⟶ homotopyFiber f :=
  pullback.lift 0 g (zero_comp.trans
    (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toMapsFromBoundary W) hg).trans
      zero_comp)).symm))

/-- The lift to the homotopy fibre followed by its projection is the given map. -/
@[reassoc]
lemma homotopyFiberLift_π {A Z W : Cᵒᵖ ⥤ PointedSSet.{u}} (f : Z ⟶ W) (g : A ⟶ Z)
    (hg : g ≫ f = 0) : homotopyFiberLift f g hg ≫ homotopyFiberπ f = g :=
  pullback.lift_snd _ _ _

/-- The map of homotopy fibres of a commutative square `f ≫ b = a ≫ f'`. -/
def homotopyFiberMap {Z W Z' W' : Cᵒᵖ ⥤ PointedSSet.{u}} {f : Z ⟶ W} {f' : Z' ⟶ W'} (a : Z ⟶ Z')
    (b : W ⟶ W') (h : f ≫ b = a ≫ f') : homotopyFiber f ⟶ homotopyFiber f' :=
  pullback.map _ _ _ _ ((mapsFrom C PtSSet.interval).map b) a
    ((mapsFrom C PtSSet.boundaryInterval).map b)
    ((mapsFromPre PtSSet.boundaryIntervalι).naturality b).symm
    (by rw [Category.assoc, ← toMapsFromBoundary_naturality, ← Category.assoc, h,
      Category.assoc])

/-- The map of homotopy fibres lies over the given map. -/
@[reassoc]
lemma homotopyFiberMap_π {Z W Z' W' : Cᵒᵖ ⥤ PointedSSet.{u}} {f : Z ⟶ W} {f' : Z' ⟶ W'}
    (a : Z ⟶ Z') (b : W ⟶ W') (h : f ≫ b = a ≫ f') :
    homotopyFiberMap a b h ≫ homotopyFiberπ f' = homotopyFiberπ f ≫ a :=
  pullback.lift_snd _ _ _

/-- The map of homotopy fibres of the identity square is the identity. -/
lemma homotopyFiberMap_id {Z W : Cᵒᵖ ⥤ PointedSSet.{u}} (f : Z ⟶ W) :
    homotopyFiberMap (𝟙 Z) (𝟙 W) (by simp) = 𝟙 (homotopyFiber f) := by
  apply pullback.hom_ext <;> simp [homotopyFiberMap, homotopyFiber, pullback.map]

/-- The map of homotopy fibres of a pasted square is the composite. -/
lemma homotopyFiberMap_comp {Z W Z' W' Z'' W'' : Cᵒᵖ ⥤ PointedSSet.{u}} {f : Z ⟶ W}
    {f' : Z' ⟶ W'} {f'' : Z'' ⟶ W''} (a : Z ⟶ Z') (b : W ⟶ W') (h : f ≫ b = a ≫ f')
    (a' : Z' ⟶ Z'') (b' : W' ⟶ W'') (h' : f' ≫ b' = a' ≫ f'') :
    homotopyFiberMap (a ≫ a') (b ≫ b') (by rw [← Category.assoc, h, Category.assoc, h',
      Category.assoc]) = homotopyFiberMap a b h ≫ homotopyFiberMap a' b' h' := by
  apply pullback.hom_ext <;> simp [homotopyFiberMap, homotopyFiber, pullback.map]

/-- The path of a point of the homotopy fibre. -/
def homotopyFiberPath {Z W : Cᵒᵖ ⥤ PointedSSet.{u}} (f : Z ⟶ W) :
    homotopyFiber f ⟶ (mapsFrom C PtSSet.interval).obj W :=
  pullback.fst _ _

/-- The path ends at the image of the point and at the base point. -/
lemma homotopyFiberPath_condition {Z W : Cᵒᵖ ⥤ PointedSSet.{u}} (f : Z ⟶ W) :
    homotopyFiberPath f ≫ (mapsFromPre PtSSet.boundaryIntervalι).app W =
      homotopyFiberπ f ≫ f ≫ toMapsFromBoundary W :=
  pullback.condition

/-- Maps to the homotopy fibre agree when their paths and points agree. -/
lemma homotopyFiber_hom_ext {A Z W : Cᵒᵖ ⥤ PointedSSet.{u}} {f : Z ⟶ W}
    {g g' : A ⟶ homotopyFiber f} (h₁ : g ≫ homotopyFiberPath f = g' ≫ homotopyFiberPath f)
    (h₂ : g ≫ homotopyFiberπ f = g' ≫ homotopyFiberπ f) : g = g' :=
  pullback.hom_ext h₁ h₂

/-- The path of the map of homotopy fibres is the image of the path. -/
@[reassoc]
lemma homotopyFiberMap_path {Z W Z' W' : Cᵒᵖ ⥤ PointedSSet.{u}} {f : Z ⟶ W} {f' : Z' ⟶ W'}
    (a : Z ⟶ Z') (b : W ⟶ W') (h : f ≫ b = a ≫ f') :
    homotopyFiberMap a b h ≫ homotopyFiberPath f' =
      homotopyFiberPath f ≫ (mapsFrom C PtSSet.interval).map b :=
  pullback.lift_fst _ _ _

/-! ### Adjoints of maps from a smash product with a constant -/

/-- The adjoint `E ⟶ Map_*(K, F)` of a map `K ∧ E ⟶ F` from the smash product with a constant
pointed simplicial set, objectwise TauCeti's adjunction. -/
def curryConst (K : PointedSSet.{u}) {E F : Cᵒᵖ ⥤ PointedSSet.{u}}
    (φ : (Functor.const _).obj K ⊗ E ⟶ F) : E ⟶ (mapsFrom C K).obj F where
  app V := MonoidalClosed.curry (φ.app V)
  naturality _ W f :=
    (MonoidalClosed.curry_natural_left _ _).symm.trans
      ((congrArg MonoidalClosed.curry
        ((congrArg (· ≫ φ.app W) (id_tensorHom K (E.map f)).symm).trans (φ.naturality f))).trans
        (MonoidalClosed.curry_natural_right _ _))

/-- The adjoint is natural in the target. -/
lemma curryConst_comp (K : PointedSSet.{u}) {E F G : Cᵒᵖ ⥤ PointedSSet.{u}}
    (φ : (Functor.const _).obj K ⊗ E ⟶ F) (ψ : F ⟶ G) :
    curryConst K (φ ≫ ψ) = curryConst K φ ≫ (mapsFrom C K).map ψ :=
  NatTrans.ext (funext fun _ ↦ MonoidalClosed.curry_natural_right _ _)

/-- The adjoint is natural in the source. -/
lemma comp_curryConst (K : PointedSSet.{u}) {E' E F : Cᵒᵖ ⥤ PointedSSet.{u}} (f : E' ⟶ E)
    (φ : (Functor.const _).obj K ⊗ E ⟶ F) :
    f ≫ curryConst K φ = curryConst K ((Functor.const _).obj K ◁ f ≫ φ) :=
  NatTrans.ext (funext fun _ ↦ (MonoidalClosed.curry_natural_left _ _).symm)

/-- The adjoint followed by restriction along `i : K ⟶ L` is the adjoint of the map on
`K ∧ E`. -/
lemma curryConst_mapsFromPre {K L : PointedSSet.{u}} (i : K ⟶ L) {E F : Cᵒᵖ ⥤ PointedSSet.{u}}
    (φ : (Functor.const _).obj L ⊗ E ⟶ F) :
    curryConst L φ ≫ (mapsFromPre i).app F = curryConst K ((Functor.const _).map i ▷ E ≫ φ) :=
  NatTrans.ext (funext fun _ ↦ MonoidalClosed.curry_pre_app _ _)

/-- A map followed by `w ↦ (0 ↦ w, 1 ↦ *)` is the adjoint of the map on `∂Δ[1] ∧ E ≅ E`. -/
lemma comp_toMapsFromBoundary {E F : Cᵒᵖ ⥤ PointedSSet.{u}} (g : E ⟶ F) :
    g ≫ toMapsFromBoundary F = curryConst PtSSet.boundaryInterval
      ((Functor.const _).map PtSSet.boundaryIntervalToUnit ▷ E ≫ (λ_ E).hom ≫ g) := by
  refine NatTrans.ext (funext fun V ↦ ?_)
  change g.app V ≫ (MonoidalClosed.curry (λ_ (F.obj V)).hom ≫
    (MonoidalClosed.pre PtSSet.boundaryIntervalToUnit).app (F.obj V)) = _
  rw [MonoidalClosed.curry_pre_app, ← MonoidalClosed.curry_natural_left]
  congr 1
  change _ ◁ g.app V ≫ _ ≫ _ = _ ▷ _ ≫ _ ≫ _
  rw [whisker_exchange_assoc, leftUnitor_naturality]
  rfl

variable (C) in
/-- Simplicial loops `Map_*(S¹, -)`, objectwise; `S¹ = Δ[1]/∂Δ[1]` (`PtSSet.circle`). -/
def loops : (Cᵒᵖ ⥤ PointedSSet.{u}) ⥤ Cᵒᵖ ⥤ PointedSSet.{u} := mapsFrom C PtSSet.circle

/-! ### Fibrancy -/

variable (F : SPshFrame C)

/-- A presheaf with a map with the right lifting property against `J` to a fibrant presheaf is
fibrant. -/
lemma IsFibrant.of_rlp {X Y : Cᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) (hf : F.J.rlp f)
    (hY : F.IsFibrant Y) : F.IsFibrant X := by
  have h : F.J.rlp (f ≫ terminal.from Y) := MorphismProperty.comp_mem _ _ _ hf hY
  rwa [terminalIsTerminal.hom_ext (f ≫ terminal.from Y) (terminal.from X)] at h

variable [MonoidalClosed (Cᵒᵖ ⥤ SSet.{u})] [HasLimitsOfShape Cᵒᵖ SSet.{u}] {F}
  (D : CotensorData F)

include D in
/-- The pointed mapping space into a fibrant space is fibrant. -/
theorem isFibrant_mapsFrom (K : PointedSSet.{u}) (Z : Cᵒᵖ ⥤ PointedSSet.{u})
    (hZ : F.IsFibrant ((forget C).obj Z)) :
    F.IsFibrant ((forget C).obj ((mapsFrom C K).obj Z)) :=
  (F.isFibrant_iff_of_isTerminal _ (isTerminalConstPoint C)).2
    (MorphismProperty.of_isPullback (isPullback_basedMapsι K Z)
      (IsFibrant.rlp_cotensor_map D hZ K.hom))

include D in
/-- Restriction of based maps into a fibrant space along a based monomorphism has the right
lifting property against `J`. -/
theorem rlp_mapsFromPre {K L : PointedSSet.{u}} (i : K ⟶ L) [Mono i.right]
    (Z : Cᵒᵖ ⥤ PointedSSet.{u}) (hZ : F.IsFibrant ((forget C).obj Z)) :
    F.J.rlp ((forget C).map ((mapsFromPre i).app Z)) :=
  MorphismProperty.of_isPullback (isPullback_basedMapsι_pre i Z)
    (IsFibrant.rlp_cotensor_map D hZ i.right)

include D in
/-- The map from the homotopy fibre of `f : Z ⟶ W` to `Z` has the right lifting property against
`J`, for a fibrant `W`. -/
theorem rlp_homotopyFiberπ {Z W : Cᵒᵖ ⥤ PointedSSet.{u}} (f : Z ⟶ W)
    (hW : F.IsFibrant ((forget C).obj W)) :
    F.J.rlp ((forget C).map (homotopyFiberπ f)) :=
  MorphismProperty.of_isPullback
    ((IsPullback.of_hasPullback ((mapsFromPre PtSSet.boundaryIntervalι).app W)
      (f ≫ toMapsFromBoundary W)).map (forget C))
    (rlp_mapsFromPre D PtSSet.boundaryIntervalι W hW)

include D in
/-- **The homotopy fibre of a map of fibrant pointed spaces is fibrant.** -/
theorem isFibrant_homotopyFiber {Z W : Cᵒᵖ ⥤ PointedSSet.{u}} (f : Z ⟶ W)
    (hZ : F.IsFibrant ((forget C).obj Z)) (hW : F.IsFibrant ((forget C).obj W)) :
    F.IsFibrant ((forget C).obj (homotopyFiber f)) :=
  IsFibrant.of_rlp F _ (rlp_homotopyFiberπ D f hW) hZ

include D in
/-- The simplicial loops of a fibrant pointed space are fibrant. -/
theorem isFibrant_loops (Z : Cᵒᵖ ⥤ PointedSSet.{u}) (hZ : F.IsFibrant ((forget C).obj Z)) :
    F.IsFibrant ((forget C).obj ((loops C).obj Z)) :=
  isFibrant_mapsFrom D _ Z hZ

end SPshFrame

end AtlasOfSpheres
