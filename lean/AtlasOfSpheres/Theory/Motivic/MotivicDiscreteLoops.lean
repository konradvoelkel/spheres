import AtlasOfSpheres.Theory.Motivic.MotivicDiscrete
import AtlasOfSpheres.Theory.Motivic.MotivicHomotopySet
import AtlasOfSpheres.Theory.Motivic.MotivicLiftUnique
import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.TrivialFibration
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

/-!
# Homotopy groups of discrete motivic spaces

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `X` be a pointed space over `S` whose values are discrete and which is local
(`SPsh.IsLocalDiscrete`), for example `𝔾ₘ` over a field. Then `X` is motivically fibrant
(`MotivicDiscrete.lean`) and the homotopy groups of its fibrant replacement `R X` are those of `X`:

* `X ⟶ R X` has a retraction `R X ⟶ X`, and it is objectwise a trivial fibration
  (`MotSpaceFtOn.rlp_discreteRetraction`), because the composite `R X ⟶ X ⟶ R X` is homotopic to
  the identity (`SPsh.exists_path_of_comp_eq`).
* Trivial fibrations pass to the derived `𝔾ₘ`-loops (`MotSpaceFtOn.rlp_gmHomotopyFiberMap`), and
  the derived `𝔾ₘ`-loops of a discrete space are discrete, with the `𝔾ₘ`-loops as vertices
  (`MotSpaceFtOn.VertexIso.gmHomotopyFiber`).

So `π_{n+1}` of `R X` vanishes (`MotSpaceFtOn.subsingleton_motivicPiPresheaf`), and if the vertices
of `X` are the underlying presheaf of sets of a presheaf of groups `P`, the presheaf of sets behind
`π_{w,w}(X)` is that of the `w`-fold `𝔾ₘ`-loops of `P`
(`MotSpaceFtOn.motivicPiSetPresheafZeroIso`).
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed AlgebraicGeometry Simplicial Opposite
  HomotopicalAlgebra SSet SSet.modelCategoryQuillen TauCeti


noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-- Right lifting properties and pullbacks: a map of pullbacks `P ×_E Q ⟶ P' ×_{E'} Q'` has the
right lifting property against `T` if `Q ⟶ Q'` has it and the corner map `P ⟶ E ×_{E'} P'` has
it. -/
theorem rlp_of_isPullback_of_corner {𝒞 : Type*} [Category* 𝒞] (T : MorphismProperty 𝒞)
    {F P Q E F' P' Q' E' C : 𝒞} {t : F ⟶ P} {q : F ⟶ Q} {p : P ⟶ E} {ρ : Q ⟶ E} {t' : F' ⟶ P'}
    {q' : F' ⟶ Q'} {p' : P' ⟶ E'} {ρ' : Q' ⟶ E'} (sq : IsPullback t q p ρ)
    (sq' : IsPullback t' q' p' ρ') {ξ : F ⟶ F'} {α : P ⟶ P'} {β : Q ⟶ Q'} {γ : E ⟶ E'}
    (ht : ξ ≫ t' = t ≫ α) (hq : ξ ≫ q' = q ≫ β) (hρ : ρ ≫ γ = β ≫ ρ')
    {f : C ⟶ E} {s : C ⟶ P'} (sqC : IsPullback f s γ p') {π : P ⟶ C} (hf : π ≫ f = p)
    (hs : π ≫ s = α) (hβ : T.rlp β) (hπ : T.rlp π) : T.rlp ξ := by
  intro A B j hj
  refine ⟨fun {a b} σ ↦ ?_⟩
  have := hβ j hj
  have := hπ j hj
  have σ₁ : CommSq (a ≫ q) j β (b ≫ q') :=
    ⟨by rw [Category.assoc, ← hq, σ.w_assoc]⟩
  have hb : (σ₁.lift ≫ ρ) ≫ γ = (b ≫ t') ≫ p' := by
    rw [Category.assoc, hρ, σ₁.fac_right_assoc, Category.assoc, Category.assoc, sq'.w]
  have σ₂ : CommSq (a ≫ t) j π (sqC.lift _ _ hb) := ⟨by
    apply sqC.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, hf, sqC.lift_fst, σ₁.fac_left_assoc,
        Category.assoc, sq.w]
    · rw [Category.assoc, Category.assoc, Category.assoc, hs, sqC.lift_snd, ← ht, σ.w_assoc]⟩
  have hl : σ₂.lift ≫ p = σ₁.lift ≫ ρ := by rw [← hf, σ₂.fac_right_assoc, sqC.lift_fst]
  refine ⟨⟨sq.lift σ₂.lift σ₁.lift hl, ?_, ?_⟩⟩
  · apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, σ₂.fac_left]
    · rw [Category.assoc, sq.lift_snd, σ₁.fac_left]
  · apply sq'.hom_ext
    · rw [Category.assoc, ht, sq.lift_fst_assoc, ← hs, σ₂.fac_right_assoc, sqC.lift_snd]
    · rw [Category.assoc, hq, sq.lift_snd_assoc, σ₁.fac_right]

/-! ### Based paths in a discrete simplicial set -/

namespace PtSSet

open SSet.KanComplex

variable (K : PointedSSet.{u}) [IsDiscreteSSet K.right]

/-- The based paths in a discrete simplicial set are a point. -/
lemma paths_hom_ext {T : SSet.{u}} (f g : T ⟶ (paths K).right) : f = g := by
  have hm : Mono ((MonoidalClosed.pre interval.hom).app K.right) := IsDiscreteSSet.mono_pre_δ 0
  have h := (PointedSSet.basedMaps_isPullback interval K).w
  refine (cancel_mono (PointedSSet.basedMaps interval K).ι).1 (hm.right_cancellation _ _ ?_)
  refine (Category.assoc f _ _).trans (Eq.trans ?_ (Category.assoc g _ _).symm)
  refine (congrArg (f ≫ ·) h).trans (Eq.trans ?_ (congrArg (g ≫ ·) h).symm)
  refine (Category.assoc f _ _).symm.trans (Eq.trans ?_ (Category.assoc g _ _))
  exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The based paths in a discrete simplicial set are a point. -/
instance : IsIso (stdSimplex.isTerminalObj₀.from (paths K).right) :=
  ⟨(paths K).hom, paths_hom_ext K _ _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- The based paths of a discrete pointed simplicial set form a discrete simplicial set. -/
instance isDiscrete_paths : IsDiscreteSSet (paths K).right :=
  have : IsDiscreteSSet (Δ[0] : SSet.{u}) := ⟨fun {a b} f ↦ by
    have h (c) : Unique ((Δ[0] : SSet.{u}).obj c) := by
      obtain ⟨⟨n⟩⟩ := c
      exact (stdSimplex.objEquiv (n := ⦋0⦌) (m := op ⦋n⦌)).unique
    have := h a
    have := h b
    exact ⟨Function.injective_of_subsingleton _, fun y ↦ ⟨default, Subsingleton.elim _ _⟩⟩⟩
  .of_iso (asIso (stdSimplex.isTerminalObj₀.from (paths K).right)).symm

/-- A discrete pointed simplicial set has one based path: the constant one. -/
instance subsingleton_paths : Subsingleton ((paths K).right _⦋0⦌) where
  allEq _ _ := yonedaEquiv.symm.injective (paths_hom_ext K _ _)

/-- The based maps from `∂Δ[1]` to a discrete pointed simplicial set form a discrete simplicial
set. -/
instance isDiscrete_ends : IsDiscreteSSet (ends K).right :=
  .of_iso (X := K.right) ((Under.forget _).mapIso
    { hom := toEnds.app K
      inv := evZero.app K
      hom_inv_id := congrArg (fun t ↦ t.app K) toEnds_evZero
      inv_hom_id := congrArg (fun t ↦ t.app K) evZero_toEnds })

end PtSSet

namespace MotSpaceFtOn

open SPsh PtSSet SSet.KanComplex

/-! ### The retraction of the fibrant replacement onto a discrete space -/

/-- A pointed space with discrete values that is local. -/
class IsLocalDiscrete (X : MotSpaceFtOn S) : Prop where
  out : SPsh.IsLocalDiscrete ((forget S).obj X)

/-- The values are discrete. -/
class IsDiscrete (X : MotSpaceFtOn S) : Prop where
  out : ∀ V, IsDiscreteSSet (X.obj V).right

/-- A space with discrete values has a discrete simplicial set over every scheme. -/
instance (X : MotSpaceFtOn S) [X.IsDiscrete] (V : (SmFtSite S)ᵒᵖ) :
    IsDiscreteSSet (X.obj V).right :=
  IsDiscrete.out V

/-- A local discrete space has discrete values. -/
instance (X : MotSpaceFtOn S) [h : X.IsLocalDiscrete] : X.IsDiscrete := ⟨h.out.discrete⟩

/-- A local discrete space is motivic fibrant. -/
instance (X : MotSpaceFtOn S) [h : X.IsLocalDiscrete] : X.IsFibrant := ⟨h.out.isMotivicFibrant⟩

/-- A map of pointed spaces that is objectwise a trivial fibration. -/
def IsObjectwiseTrivialFibration {Z W : MotSpaceFtOn S} (φ : Z ⟶ W) : Prop :=
  ∀ V, (MorphismProperty.monomorphisms SSet.{u}).rlp (φ.app V).right

variable (X : MotSpaceFtOn S) [X.IsLocalDiscrete]

/-- The retraction `R X ⟶ X` of the fibrant replacement of a local discrete space. -/
def discreteRetraction : X.fibrantReplacement ⟶ X :=
  fibrantReplacementLift X X IsFibrant.out (𝟙 X)

/-- `discreteRetraction` is a retraction of the fibrant replacement. -/
lemma toFibrantReplacement_discreteRetraction :
    X.toFibrantReplacement ≫ discreteRetraction X = 𝟙 X :=
  toFibrantReplacement_lift _ _ _ _

/-- The retraction `R X ⟶ X` is objectwise a trivial fibration. -/
theorem rlp_discreteRetraction : IsObjectwiseTrivialFibration (discreteRetraction X) := by
  obtain ⟨H, h₀, h₁, -⟩ := SPsh.exists_path_of_comp_eq
    (isMotivicFibrant_fibrantReplacement X)
    ((SPsh.toFibrantReplacement S).app ((forget S).obj X)) (SPsh.toFibrantReplacement_mem _)
    ((forget S).map (discreteRetraction X ≫ X.toFibrantReplacement)) (𝟙 _)
    (congrArg (fun t ↦ (forget S).map t)
      (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.toFibrantReplacement)
        (toFibrantReplacement_discreteRetraction X)).trans (Category.id_comp _))).trans
        (Category.comp_id _).symm))
  intro V
  exact IsDiscreteSSet.rlp_monomorphisms_of_path (X.toFibrantReplacement.app V).right
    ((discreteRetraction X).app V).right
    (congrArg (fun t ↦ (t.app V).right) (toFibrantReplacement_discreteRetraction X))
    (H.app V) (h₀ V) ((h₁ V).trans (Category.id_comp _))

/-! ### Derived `𝔾ₘ`-loops -/

/-! ### Derived `𝔾ₘ`-loops -/

/-- The derived `𝔾ₘ`-loops preserve objectwise trivial fibrations. -/
theorem rlp_gmHomotopyFiberMap {Z W : MotSpaceFtOn S} {φ : Z ⟶ W}
    (hφ : IsObjectwiseTrivialFibration φ) :
    IsObjectwiseTrivialFibration (gmHomotopyFiberMap φ) := by
  intro V
  let P := Functor.PullbackObjObj.ofHasPullback internalHom boundaryIntervalι.{u} (φ.app V)
  have h₁ : gmHomotopyFiberMap φ ≫ gmHomotopyFiberPath W =
      gmHomotopyFiberPath Z ≫ (mapsFrom interval).map φ := pullback.lift_fst _ _ _
  have h₂ : (gmRestrict Z ≫ toMapsFromBoundary Z) ≫ (mapsFrom boundaryInterval).map φ =
      (gmShift S).map φ ≫ gmRestrict W ≫ toMapsFromBoundary W := by
    rw [Category.assoc, ← toMapsFromBoundary_naturality, ← Category.assoc,
      ← gmRestrict_naturality, Category.assoc]
  exact rlp_of_isPullback_of_corner _ (isPullback_gmHomotopyFiber_app Z V)
    (isPullback_gmHomotopyFiber_app W V)
    (α := ((PointedSSet.ihom interval).map (φ.app V)).right)
    (β := (((gmShift S).map φ).app V).right)
    (γ := ((PointedSSet.ihom boundaryInterval).map (φ.app V)).right)
    (congrArg (fun t : gmHomotopyFiber Z ⟶ (mapsFrom interval).obj W ↦ (t.app V).right) h₁)
    (congrArg (fun t : gmHomotopyFiber Z ⟶ (gmShift S).obj W ↦ (t.app V).right)
      (gmHomotopyFiberMap_π φ))
    (congrArg (fun t : (gmShift S).obj Z ⟶ (mapsFrom boundaryInterval).obj W ↦
      (t.app V).right) h₂)
    (P.isPullback.map (Under.forget _)) (π := P.π.right)
    (congrArg (fun t ↦ t.right) P.π_fst) (congrArg (fun t ↦ t.right) P.π_snd)
    (hφ _) (PointedSSet.rlp_monomorphisms_pullbackObjObjπ_of_rlp _ _ (hφ V) P)

/-- The iterated derived `𝔾ₘ`-loops are functorial. -/
def gmLoopSpaceMap {Z W : MotSpaceFtOn S} :
    ∀ (w : ℕ) (_ : Z ⟶ W), gmLoopSpace w Z ⟶ gmLoopSpace w W
  | 0, φ => φ
  | w + 1, φ => gmLoopSpaceMap w (gmHomotopyFiberMap φ)

/-- The derived `𝔾ₘ`-loops of an objectwise trivial fibration are an objectwise trivial
fibration. -/
theorem rlp_gmLoopSpaceMap : ∀ (w : ℕ) {Z W : MotSpaceFtOn S} {φ : Z ⟶ W},
    IsObjectwiseTrivialFibration φ → IsObjectwiseTrivialFibration (gmLoopSpaceMap w φ)
  | 0, _, _, _, h => h
  | w + 1, _, _, _, h => rlp_gmLoopSpaceMap w (rlp_gmHomotopyFiberMap h)

/-- The derived `𝔾ₘ`-loops of a space with discrete values have discrete values. -/
instance isDiscrete_gmHomotopyFiber (W : MotSpaceFtOn S) [W.IsDiscrete] :
    (gmHomotopyFiber W).IsDiscrete := ⟨fun V ↦
  have : IsDiscreteSSet (((gmShift S).obj W).obj V).right := IsDiscrete.out (X := W) _
  have : IsDiscreteSSet (((mapsFrom interval).obj W).obj V).right :=
    isDiscrete_paths (W.obj V)
  have : IsDiscreteSSet (ends (W.obj V)).right := inferInstance
  .of_isPullback (isPullback_gmHomotopyFiber_app W V)⟩

/-- The iterated derived `𝔾ₘ`-loops of a space with discrete values have discrete values. -/
instance isDiscrete_gmLoopSpace : ∀ (w : ℕ) (W : MotSpaceFtOn S) [W.IsDiscrete],
    (gmLoopSpace w W).IsDiscrete
  | 0, _, h => h
  | w + 1, W, _ => isDiscrete_gmLoopSpace w (gmHomotopyFiber W)

/-! ### The vertices -/

/-- The vertices of a pointed space, identified with the underlying presheaf of sets of a presheaf
of groups, the base point with `1`. -/
structure VertexIso (W : MotSpaceFtOn S) (P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) where
  /-- The bijections. -/
  equiv : ∀ V, (W.obj V).right _⦋0⦌ ≃ P.obj V
  naturality : ∀ {V V' : (SmFtSite S)ᵒᵖ} (f : V ⟶ V') (x : (W.obj V).right _⦋0⦌),
    equiv V' ((W.map f).right.app _ x) = P.map f (equiv V x)
  point : ∀ V, equiv V ((W.obj V).point _) = 1

namespace VertexIso

variable {W : MotSpaceFtOn S} [W.IsDiscrete] {P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}} (e : VertexIso W P)

/-- A vertex of the derived `𝔾ₘ`-loops restricts to the base point along the unit section. -/
lemma restrict_gmHomotopyFiberπ (V : (SmFtSite S)ᵒᵖ)
    (x : ((MotSpaceFtOn.gmHomotopyFiber W).obj V).right _⦋0⦌) :
    (W.map ((SmFtSite.gmUnit S).app V.unop).op).right.app _
      (((gmHomotopyFiberπ W).app V).right.app _ x) = (W.obj V).point _ := by
  have h := congrArg (fun t ↦ t.app (op ⦋0⦌) x) (gmHomotopyFiber_condition W V)
  have h₁ : (toEnds.app (W.obj V)).right.app _
      ((W.map ((SmFtSite.gmUnit S).app V.unop).op).right.app _
        (((gmHomotopyFiberπ W).app V).right.app _ x)) = (ends (W.obj V)).point _ := by
    refine h.trans ((congrArg ((pathMap (W.obj V)).right.app _) ?_).trans
      (pathMap_app_point (W.obj V)))
    exact (subsingleton_paths (W.obj V)).allEq _ _
  have hr (y : (W.obj V).right _⦋0⦌) : (evZeroAt (W.obj V)).right.app _
      ((toEnds.app (W.obj V)).right.app _ y) = y :=
    congrArg (fun t ↦ (t.app (W.obj V)).right.app (op ⦋0⦌) y) toEnds_evZero
  exact (hr _).symm.trans ((congrArg ((evZeroAt (W.obj V)).right.app _) h₁).trans
    (PointedSSet.app_point (evZeroAt (W.obj V)) _))

/-- A vertex of `W(𝔾ₘ × V)` that restricts to the base point comes from exactly one vertex of the
derived `𝔾ₘ`-loops. -/
lemma existsUnique_gmHomotopyFiberπ (V : (SmFtSite S)ᵒᵖ)
    (y : (W.obj (op ((SmFtSite.gmProd S).obj V.unop))).right _⦋0⦌)
    (hy : (W.map ((SmFtSite.gmUnit S).app V.unop).op).right.app _ y = (W.obj V).point _) :
    ∃! x : ((MotSpaceFtOn.gmHomotopyFiber W).obj V).right _⦋0⦌,
      ((gmHomotopyFiberπ W).app V).right.app _ x = y := by
  have sq := (isPullback_gmHomotopyFiber_app W V).map ((evaluation _ _).obj (op ⦋0⦌))
  have hc : (pathMap (W.obj V)).right.app (op ⦋0⦌) ((paths (W.obj V)).point _) =
      (toEnds.app (W.obj V)).right.app _
        ((W.map ((SmFtSite.gmUnit S).app V.unop).op).right.app _ y) :=
    (pathMap_app_point (W.obj V)).trans ((congrArg ((toEnds.app (W.obj V)).right.app _) hy).trans
      (PointedSSet.app_point (toEnds.app (W.obj V)) _)).symm
  obtain ⟨x, hx₁, hx₂⟩ := Types.exists_of_isPullback sq _ _ hc
  refine ⟨x, hx₂, fun x' hx' ↦ Types.ext_of_isPullback sq ?_ (hx'.trans hx₂.symm)⟩
  exact (subsingleton_paths (W.obj V)).allEq _ _

/-- The vertices of the derived `𝔾ₘ`-loops are the `𝔾ₘ`-loops of the vertices. -/
def gmHomotopyFiber : VertexIso (MotSpaceFtOn.gmHomotopyFiber W) (gmLoops P) where
  equiv V := Equiv.ofBijective
    (fun x ↦ (⟨e.equiv _ (((gmHomotopyFiberπ W).app V).right.app _ x),
      MonoidHom.mem_ker.2 ((e.naturality _ _).symm.trans
        ((congrArg (e.equiv V) (restrict_gmHomotopyFiberπ V x)).trans (e.point V)))⟩ :
        (P.map ((SmFtSite.gmUnit S).app V.unop).op).hom.ker)) (by
    constructor
    · intro x x' h
      exact (existsUnique_gmHomotopyFiberπ V _ (restrict_gmHomotopyFiberπ V x')).unique
        ((e.equiv _).injective (congrArg Subtype.val h)) rfl
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx, -⟩ := existsUnique_gmHomotopyFiberπ (W := W) V ((e.equiv _).symm y)
        ((e.equiv V).injective ((e.naturality _ _).trans (by
          rw [Equiv.apply_symm_apply, e.point]
          exact MonoidHom.mem_ker.1 hy)))
      exact ⟨x, Subtype.ext ((congrArg (e.equiv _) hx).trans (Equiv.apply_symm_apply _ _))⟩)
  naturality {V V'} f x := by
    have h : ((gmHomotopyFiberπ W).app V').right.app (op ⦋0⦌)
        (((MotSpaceFtOn.gmHomotopyFiber W).map f).right.app _ x) =
        (W.map ((SmFtSite.gmProd S).map f.unop).op).right.app _
          (((gmHomotopyFiberπ W).app V).right.app _ x) :=
      congrArg (fun t : (MotSpaceFtOn.gmHomotopyFiber W).obj V ⟶ ((gmShift S).obj W).obj V' ↦
        t.right.app (op ⦋0⦌) x) ((gmHomotopyFiberπ W).naturality f)
    exact Subtype.ext ((congrArg (e.equiv _) h).trans (e.naturality _ _))
  point V := Subtype.ext ((congrArg (e.equiv _)
    (PointedSSet.app_point ((gmHomotopyFiberπ W).app V) _)).trans (e.point _))

/-- The vertices of the iterated derived `𝔾ₘ`-loops are the iterated `𝔾ₘ`-loops of the vertices. -/
def gmLoopSpace : ∀ (w : ℕ) {W : MotSpaceFtOn S} [W.IsDiscrete]
    {P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}}, VertexIso W P →
      VertexIso (MotSpaceFtOn.gmLoopSpace w W) (gmLoopsIter w P)
  | 0, _, _, _, e => e
  | w + 1, _, _, _, e => gmLoopSpace w e.gmHomotopyFiber

end VertexIso

/-! ### Homotopy classes -/

section Pi

/-- The connected components of a discrete simplicial set are its vertices. -/
lemma bijective_π₀_mk (K : SSet.{u}) [IsDiscreteSSet K] : Function.Bijective (π₀.mk (X := K)) :=
  ⟨fun _ _ h ↦ congrArg (π₀.lift id fun _ _ p ↦ p.src_eq.symm.trans
    ((IsDiscreteSSet.map_eq_map _ _ p.edge).trans p.tgt_eq)) h, π₀.mk_surjective⟩

/-- The homotopy classes of degree `0` of a discrete simplicial set are its vertices. -/
def piZeroEquiv (K : SSet.{u}) [IsDiscreteSSet K] (x : K _⦋0⦌) : π 0 K x ≃ K _⦋0⦌ :=
  (π.zeroEquiv K x).trans (Equiv.ofBijective _ (bijective_π₀_mk K)).symm

/-- `piZeroEquiv` agrees with mathlib's identification of `π₀` with the path components. -/
lemma mk_piZeroEquiv {K : SSet.{u}} [IsDiscreteSSet K] {x : K _⦋0⦌} (a : π 0 K x) :
    π₀.mk (piZeroEquiv K x a) = π.zeroEquiv K x a :=
  Equiv.ofBijective_apply_symm_apply _ (bijective_π₀_mk K) _

/-- `piZeroEquiv` is natural. -/
lemma piZeroEquiv_map {K L : SSet.{u}} [IsDiscreteSSet K] [IsDiscreteSSet L] {x : K _⦋0⦌}
    {y : L _⦋0⦌} (f : K ⟶ L) (hf : f.app _ x = y) (a : π 0 K x) :
    piZeroEquiv L y (π.map f hf a) = f.app _ (piZeroEquiv K x a) := by
  apply (bijective_π₀_mk L).1
  rw [mk_piZeroEquiv, π.zeroEquiv_map, ← mk_piZeroEquiv, mapπ₀_mk]

/-- A trivial fibration is bijective on homotopy classes of degree `0`. -/
lemma bijective_π_zero_map {K L : SSet.{u}} (f : K ⟶ L)
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp f) {x : K _⦋0⦌} {y : L _⦋0⦌}
    (hf : f.app _ x = y) : Function.Bijective (π.map f hf : π 0 K x → π 0 L y) := by
  have e : (π.zeroEquiv L y) ∘ (π.map f hf : π 0 K x → π 0 L y) = mapπ₀ f ∘ π.zeroEquiv K x :=
    funext fun a ↦ π.zeroEquiv_map f hf a
  exact (Equiv.comp_bijective _ (π.zeroEquiv L y)).1
    (e ▸ (bijective_mapπ₀_of_rlp_monomorphisms h).comp (π.zeroEquiv K x).bijective)

/-- The homotopy groups of a discrete simplicial set are trivial. -/
instance subsingleton_π_succ {K : SSet.{u}} [IsDiscreteSSet K] (n : ℕ) (x : K _⦋0⦌) :
    Subsingleton (π (n + 1) K x) where
  allEq a b := by
    induction a with | mk p => ?_
    induction b with | mk q => ?_
    have h : stdSimplex.δ 0 ≫ p.map = stdSimplex.δ 0 ≫ q.map :=
      (PtSimplex.δ_map p 0).trans (PtSimplex.δ_map q 0).symm
    have hpq : p.map = q.map := by
      apply yonedaEquiv.injective
      apply (IsDiscreteSSet.bijective (X := K) (SimplexCategory.δ (0 : Fin (n + 2))).op).1
      have h' := congrArg yonedaEquiv h
      rwa [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at h'
    exact congrArg _ (RelativeMorphism.ext hpq)

/-- The map on homotopy classes of a map of pointed spaces. -/
def piSetMap {Z W : MotSpaceFtOn S} (φ : Z ⟶ W) (n : ℕ) : piSet Z n ⟶ piSet W n where
  app V := TypeCat.ofHom (π.map (φ.app V).right (PointedSSet.app_point (φ.app V) _))
  naturality V V' g := by
    ext a
    exact SSet.KanComplex.π_map_map_eq _ _ _ _ (congrArg (fun m ↦ m.right) (φ.naturality g)) _
      _ _ _ a

end Pi

/-- The vertices of a discrete space as a presheaf of groups, read off in degree `0`. -/
def piSetZeroIso {W : MotSpaceFtOn S} [W.IsDiscrete] {P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}}
    (e : VertexIso W P) : piSet W 0 ≅ P ⋙ CategoryTheory.forget GrpCat.{u} :=
  NatIso.ofComponents (fun V ↦ ((piZeroEquiv (W.obj V).right _).trans (e.equiv V)).toIso)
    fun {V V'} f ↦ by
      ext a
      exact (congrArg (e.equiv V') (piZeroEquiv_map (W.map f).right _ a)).trans (e.naturality f _)

/-- **`π_{w,w}` of a local discrete space**: the presheaf of sets behind it is the underlying
presheaf of sets of the `w`-fold `𝔾ₘ`-loops of the vertices. -/
def motivicPiSetPresheafZeroIso (X : MotSpaceFtOn S) [X.IsLocalDiscrete]
    {P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}} (e : VertexIso X P) (w : ℕ) :
    motivicPiSetPresheaf X 0 w ≅ gmLoopsIter w P ⋙ CategoryTheory.forget GrpCat.{u} :=
  have h : IsIso (piSetMap (gmLoopSpaceMap w (discreteRetraction X)) 0) := by
    have (V : (SmFtSite S)ᵒᵖ) :
        IsIso ((piSetMap (gmLoopSpaceMap w (discreteRetraction X)) 0).app V) :=
      (isIso_iff_bijective _).2
        (bijective_π_zero_map _ (rlp_gmLoopSpaceMap w (rlp_discreteRetraction X) V) _)
    exact NatIso.isIso_of_isIso_app _
  @asIso _ _ _ _ (piSetMap (gmLoopSpaceMap w (discreteRetraction X)) 0) h ≪≫
    piSetZeroIso (e.gmLoopSpace w)

/-- The homotopy groups of the fibrant replacement of a local discrete space are trivial. -/
instance subsingleton_piGrp (X : MotSpaceFtOn S) [X.IsLocalDiscrete] (n : ℕ)
    (V : (SmFtSite S)ᵒᵖ) : Subsingleton (X.fibrantReplacement.piGrp n |>.obj V) := by
  have h := rlp_discreteRetraction X V
  have : Fibration ((discreteRetraction X).app V).right :=
    (rlp_monomorphisms_iff.1 h).1
  exact (π_map_injective_of_rlp _ h n (PointedSSet.app_point ((discreteRetraction X).app V) _)
    ).subsingleton

/-- The `𝔾ₘ`-loops of a trivial presheaf of groups are trivial. -/
lemma subsingleton_gmLoops (w : ℕ) : ∀ {P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}},
    (∀ V, Subsingleton (P.obj V)) → ∀ V, Subsingleton ((gmLoopsIter w P).obj V) := by
  induction w with
  | zero => exact fun h ↦ h
  | succ w ih =>
    intro P h
    refine ih (P := gmLoops P) fun V ↦ ?_
    have := h (op ((SmFtSite.gmProd S).obj V.unop))
    exact inferInstanceAs (Subsingleton (P.map ((SmFtSite.gmUnit S).app V.unop).op).hom.ker)

/-- **The higher homotopy groups of a local discrete space vanish.** -/
theorem subsingleton_motivicPiPresheaf (X : MotSpaceFtOn S) [X.IsLocalDiscrete] (n w : ℕ)
    (V : (SmFtSite S)ᵒᵖ) : Subsingleton ((motivicPiPresheaf X n w).obj V) :=
  subsingleton_gmLoops w (subsingleton_piGrp X n) V

end MotSpaceFtOn

end AtlasOfSpheres
