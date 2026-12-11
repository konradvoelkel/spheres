import AtlasOfSpheres.MotivicFibrant
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Complete

/-!
# Cotensors of motivically fibrant spaces by simplicial sets

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The first step towards the suspension maps behind a real stable `π_{s,w}`: path and loop objects
of motivically fibrant presheaves. For a simplicial set `K` and a simplicial presheaf `Y`, the
cotensor `Y ^ K` is objectwise the internal hom, `(Y ^ K)(U) = K ⟶[SSet] Y(U)` (`SPsh.cotensor`,
right adjoint to the objectwise tensor `SPsh.tensorBifunctor`, `SPsh.cotensorAdjunction₂`).

The theorem (`SPsh.rlp_cotensor_π`): for `p : X ⟶ Y` with the right lifting property against
`J = motivicJ S` and a monomorphism `i : K ⟶ L` of simplicial sets, the corner map
`X ^ L ⟶ X ^ K ×_{Y ^ K} Y ^ L` has the right lifting property against `J`. In particular, for a
motivically fibrant `Y` the restriction `Y ^ L ⟶ Y ^ K` has it
(`SPsh.IsMotivicFibrant.rlp_cotensor_map`); for `∂Δ[1] ⟶ Δ[1]` this is the path object
`Y ^ Δ[1] ⟶ Y ^ ∂Δ[1]` (the target is `Y × Y`), and its fibres are the loop objects.

The proof, first for the generating maps over the representatives (`motivicJBase`,
`SPsh.rlp_motivicJBase_cotensor_π`), by the adjunction `K ⊗ - ⊣ (-) ^ K`:

* A horn generator `F_U Λ ⟶ F_U Δ` lifts against the corner map exactly when the horn lifts
  against its value at `U`, which is the corner map of simplicial sets for the Kan fibration
  `p(U)` and `i`: mathlib's `SSet.fibration_pullbackObjObjπ` (Gabriel–Zisman).
* A generator `c □ const (∂Δ[n] ⟶ Δ[n])` (`c` the mapping cylinder inclusion of a localizing
  map) lifts against the corner map exactly when `const i □ (c □ const ∂Δ[n])` lifts against `p`.
  The pushout product is associative and symmetric (mathlib), and
  `const ∂Δ[n] □ const i = const (∂Δ[n] □ i)`, the constant presheaf on a monomorphism `m` of
  simplicial sets. That `c □ const m` lifts against `p` for every monomorphism `m`, given that it
  does for the boundary inclusions (`SPsh.hasLiftingProperty_pushoutProduct_const_of_mono`), is
  a lifting property of a map of simplicial sets (the global sections of the internal pullback
  hom of `c` and `p`), where the boundary inclusions detect the lifting property against all
  monomorphisms (mathlib's `SSet.rlp_monomorphisms`).

* For the left Kan extension of a generating map along `𝔾ₘ^k × -` (the other maps of `J`): it
  lifts against the corner map of `p` exactly when the generating map lifts against the corner map
  at `𝔾ₘ^k × -`, which is the corner map of `p(𝔾ₘ^k × -)` (cotensors are objectwise), and
  `p(𝔾ₘ^k × -)` has the right lifting property against `J` (`SPsh.rlp_gmShift`).

For the internal hom, simplicial presheaves are monoidal closed: the site is essentially small,
so the closed structure of the presheaves on its small model (mathlib) is transported along the
equivalence. It has no definitional properties and only its adjunction is used.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

variable (S : Scheme.{u})

/-- Simplicial presheaves on the small model of the site. -/
abbrev SPsh.Small : Type (u + 1) := (SmFtSite.Sk S)ᵒᵖ ⥤ SSet.{u}

instance : MonoidalClosed (SPsh.Small S) := Functor.functorCategoryMonoidalClosed _ _

/-- Restriction to the small model of the site, an equivalence. -/
abbrev SPsh.toSmall : SPsh S ⥤ SPsh.Small S :=
  (Functor.whiskeringLeft _ _ SSet.{u}).obj (equivSmallModel.{u} (SmFtSite S)).op.inverse

instance : MonoidalClosed (SPsh S) :=
  MonoidalClosed.ofEquiv (SPsh.toSmall S) (SPsh.toSmall S).asEquivalence.toAdjunction

instance : HasLimitsOfShape (SmFtSite S)ᵒᵖ SSet.{u} :=
  hasLimitsOfShape_of_essentiallySmall.{u} _ _

namespace SPsh

variable {S}

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- A map with the right lifting property against the generating maps is a Kan fibration on the
representatives. -/
lemma fibration_app_sk {X Y : SPsh S} {p : X ⟶ Y} (hp : (motivicJBase S).rlp p)
    (U : SmFtSite.Sk S) :
    Fibration (p.app (op ((SmFtSite.sk S).obj U))) := by
  refine (fibration_iff _).2 ?_
  intro A B j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  exact ((evaluationAdjunctionRight SSet.{u} (op ((SmFtSite.sk S).obj U))).hasLiftingProperty_iff
    _ p).1 (hp _ (MorphismProperty.ofHoms.mk (SmallGenIndex.horn n i U)))

variable (S) in
/-- The tensor of a simplicial set with a simplicial presheaf, objectwise: `(K ⊗ A)(U) = K ⊗ A(U)`. -/
def tensorBifunctor : SSet.{u} ⥤ SPsh S ⥤ SPsh S :=
  curriedTensor SSet.{u} ⋙ Functor.whiskeringRight _ _ _

variable (S) in
/-- The cotensor of a simplicial presheaf by a simplicial set, objectwise:
`(Y ^ K)(U) = K ⟶[SSet] Y(U)`. -/
def cotensor : SSet.{u}ᵒᵖ ⥤ SPsh S ⥤ SPsh S :=
  MonoidalClosed.internalHom ⋙ Functor.whiskeringRight _ _ _

variable (S) in
/-- Maps `K ⊗ A ⟶ Y` are maps `A ⟶ Y ^ K`. -/
def cotensorAdjunction₂ : tensorBifunctor S ⊣₂ cotensor S where
  adj K := (ihom.adjunction K).whiskerRight _
  unit_whiskerRight_map {K L} f := by
    ext A U : 4
    exact congrArg (fun t ↦ t.app (A.obj U))
      (MonoidalClosed.internalHomAdjunction₂.unit_whiskerRight_map f)

/-- The values of the corner map of a cotensor are the corner maps of simplicial sets. -/
def cotensorPullbackObjObjApp {K L : SSet.{u}} {i : K ⟶ L} {X Y : SPsh S} {p : X ⟶ Y}
    (sq : (cotensor S).PullbackObjObj i p) (U : (SmFtSite S)ᵒᵖ) :
    MonoidalClosed.internalHom.PullbackObjObj i (p.app U) where
  pt := sq.pt.obj U
  fst := sq.fst.app U
  snd := sq.snd.app U
  isPullback := sq.isPullback.map ((evaluation _ _).obj U)
  π := sq.π.app U
  π_fst := congrArg (fun t ↦ t.app U) sq.π_fst
  π_snd := congrArg (fun t ↦ t.app U) sq.π_snd

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- The corner map of the cotensor of a `J`-fibration by a monomorphism lifts against the horn
generators. -/
lemma hasLiftingProperty_horn_cotensor {K L : SSet.{u}} {i : K ⟶ L} [Mono i] {X Y : SPsh S}
    {p : X ⟶ Y} (hp : (motivicJBase S).rlp p) (sq : (cotensor S).PullbackObjObj i p)
    (n : ℕ) (k : Fin (n + 2)) (U : SmFtSite.Sk S) :
    HasLiftingProperty (gen (.horn n k ((SmFtSite.sk S).obj U))).hom sq.π := by
  have := fibration_app_sk hp U
  have h : Fibration (cotensorPullbackObjObjApp sq (op ((SmFtSite.sk S).obj U))).π :=
    SSet.fibration_pullbackObjObjπ _
  exact ((evaluationAdjunctionRight SSet.{u} (op ((SmFtSite.sk S).obj U))).hasLiftingProperty_iff
    _ sq.π).2 ((fibration_iff _).1 h _ (horn_ι_mem_J (n + 1) k))

open SSet.modelCategoryQuillen MonoidalCategory.Arrow in
/-- If the pushout products of `c` with the boundary inclusions lift against `p`, so do its
pushout products with all monomorphisms of simplicial sets: by the two adjunctions (internal hom,
global sections), this is a lifting property of a map of simplicial sets, where the boundary
inclusions detect the lifting property against the monomorphisms. -/
lemma hasLiftingProperty_pushoutProduct_const_of_mono {A B X Y : SPsh S} (c : A ⟶ B) (p : X ⟶ Y)
    (hc : ∀ n : ℕ, HasLiftingProperty (c □ (const S).map (SSet.boundary.{u} n).ι).hom p)
    {K L : SSet.{u}} (m : K ⟶ L) [Mono m] :
    HasLiftingProperty (c □ (const S).map m).hom p := by
  refine PushoutProduct.hasLiftingProperty_mk_iff.2 ?_
  refine ((constLimAdj (J := (SmFtSite S)ᵒᵖ) (C := SSet.{u})).hasLiftingProperty_iff m _).2 ?_
  have h : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (lim.map ((Opposite.op (Arrow.mk c)) ⋔ (Arrow.mk p)).hom) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact ((constLimAdj (J := (SmFtSite S)ᵒᵖ) (C := SSet.{u})).hasLiftingProperty_iff _ _).1
      (PushoutProduct.hasLiftingProperty_mk_iff.1 (hc n))
  exact h _ (MorphismProperty.monomorphisms.infer_property m)

variable (S) in
/-- `const (K ⊗ L) ≅ const K ⊗ const L`, as bifunctors. -/
def constTensorIso :
    curriedTensor SSet.{u} ⋙ (Functor.whiskeringRight _ _ _).obj (const S) ≅
      const S ⋙ curriedTensor (SPsh S) ⋙ (Functor.whiskeringLeft _ _ _).obj (const S) :=
  NatIso.ofComponents fun K ↦ NatIso.ofComponents fun L ↦ NatIso.ofComponents fun U ↦ Iso.refl _

variable (S) in
/-- `const K ⊗ A ≅ K ⊗ A`, as bifunctors. -/
def constTensorLeftIso : const S ⋙ curriedTensor (SPsh S) ≅ tensorBifunctor S :=
  NatIso.ofComponents fun K ↦ NatIso.ofComponents fun A ↦ NatIso.ofComponents fun U ↦ Iso.refl _

/-- The constant presheaf on a pushout product of simplicial sets, as a pushout product. -/
def constPushoutObjObj {K₀ K₁ L₀ L₁ : SSet.{u}} (f : K₀ ⟶ K₁) (g : L₀ ⟶ L₁) :
    (curriedTensor (SPsh S)).PushoutObjObj ((const S).map f) ((const S).map g) :=
  let T₀ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) f g
  let sq₁ : (curriedTensor SSet.{u} ⋙
      (Functor.whiskeringRight _ _ _).obj (const S)).PushoutObjObj f g :=
    { pt := (const S).obj T₀.pt
      inl := (const S).map T₀.inl
      inr := (const S).map T₀.inr
      isPushout := T₀.isPushout.map (const S)
      ι := (const S).map T₀.ι
      inl_ι := ((const S).map_comp _ _).symm.trans (congrArg (const S).map T₀.inl_ι)
      inr_ι := ((const S).map_comp _ _).symm.trans (congrArg (const S).map T₀.inr_ι) }
  let sq₂ := sq₁.ofNatIso (constTensorIso S)
  { pt := sq₂.pt
    inl := sq₂.inl
    inr := sq₂.inr
    isPushout := sq₂.isPushout
    ι := sq₂.ι
    inl_ι := sq₂.inl_ι
    inr_ι := sq₂.inr_ι }

open MonoidalCategory.Arrow in
/-- `const (f □ g) ≅ const f □ const g`. -/
def constPushoutProductIso {K₀ K₁ L₀ L₁ : SSet.{u}} (f : K₀ ⟶ K₁) (g : L₀ ⟶ L₁) :
    Arrow.mk ((const S).map (f □ g).hom) ≅ ((const S).map f □ (const S).map g) :=
  (Arrow.isoMk (Iso.refl _) ((((constTensorIso S).app K₁).app L₁)) (Category.id_comp _) :
      Arrow.mk ((const S).map (f □ g).hom) ≅ Arrow.mk (constPushoutObjObj (S := S) f g).ι) ≪≫
    Functor.PushoutObjObj.ι_iso_of_iso_left (f₁ := Arrow.mk ((const S).map f))
      (f₂ := Arrow.mk ((const S).map g)) (constPushoutObjObj f g)
      (Functor.PushoutObjObj.ofHasPushout _ _ _) (Iso.refl _)

open MonoidalCategory.Arrow in
/-- A pushout product with a constant presheaf, for the objectwise tensor. -/
def tensorPushoutObjObj {K L : SSet.{u}} (i : K ⟶ L) {A B : SPsh S} (g : A ⟶ B) :
    (tensorBifunctor S).PushoutObjObj i g :=
  let T := Functor.PushoutObjObj.ofHasPushout (curriedTensor (SPsh S)) ((const S).map i) g
  let T' : (const S ⋙ curriedTensor (SPsh S)).PushoutObjObj i g :=
    { pt := T.pt
      inl := T.inl
      inr := T.inr
      isPushout := T.isPushout
      ι := T.ι
      inl_ι := T.inl_ι
      inr_ι := T.inr_ι }
  T'.ofNatIso (constTensorLeftIso S)

open MonoidalCategory.Arrow in
/-- The pushout product with a constant presheaf is the one for the objectwise tensor. -/
def tensorPushoutObjObjιIso {K L : SSet.{u}} (i : K ⟶ L) {A B : SPsh S} (g : A ⟶ B) :
    ((const S).map i □ g) ≅ Arrow.mk (tensorPushoutObjObj i g).ι :=
  Arrow.isoMk (Iso.refl _) (((constTensorLeftIso S).app L).app B) (Category.id_comp _)

open MonoidalCategory.Arrow in
/-- `h □ (f □ g) ≅ f □ (g □ h)`: the pushout product is symmetric and associative. -/
def pushoutProductRotateIso (f g h : Arrow (SPsh S)) : (h □ (f □ g)) ≅ (f □ (g □ h)) :=
  PushoutProduct.braiding _ _ ≪≫ PushoutProduct.associator _ _ _

open MonoidalCategory.Arrow in
/-- `const ∂Δ[n] □ const A ≅ const` of the inclusion of the boundary of `Δ[n] ⊗ L` relative to `A`. -/
def constBoundaryUnionProdIso {L : SSet.{u}} (A : L.Subcomplex) (n : ℕ) :
    ((const S).map (SSet.boundary.{u} n).ι □ (const S).map A.ι) ≅
      Arrow.mk ((const S).map ((SSet.boundary.{u} n).unionProd A).ι) :=
  (constPushoutProductIso _ _).symm ≪≫
    (const S).mapArrow.mapIso (SSet.Subcomplex.unionProd.ιIso _ _).symm

open MonoidalCategory.Arrow in
/-- The corner map of the cotensor by a subcomplex inclusion lifts against the pushout products
of `c` with the boundary inclusions, if `p` lifts against them. -/
lemma hasLiftingProperty_pushoutProduct_cotensor {A' B' X Y : SPsh S} (c : A' ⟶ B') {p : X ⟶ Y}
    (hc : ∀ n : ℕ, HasLiftingProperty (c □ (const S).map (SSet.boundary.{u} n).ι).hom p)
    {L : SSet.{u}} (A : L.Subcomplex) (sq : (cotensor S).PullbackObjObj A.ι p) (n : ℕ) :
    HasLiftingProperty (c □ (const S).map (SSet.boundary.{u} n).ι).hom sq.π := by
  refine ((cotensorAdjunction₂ S).hasLiftingProperty_iff (tensorPushoutObjObj A.ι _) sq).1 ?_
  refine (HasLiftingProperty.iff_of_arrow_iso_left (tensorPushoutObjObjιIso A.ι _) p).1 ?_
  refine (HasLiftingProperty.iff_of_arrow_iso_left (pushoutProductRotateIso (Arrow.mk c)
    (Arrow.mk ((const S).map (SSet.boundary.{u} n).ι)) (Arrow.mk ((const S).map A.ι))) p).2 ?_
  refine (HasLiftingProperty.iff_of_arrow_iso_left ((Arrow.pushoutProduct.obj (Arrow.mk c)).mapIso
    (constBoundaryUnionProdIso A n)) p).2 ?_
  exact hasLiftingProperty_pushoutProduct_const_of_mono c p hc _

/-- The cotensor by an inclusion of a subcomplex, for the generating maps over the
representatives: the corner map `X ^ L ⟶ X ^ A ×_{Y ^ A} Y ^ L` has the right lifting property
against them when `p` has. -/
theorem rlp_motivicJBase_cotensor_π_of_subcomplex {X Y : SPsh S} {p : X ⟶ Y}
    (hp : (motivicJBase S).rlp p) {L : SSet.{u}} (A : L.Subcomplex)
    (sq : (cotensor S).PullbackObjObj A.ι p) : (motivicJBase S).rlp sq.π := by
  rintro _ _ _ ⟨j⟩
  cases j with
  | horn n k U => exact hasLiftingProperty_horn_cotensor hp sq n k U
  | empty n =>
    exact hasLiftingProperty_pushoutProduct_cotensor _
      (fun m ↦ hp _ (MorphismProperty.ofHoms.mk (SmallGenIndex.empty m))) A sq n
  | square D n =>
    exact hasLiftingProperty_pushoutProduct_cotensor _
      (fun m ↦ hp _ (MorphismProperty.ofHoms.mk (SmallGenIndex.square D m))) A sq n
  | affineLine U n =>
    exact hasLiftingProperty_pushoutProduct_cotensor _
      (fun m ↦ hp _ (MorphismProperty.ofHoms.mk (SmallGenIndex.affineLine U m))) A sq n

/-- The cotensor by a monomorphism `i : K ⟶ L` of simplicial sets, for the generating maps over
the representatives: the corner map `X ^ L ⟶ X ^ K ×_{Y ^ K} Y ^ L` has the right lifting
property against them when `p` has. -/
theorem rlp_motivicJBase_cotensor_π {X Y : SPsh S} {p : X ⟶ Y} (hp : (motivicJBase S).rlp p)
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i] (sq : (cotensor S).PullbackObjObj i p) :
    (motivicJBase S).rlp sq.π :=
  ((motivicJBase S).rlp.arrow_mk_iso_iff
    (Functor.PullbackObjObj.π_iso_of_iso_left (f₁ := Arrow.mk i)
      (f₁' := Arrow.mk (SSet.Subcomplex.range i).ι) (f₃ := Arrow.mk p) sq
      (Functor.PullbackObjObj.ofHasPullback _ _ _)
      (Arrow.isoMk (asIso (SSet.Subcomplex.toRange i)) (Iso.refl _)))).2
    (rlp_motivicJBase_cotensor_π_of_subcomplex hp _ _)

/-- The corner map of the cotensor of `p(𝔾ₘ × -)` is the corner map of the cotensor of `p`, at
`𝔾ₘ × -`: cotensors are computed objectwise. -/
def cotensorPullbackObjObjGmShift {K L : SSet.{u}} {i : K ⟶ L} {X Y : SPsh S} {p : X ⟶ Y}
    (sq : (cotensor S).PullbackObjObj i p) :
    (cotensor S).PullbackObjObj i ((gmShift S).map p) where
  pt := (gmShift S).obj sq.pt
  fst := (gmShift S).map sq.fst
  snd := (gmShift S).map sq.snd
  isPullback := sq.isPullback.map (gmShift S)
  π := (gmShift S).map sq.π
  π_fst := ((gmShift S).map_comp _ _).symm.trans (congrArg (gmShift S).map sq.π_fst)
  π_snd := ((gmShift S).map_comp _ _).symm.trans (congrArg (gmShift S).map sq.π_snd)

/-- A generating map extended `k` times along `𝔾ₘ × -` lifts against the corner map of the
cotensor of `p`, as the generating map does against the corner map for `p(𝔾ₘ^k × -)`. -/
lemma hasLiftingProperty_genGm_cotensor (j : SmallGenIndex S) (k : ℕ) :
    ∀ {X Y : SPsh S} {p : X ⟶ Y} (_ : (motivicJ S).rlp p) {K L : SSet.{u}} (i : K ⟶ L) [Mono i]
      (sq : (cotensor S).PullbackObjObj i p), HasLiftingProperty (genGm j k).hom sq.π := by
  induction k with
  | zero =>
    intro X Y p hp K L i _ sq
    exact rlp_motivicJBase_cotensor_π (rlp_motivicJBase hp) i sq _ (MorphismProperty.ofHoms.mk j)
  | succ k ih =>
    intro X Y p hp K L i _ sq
    exact ((gmAdjunction S).hasLiftingProperty_iff _ sq.π).2
      (ih (rlp_gmShift hp) i (cotensorPullbackObjObjGmShift sq))

/-- The cotensor of a `J`-fibration `p : X ⟶ Y` by a monomorphism `i : K ⟶ L` of simplicial
sets: the corner map `X ^ L ⟶ X ^ K ×_{Y ^ K} Y ^ L` has the right lifting property against
`J`. -/
theorem rlp_cotensor_π {X Y : SPsh S} {p : X ⟶ Y} (hp : (motivicJ S).rlp p)
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i] (sq : (cotensor S).PullbackObjObj i p) :
    (motivicJ S).rlp sq.π := by
  rintro _ _ _ ⟨j, k⟩
  exact hasLiftingProperty_genGm_cotensor j k hp i sq

instance (K : SSet.{u}ᵒᵖ) : ((cotensor S).obj K).IsRightAdjoint :=
  ⟨_, ⟨(cotensorAdjunction₂ S).adj K.unop⟩⟩

/-- For a motivically fibrant `Y` and a monomorphism `i : K ⟶ L` of simplicial sets, the
restriction `Y ^ L ⟶ Y ^ K` has the right lifting property against `J`. For `∂Δ[1] ⟶ Δ[1]` this
is the path object `Y ^ Δ[1] ⟶ Y ^ ∂Δ[1]`. -/
theorem IsMotivicFibrant.rlp_cotensor_map {Y : SPsh S} (hY : IsMotivicFibrant Y)
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i] :
    (motivicJ S).rlp (((cotensor S).map i.op).app Y) :=
  rlp_cotensor_π hY i
    (Functor.PullbackObjObj.ofIsTerminal (cotensor S) i (terminal.from Y) terminalIsTerminal)

end SPsh

end AtlasOfSpheres
