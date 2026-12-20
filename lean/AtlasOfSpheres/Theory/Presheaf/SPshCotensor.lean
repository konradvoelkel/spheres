import AtlasOfSpheres.Theory.Presheaf.SPshFrame
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Complete

/-!
# Cotensors of fibrant simplicial presheaves by simplicial sets

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The second half of the frame of `SPshFrame.lean`, for the path and loop objects of fibrant
presheaves. For a simplicial set `K` and a simplicial presheaf `Y` on `C`, the cotensor `Y ^ K` is
objectwise the internal hom, `(Y ^ K)(U) = K ⟶[SSet] Y(U)` (`SPshFrame.cotensor`, right adjoint to
the objectwise tensor `SPshFrame.tensorBifunctor`, `SPshFrame.cotensorAdjunction₂`).

The theorem (`SPshFrame.rlp_cotensor_π`): for `p : X ⟶ Y` with the right lifting property against
`J` and a monomorphism `i : K ⟶ L` of simplicial sets, the corner map
`X ^ L ⟶ X ^ K ×_{Y ^ K} Y ^ L` has the right lifting property against `J`. In particular, for a
fibrant `Y` the restriction `Y ^ L ⟶ Y ^ K` has it (`SPshFrame.IsFibrant.rlp_cotensor_map`); for
`∂Δ[1] ⟶ Δ[1]` this is the path object `Y ^ Δ[1] ⟶ Y ^ ∂Δ[1]`.

It needs to know the generating maps (`SPshFrame.CotensorData`): each is a horn at a
representative or a pushout product `c □ const (∂Δ[n] ⟶ Δ[n])` of one of a set of maps `c` (the
motivic frame: the mapping cylinder inclusions of the localizing maps), with all `n`; and the shift
has to be compatible with the cotensors (`CotensorData.shift_lift`). The proof, by the adjunction
`K ⊗ - ⊣ (-) ^ K`:

## Main definitions and results

* A horn `F_U Λ ⟶ F_U Δ` lifts against the corner map exactly when the horn lifts against its
  value at `U`, the corner map of simplicial sets for the Kan fibration `p(U)` and `i`: mathlib's
  `SSet.fibration_pullbackObjObjπ` (Gabriel–Zisman).
* `c □ const (∂Δ[n] ⟶ Δ[n])` lifts against the corner map exactly when
  `const i □ (c □ const ∂Δ[n])` lifts against `p`. The pushout product is associative and
  symmetric (mathlib), and `const ∂Δ[n] □ const i = const (∂Δ[n] □ i)`. That `c □ const m` lifts
  against `p` for every monomorphism `m`, given that it does for the boundary inclusions
  (`SPshFrame.hasLiftingProperty_pushoutProduct_const_of_mono`), is a lifting property of a map of
  simplicial sets (the global sections of the internal pullback hom of `c` and `p`), where the
  boundary inclusions detect the lifting property against all monomorphisms (mathlib's
  `SSet.rlp_monomorphisms`).
* A generating map moved `k` times along the left adjoint of the shift: by `shift_lift`, from the
  generating map against the corner map of the shift of `p`, which again has the right lifting
  property against `J` (`SPshFrame.rlp_shift`).

## Generality

As `SPshFrame.lean`; the presheaves need a closed monoidal structure (only its adjunction is used)
and `C` limits of its shape in simplicial sets.

## References

* P. Gabriel and M. Zisman, *Calculus of Fractions and Homotopy Theory*, Springer, 1967, IV.2.
* P. S. Hirschhorn, *Model Categories and Their Localizations*, AMS, 2003, 4.2.1.
-/

universe w u

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

namespace AtlasOfSpheres

namespace SPshFrame

variable (C : Type w) [Category.{u} C]

/-- The constant simplicial presheaf. -/
abbrev const : SSet.{u} ⥤ Cᵒᵖ ⥤ SSet.{u} := Functor.const _

/-- The tensor of a simplicial set with a simplicial presheaf, objectwise:
`(K ⊗ A)(U) = K ⊗ A(U)`. -/
def tensorBifunctor : SSet.{u} ⥤ (Cᵒᵖ ⥤ SSet.{u}) ⥤ Cᵒᵖ ⥤ SSet.{u} :=
  curriedTensor SSet.{u} ⋙ Functor.whiskeringRight _ _ _

/-- The cotensor of a simplicial presheaf by a simplicial set, objectwise:
`(Y ^ K)(U) = K ⟶[SSet] Y(U)`. -/
def cotensor : SSet.{u}ᵒᵖ ⥤ (Cᵒᵖ ⥤ SSet.{u}) ⥤ Cᵒᵖ ⥤ SSet.{u} :=
  MonoidalClosed.internalHom ⋙ Functor.whiskeringRight _ _ _

/-- Maps `K ⊗ A ⟶ Y` are maps `A ⟶ Y ^ K`. -/
def cotensorAdjunction₂ : tensorBifunctor C ⊣₂ cotensor C where
  adj K := (ihom.adjunction K).whiskerRight _
  unit_whiskerRight_map {K L} f := by
    ext A U : 4
    exact congrArg (fun t ↦ t.app (A.obj U))
      (MonoidalClosed.internalHomAdjunction₂.unit_whiskerRight_map f)

/-- The cotensor with a simplicial set is a right adjoint (of the tensor with it). -/
instance (K : SSet.{u}ᵒᵖ) : ((cotensor C).obj K).IsRightAdjoint :=
  ⟨_, ⟨(cotensorAdjunction₂ C).adj K.unop⟩⟩

variable {C}

/-- The values of the corner map of a cotensor are the corner maps of simplicial sets. -/
def cotensorPullbackObjObjApp {K L : SSet.{u}} {i : K ⟶ L} {X Y : Cᵒᵖ ⥤ SSet.{u}} {p : X ⟶ Y}
    (sq : (cotensor C).PullbackObjObj i p) (U : Cᵒᵖ) :
    MonoidalClosed.internalHom.PullbackObjObj i (p.app U) where
  pt := sq.pt.obj U
  fst := sq.fst.app U
  snd := sq.snd.app U
  isPullback := sq.isPullback.map ((evaluation _ _).obj U)
  π := sq.π.app U
  π_fst := congrArg (fun t ↦ t.app U) sq.π_fst
  π_snd := congrArg (fun t ↦ t.app U) sq.π_snd

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- The corner map of the cotensor of a map that is objectwise a Kan fibration lifts against the
horns `F_U Λ ⟶ F_U Δ`. -/
lemma hasLiftingProperty_horn_cotensor {K L : SSet.{u}} {i : K ⟶ L} [Mono i]
    {X Y : Cᵒᵖ ⥤ SSet.{u}} {p : X ⟶ Y} (U : C) [Fibration (p.app (op U))]
    (sq : (cotensor C).PullbackObjObj i p) (n : ℕ) (k : Fin (n + 2)) :
    HasLiftingProperty
      ((evaluationLeftAdjoint SSet.{u} (op U)).map (SSet.horn (n + 1) k).ι) sq.π := by
  have h : Fibration (cotensorPullbackObjObjApp sq (op U)).π :=
    SSet.fibration_pullbackObjObjπ _
  exact ((evaluationAdjunctionRight SSet.{u} (op U)).hasLiftingProperty_iff
    _ sq.π).2 ((fibration_iff _).1 h _ (horn_ι_mem_J (n + 1) k))

variable [MonoidalClosed (Cᵒᵖ ⥤ SSet.{u})] [HasLimitsOfShape Cᵒᵖ SSet.{u}]

open SSet.modelCategoryQuillen MonoidalCategory.Arrow in
/-- If the pushout products of `c` with the boundary inclusions lift against `p`, so do its
pushout products with all monomorphisms of simplicial sets: by the two adjunctions (internal hom,
global sections), this is a lifting property of a map of simplicial sets, where the boundary
inclusions detect the lifting property against the monomorphisms. -/
lemma hasLiftingProperty_pushoutProduct_const_of_mono {A B X Y : Cᵒᵖ ⥤ SSet.{u}} (c : A ⟶ B)
    (p : X ⟶ Y)
    (hc : ∀ n : ℕ, HasLiftingProperty
      (c □ (const C).map (SSet.boundary.{u} n).ι).hom p)
    {K L : SSet.{u}} (m : K ⟶ L) [Mono m] :
    HasLiftingProperty (c □ (const C).map m).hom p := by
  refine PushoutProduct.hasLiftingProperty_mk_iff.2 ?_
  refine ((constLimAdj (J := Cᵒᵖ) (C := SSet.{u})).hasLiftingProperty_iff m _).2 ?_
  have h : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (lim.map ((Opposite.op (Arrow.mk c)) ⋔ (Arrow.mk p)).hom) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact ((constLimAdj (J := Cᵒᵖ) (C := SSet.{u})).hasLiftingProperty_iff _ _).1
      (PushoutProduct.hasLiftingProperty_mk_iff.1 (hc n))
  exact h _ (MorphismProperty.monomorphisms.infer_property m)

variable (C) in
/-- `const (K ⊗ L) ≅ const K ⊗ const L`, as bifunctors. -/
def constTensorIso :
    curriedTensor SSet.{u} ⋙ (Functor.whiskeringRight _ _ _).obj (const C) ≅
      Functor.const Cᵒᵖ ⋙ curriedTensor (Cᵒᵖ ⥤ SSet.{u}) ⋙
        (Functor.whiskeringLeft _ _ _).obj (const C) :=
  NatIso.ofComponents fun K ↦ NatIso.ofComponents fun L ↦ NatIso.ofComponents fun U ↦ Iso.refl _

variable (C) in
/-- `const K ⊗ A ≅ K ⊗ A`, as bifunctors. -/
def constTensorLeftIso :
    Functor.const Cᵒᵖ ⋙ curriedTensor (Cᵒᵖ ⥤ SSet.{u}) ≅ tensorBifunctor C :=
  NatIso.ofComponents fun K ↦ NatIso.ofComponents fun A ↦ NatIso.ofComponents fun U ↦ Iso.refl _

/-- The constant presheaf on a pushout product of simplicial sets, as a pushout product. -/
def constPushoutObjObj {K₀ K₁ L₀ L₁ : SSet.{u}} (f : K₀ ⟶ K₁) (g : L₀ ⟶ L₁) :
    (curriedTensor (Cᵒᵖ ⥤ SSet.{u})).PushoutObjObj ((const C).map f)
      ((const C).map g) :=
  let T₀ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) f g
  let sq₁ : (curriedTensor SSet.{u} ⋙
      (Functor.whiskeringRight _ _ _).obj (const C)).PushoutObjObj f g :=
    { pt := (const C).obj T₀.pt
      inl := (const C).map T₀.inl
      inr := (const C).map T₀.inr
      isPushout := T₀.isPushout.map (const C)
      ι := (const C).map T₀.ι
      inl_ι := ((const C).map_comp _ _).symm.trans
        (congrArg (const C).map T₀.inl_ι)
      inr_ι := ((const C).map_comp _ _).symm.trans
        (congrArg (const C).map T₀.inr_ι) }
  let sq₂ := sq₁.ofNatIso (constTensorIso C)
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
    Arrow.mk ((const C).map (f □ g).hom) ≅
      ((const C).map f □ (const C).map g) :=
  (Arrow.isoMk (Iso.refl _) ((((constTensorIso C).app K₁).app L₁)) (Category.id_comp _) :
      Arrow.mk ((const C).map (f □ g).hom) ≅
        Arrow.mk (constPushoutObjObj (C := C) f g).ι) ≪≫
    Functor.PushoutObjObj.ι_iso_of_iso_left (f₁ := Arrow.mk ((const C).map f))
      (f₂ := Arrow.mk ((const C).map g)) (constPushoutObjObj f g)
      (Functor.PushoutObjObj.ofHasPushout _ _ _) (Iso.refl _)

/-- A pushout product with a constant presheaf, for the objectwise tensor. -/
def tensorPushoutObjObj {K L : SSet.{u}} (i : K ⟶ L) {A B : Cᵒᵖ ⥤ SSet.{u}} (g : A ⟶ B) :
    (tensorBifunctor C).PushoutObjObj i g :=
  let T := Functor.PushoutObjObj.ofHasPushout (curriedTensor (Cᵒᵖ ⥤ SSet.{u}))
    ((const C).map i) g
  let T' : (Functor.const Cᵒᵖ ⋙ curriedTensor (Cᵒᵖ ⥤ SSet.{u})).PushoutObjObj i g :=
    { pt := T.pt
      inl := T.inl
      inr := T.inr
      isPushout := T.isPushout
      ι := T.ι
      inl_ι := T.inl_ι
      inr_ι := T.inr_ι }
  T'.ofNatIso (constTensorLeftIso C)

open MonoidalCategory.Arrow in
/-- The pushout product with a constant presheaf is the one for the objectwise tensor. -/
def tensorPushoutObjObjιIso {K L : SSet.{u}} (i : K ⟶ L) {A B : Cᵒᵖ ⥤ SSet.{u}} (g : A ⟶ B) :
    ((const C).map i □ g) ≅ Arrow.mk (tensorPushoutObjObj i g).ι :=
  Arrow.isoMk (Iso.refl _) (((constTensorLeftIso C).app L).app B) (Category.id_comp _)

open MonoidalCategory.Arrow in
/-- `h □ (f □ g) ≅ f □ (g □ h)`: the pushout product is symmetric and associative. -/
def pushoutProductRotateIso (f g h : Arrow (Cᵒᵖ ⥤ SSet.{u})) : (h □ (f □ g)) ≅ (f □ (g □ h)) :=
  PushoutProduct.braiding _ _ ≪≫ PushoutProduct.associator _ _ _

open MonoidalCategory.Arrow in
/-- `const ∂Δ[n] □ const A ≅ const` of the inclusion of the boundary of `Δ[n] ⊗ L` relative to
`A`. -/
def constBoundaryUnionProdIso {L : SSet.{u}} (A : L.Subcomplex) (n : ℕ) :
    ((const C).map (SSet.boundary.{u} n).ι □ (const C).map A.ι) ≅
      Arrow.mk ((const C).map ((SSet.boundary.{u} n).unionProd A).ι) :=
  (constPushoutProductIso _ _).symm ≪≫
    (const C).mapArrow.mapIso (SSet.Subcomplex.unionProd.ιIso _ _).symm

open MonoidalCategory.Arrow in
/-- The corner map of the cotensor by a subcomplex inclusion lifts against the pushout products
of `c` with the boundary inclusions, if `p` lifts against them. -/
lemma hasLiftingProperty_pushoutProduct_cotensor {A' B' X Y : Cᵒᵖ ⥤ SSet.{u}} (c : A' ⟶ B')
    {p : X ⟶ Y}
    (hc : ∀ n : ℕ, HasLiftingProperty
      (c □ (const C).map (SSet.boundary.{u} n).ι).hom p)
    {L : SSet.{u}} (A : L.Subcomplex) (sq : (cotensor C).PullbackObjObj A.ι p) (n : ℕ) :
    HasLiftingProperty (c □ (const C).map (SSet.boundary.{u} n).ι).hom sq.π := by
  refine ((cotensorAdjunction₂ C).hasLiftingProperty_iff (tensorPushoutObjObj A.ι _) sq).1 ?_
  refine (HasLiftingProperty.iff_of_arrow_iso_left (tensorPushoutObjObjιIso A.ι _) p).1 ?_
  refine (HasLiftingProperty.iff_of_arrow_iso_left (pushoutProductRotateIso (Arrow.mk c)
    (Arrow.mk ((const C).map (SSet.boundary.{u} n).ι))
    (Arrow.mk ((const C).map A.ι))) p).2 ?_
  refine (HasLiftingProperty.iff_of_arrow_iso_left ((Arrow.pushoutProduct.obj (Arrow.mk c)).mapIso
    (constBoundaryUnionProdIso A n)) p).2 ?_
  exact hasLiftingProperty_pushoutProduct_const_of_mono c p hc _

/-! ### The theorem for a frame -/

open MonoidalCategory.Arrow in
/-- **What the cotensor theorem needs to know about a frame**: every generating map is a horn at a
representative or a pushout product `c □ const (∂Δ[n] ⟶ Δ[n])` of one of a set of maps `c`, with
all `n`; and the shift is compatible with the corner maps of cotensors. -/
structure CotensorData (F : SPshFrame C) where
  /-- The index of the maps `c`. -/
  Loc : Type u
  /-- The maps `c`. -/
  loc : Loc → Arrow (Cᵒᵖ ⥤ SSet.{u})
  /-- The index of `c □ const (∂Δ[n] ⟶ Δ[n])`. -/
  locGen : Loc → ℕ → F.Gen
  /-- The generating map of `locGen s n` is `c □ const (∂Δ[n] ⟶ Δ[n])`. -/
  gen_locGen (s : Loc) (n : ℕ) : F.gen (locGen s n) =
    (pushoutProduct.obj (loc s)).obj (Arrow.mk ((const C).map (SSet.boundary n).ι))
  /-- Every generating map is a horn or a `c □ const (∂Δ[n] ⟶ Δ[n])`. -/
  cases (g : F.Gen) : (∃ n i U, g = F.horn n i U) ∨ ∃ s n, g = locGen s n
  /-- A map lifts against the corner map of a cotensor of `p` after the left adjoint of the shift
  when it lifts against the corner maps of the cotensor of the shift of `p`. -/
  shift_lift (g : Arrow (Cᵒᵖ ⥤ SSet.{u})) {X Y : Cᵒᵖ ⥤ SSet.{u}} (p : X ⟶ Y) {K L : SSet.{u}}
    (i : K ⟶ L) [Mono i] (sq : (cotensor C).PullbackObjObj i p)
    (h : ∀ sq' : (cotensor C).PullbackObjObj i (F.shift.map p), HasLiftingProperty g.hom sq'.π) :
    HasLiftingProperty (F.shiftLeft.map g.hom) sq.π

variable {F : SPshFrame C} (D : CotensorData F)

include D in
/-- The cotensor by an inclusion of a subcomplex, for the generating maps: the corner map
`X ^ L ⟶ X ^ A ×_{Y ^ A} Y ^ L` has the right lifting property against them when `p` has. -/
theorem rlp_JBase_cotensor_π_of_subcomplex {X Y : Cᵒᵖ ⥤ SSet.{u}} {p : X ⟶ Y}
    (hp : F.JBase.rlp p) {L : SSet.{u}} (A : L.Subcomplex)
    (sq : (cotensor C).PullbackObjObj A.ι p) : F.JBase.rlp sq.π := by
  rintro _ _ _ ⟨g⟩
  rcases D.cases g with ⟨n, k, U, rfl⟩ | ⟨s, n, rfl⟩
  · have := F.fibration_app_sk hp U
    exact (HasLiftingProperty.iff_of_arrow_iso_left (eqToIso (F.gen_horn n k U)) _).2
      (hasLiftingProperty_horn_cotensor (F.sk.obj U) sq n k)
  · exact (HasLiftingProperty.iff_of_arrow_iso_left (eqToIso (D.gen_locGen s n)) _).2
      (hasLiftingProperty_pushoutProduct_cotensor (D.loc s).hom (fun m ↦
        (HasLiftingProperty.iff_of_arrow_iso_left (eqToIso (D.gen_locGen s m)) p).1
          (hp _ (MorphismProperty.ofHoms.mk (f := fun g : F.Gen ↦ (F.gen g).hom)
            (D.locGen s m)))) A sq n)

include D in
/-- The cotensor by a monomorphism `i : K ⟶ L` of simplicial sets, for the generating maps: the
corner map `X ^ L ⟶ X ^ K ×_{Y ^ K} Y ^ L` has the right lifting property against them when `p`
has. -/
theorem rlp_JBase_cotensor_π {X Y : Cᵒᵖ ⥤ SSet.{u}} {p : X ⟶ Y} (hp : F.JBase.rlp p)
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i] (sq : (cotensor C).PullbackObjObj i p) :
    F.JBase.rlp sq.π :=
  (F.JBase.rlp.arrow_mk_iso_iff
    (Functor.PullbackObjObj.π_iso_of_iso_left (f₁ := Arrow.mk i)
      (f₁' := Arrow.mk (SSet.Subcomplex.range i).ι) (f₃ := Arrow.mk p) sq
      (Functor.PullbackObjObj.ofHasPullback _ _ _)
      (Arrow.isoMk (asIso (SSet.Subcomplex.toRange i)) (Iso.refl _)))).2
    (rlp_JBase_cotensor_π_of_subcomplex D hp _ _)

include D in
/-- A generating map moved `k` times along the left adjoint of the shift lifts against the corner
map of the cotensor of a map with the right lifting property against `J`. -/
lemma hasLiftingProperty_genShift_cotensor (g : F.Gen) (k : ℕ) :
    ∀ {X Y : Cᵒᵖ ⥤ SSet.{u}} {p : X ⟶ Y} (_ : F.J.rlp p) {K L : SSet.{u}} (i : K ⟶ L) [Mono i]
      (sq : (cotensor C).PullbackObjObj i p), HasLiftingProperty (F.genShift g k).hom sq.π := by
  induction k with
  | zero =>
    intro X Y p hp K L i _ sq
    exact rlp_JBase_cotensor_π D (F.rlp_JBase hp) i sq _
      (MorphismProperty.ofHoms.mk (f := fun g : F.Gen ↦ (F.gen g).hom) g)
  | succ k ih =>
    intro X Y p hp K L i _ sq
    exact D.shift_lift (F.genShift g k) p i sq fun sq' ↦ ih (F.rlp_shift hp) i sq'

include D in
/-- **The cotensor theorem**: for `p : X ⟶ Y` with the right lifting property against `J` and a
monomorphism `i : K ⟶ L` of simplicial sets, the corner map `X ^ L ⟶ X ^ K ×_{Y ^ K} Y ^ L` has
the right lifting property against `J`. -/
theorem rlp_cotensor_π {X Y : Cᵒᵖ ⥤ SSet.{u}} {p : X ⟶ Y} (hp : F.J.rlp p)
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i] (sq : (cotensor C).PullbackObjObj i p) :
    F.J.rlp sq.π := by
  rintro _ _ _ ⟨g, k⟩
  exact hasLiftingProperty_genShift_cotensor D g k hp i sq

include D in
/-- For a fibrant `Y` and a monomorphism `i : K ⟶ L` of simplicial sets, the restriction
`Y ^ L ⟶ Y ^ K` has the right lifting property against `J`. For `∂Δ[1] ⟶ Δ[1]` this is the path
object `Y ^ Δ[1] ⟶ Y ^ ∂Δ[1]`. -/
theorem IsFibrant.rlp_cotensor_map {Y : Cᵒᵖ ⥤ SSet.{u}} (hY : F.IsFibrant Y)
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i] :
    F.J.rlp (((cotensor C).map i.op).app Y) :=
  rlp_cotensor_π D hY i
    (Functor.PullbackObjObj.ofIsTerminal (cotensor C) i (terminal.from Y) terminalIsTerminal)

end SPshFrame

end AtlasOfSpheres
