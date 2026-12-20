import AtlasOfSpheres.Theory.Motivic.MotivicFibrant
import AtlasOfSpheres.Theory.Presheaf.SPshCotensor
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

The proof is the frame's (`Theory/Presheaf/SPshCotensor.lean`, decision 37): this file gives the
motivic `SPshFrame.CotensorData` (`SPsh.motivicCotensorData`): the generating maps are the horns
and the pushout products `c □ const (∂Δ[n] ⟶ Δ[n])` of the mapping cylinder inclusions `c` of the
localizing maps (`SPsh.SmallLocIndex`), and the corner map of the cotensor of `p(𝔾ₘ × -)` is the
corner map of the cotensor of `p` at `𝔾ₘ × -`, on the nose (`SPsh.cotensorPullbackObjObjGmShift`),
because cotensors are objectwise. The helper isomorphisms of pushout products that used to be here
are the frame's, under the same names in the namespace `SPshFrame`.

For the internal hom, simplicial presheaves are monoidal closed: the site is essentially small,
so the closed structure of the presheaves on its small model (mathlib) is transported along the
equivalence. It has no definitional properties and only its adjunction is used.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite


noncomputable section

namespace AtlasOfSpheres

variable (S : Scheme.{u})

/-- Simplicial presheaves on the small model of the site. -/
abbrev SPsh.Small : Type (u + 1) := (SmFtSite.Sk S)ᵒᵖ ⥤ SSet.{u}

/-- The small model of the site has internal homs of simplicial presheaves (a functor category). -/
instance : MonoidalClosed (SPsh.Small S) := Functor.functorCategoryMonoidalClosed _ _

/-- Restriction to the small model of the site, an equivalence. -/
abbrev SPsh.toSmall : SPsh S ⥤ SPsh.Small S :=
  (Functor.whiskeringLeft _ _ SSet.{u}).obj (equivSmallModel.{u} (SmFtSite S)).op.inverse

/-- Simplicial presheaves on `Sm/S` are monoidal closed, transported along the equivalence with the
small model. -/
instance : MonoidalClosed (SPsh S) :=
  MonoidalClosed.ofEquiv (SPsh.toSmall S) (SPsh.toSmall S).asEquivalence.toAdjunction

/-- Limits of simplicial sets indexed by the essentially small site exist. -/
instance : HasLimitsOfShape (SmFtSite S)ᵒᵖ SSet.{u} :=
  hasLimitsOfShape_of_essentiallySmall.{u} _ _

namespace SPsh

variable {S}

variable (S) in
/-- The tensor of a simplicial set with a simplicial presheaf, objectwise:
`(K ⊗ A)(U) = K ⊗ A(U)`. -/
abbrev tensorBifunctor : SSet.{u} ⥤ SPsh S ⥤ SPsh S := SPshFrame.tensorBifunctor (SmFtSite S)

variable (S) in
/-- The cotensor of a simplicial presheaf by a simplicial set, objectwise:
`(Y ^ K)(U) = K ⟶[SSet] Y(U)`. -/
abbrev cotensor : SSet.{u}ᵒᵖ ⥤ SPsh S ⥤ SPsh S := SPshFrame.cotensor (SmFtSite S)

variable (S) in
/-- Maps `K ⊗ A ⟶ Y` are maps `A ⟶ Y ^ K`. -/
abbrev cotensorAdjunction₂ : tensorBifunctor S ⊣₂ cotensor S :=
  SPshFrame.cotensorAdjunction₂ (SmFtSite S)

/-- The values of the corner map of a cotensor are the corner maps of simplicial sets. -/
abbrev cotensorPullbackObjObjApp {K L : SSet.{u}} {i : K ⟶ L} {X Y : SPsh S} {p : X ⟶ Y}
    (sq : (cotensor S).PullbackObjObj i p) (U : (SmFtSite S)ᵒᵖ) :
    MonoidalClosed.internalHom.PullbackObjObj i (p.app U) :=
  SPshFrame.cotensorPullbackObjObjApp sq U

open MonoidalCategory.Arrow in
/-- If the pushout products of `c` with the boundary inclusions lift against `p`, so do its
pushout products with all monomorphisms of simplicial sets. -/
lemma hasLiftingProperty_pushoutProduct_const_of_mono {A B X Y : SPsh S} (c : A ⟶ B) (p : X ⟶ Y)
    (hc : ∀ n : ℕ, HasLiftingProperty (c □ (const S).map (SSet.boundary.{u} n).ι).hom p)
    {K L : SSet.{u}} (m : K ⟶ L) [Mono m] :
    HasLiftingProperty (c □ (const S).map m).hom p :=
  SPshFrame.hasLiftingProperty_pushoutProduct_const_of_mono c p hc m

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

/-- The localizing maps over the representatives: the index of the maps `c` whose pushout products
`c □ const (∂Δ[n] ⟶ Δ[n])` are generating maps. -/
inductive SmallLocIndex (S : Scheme.{u}) : Type u
  | empty
  | square (D : SmFtSite.SmallDistSquare S)
  | affineLine (U : SmFtSite.Sk S)

/-- The localizing map of an index on representatives. -/
def SmallLocIndex.toLocalizingIndex : SmallLocIndex S → LocalizingIndex S
  | .empty => .empty
  | .square D => .square D.toDistSquare
  | .affineLine U => .affineLine ((SmFtSite.sk S).obj U)

/-- The index of the generating map `c □ const (∂Δ[n] ⟶ Δ[n])`. -/
def SmallLocIndex.toSmallGenIndex : SmallLocIndex S → ℕ → SmallGenIndex S
  | .empty, n => .empty n
  | .square D, n => .square D n
  | .affineLine U, n => .affineLine U n

variable (S) in
/-- **The motivic frame for the cotensor theorem**: the generating maps are the horns and the
pushout products of the mapping cylinder inclusions of the localizing maps with the boundary
inclusions, and the shift along `𝔾ₘ × -` commutes with cotensors on the nose. -/
def motivicCotensorData : SPshFrame.CotensorData (motivicFrame S) where
  Loc := SmallLocIndex S
  loc s := Arrow.mk (mapCylι (localizing s.toLocalizingIndex).hom)
  locGen := SmallLocIndex.toSmallGenIndex
  gen_locGen s n := by cases s <;> rfl
  cases g := by
    cases g with
    | horn n i U => exact Or.inl ⟨n, i, U, rfl⟩
    | empty n => exact Or.inr ⟨.empty, n, rfl⟩
    | square D n => exact Or.inr ⟨.square D, n, rfl⟩
    | affineLine U n => exact Or.inr ⟨.affineLine U, n, rfl⟩
  shift_lift := by
    intro _ _ _ _ _ _ _ _ sq h
    exact ((gmAdjunction S).hasLiftingProperty_iff _ sq.π).2 (h (cotensorPullbackObjObjGmShift sq))

/-- The cotensor by a monomorphism `i : K ⟶ L` of simplicial sets, for the generating maps over
the representatives: the corner map `X ^ L ⟶ X ^ K ×_{Y ^ K} Y ^ L` has the right lifting
property against them when `p` has. -/
theorem rlp_motivicJBase_cotensor_π {X Y : SPsh S} {p : X ⟶ Y} (hp : (motivicJBase S).rlp p)
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i] (sq : (cotensor S).PullbackObjObj i p) :
    (motivicJBase S).rlp sq.π :=
  SPshFrame.rlp_JBase_cotensor_π (motivicCotensorData S) hp i sq

/-- A generating map extended `k` times along `𝔾ₘ × -` lifts against the corner map of the
cotensor of `p`. -/
lemma hasLiftingProperty_genGm_cotensor (j : SmallGenIndex S) (k : ℕ) {X Y : SPsh S}
    {p : X ⟶ Y} (hp : (motivicJ S).rlp p) {K L : SSet.{u}} (i : K ⟶ L) [Mono i]
    (sq : (cotensor S).PullbackObjObj i p) : HasLiftingProperty (genGm j k).hom sq.π :=
  SPshFrame.hasLiftingProperty_genShift_cotensor (motivicCotensorData S) j k hp i sq

/-- The cotensor of a `J`-fibration `p : X ⟶ Y` by a monomorphism `i : K ⟶ L` of simplicial
sets: the corner map `X ^ L ⟶ X ^ K ×_{Y ^ K} Y ^ L` has the right lifting property against
`J`. -/
theorem rlp_cotensor_π {X Y : SPsh S} {p : X ⟶ Y} (hp : (motivicJ S).rlp p)
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i] (sq : (cotensor S).PullbackObjObj i p) :
    (motivicJ S).rlp sq.π :=
  SPshFrame.rlp_cotensor_π (motivicCotensorData S) hp i sq

/-- For a motivically fibrant `Y` and a monomorphism `i : K ⟶ L` of simplicial sets, the
restriction `Y ^ L ⟶ Y ^ K` has the right lifting property against `J`. For `∂Δ[1] ⟶ Δ[1]` this
is the path object `Y ^ Δ[1] ⟶ Y ^ ∂Δ[1]`. -/
theorem IsMotivicFibrant.rlp_cotensor_map {Y : SPsh S} (hY : IsMotivicFibrant Y)
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i] :
    (motivicJ S).rlp (((cotensor S).map i.op).app Y) :=
  SPshFrame.IsFibrant.rlp_cotensor_map (motivicCotensorData S) hY i

end SPsh

end AtlasOfSpheres
