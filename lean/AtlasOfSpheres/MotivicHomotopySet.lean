import AtlasOfSpheres.MotivicNaturality
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable

/-!
# The motivic homotopy sheaves `π_{a,b}` as sheaves of sets, for `a ≥ b`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The set level of the homotopy sheaves of a pointed space `X` over `S`: `motivicPiSet X n w`, the
Nisnevich sheaf of sets `π_{n+w, w}(X)` on `Sm/S`, for every `n ≥ 0`. For `n = 0` it is the sheaf
`π_{w,w}(X)`, which has no group structure and which the kernel formula of
`MotivicHomotopy.lean` does not give. The construction:

1. `R X`: the fibrant replacement of `X`, a pointed space (`MotSpaceFtOn.fibrantReplacement`).
2. `Ω_{𝔾ₘ}^w R X` (`MotSpaceFtOn.gmLoopSpace`): the derived `𝔾ₘ`-loops, `w` times. One step is
   the homotopy fibre of the restriction `Z(𝔾ₘ × -) ⟶ Z` along the unit section
   (`gmHomotopyFiber`, `MotivicLoops.lean`), again a fibrant pointed space.
3. `V ↦ π_n((Ω_{𝔾ₘ}^w R X)(V))`: TauCeti's pointed homotopy classes of the values, a presheaf of
   sets on the site (`MotSpaceFtOn.piSet`); for `n = 0` the connected components.
4. Nisnevich sheafification (`setSheafify`), as for the group level.

## What is proved

* `motivicPiGrpToSetIso`: for `n ≥ 1` this sheaf of sets is the underlying sheaf of sets of the
  sheaf of groups `motivicPiGrp X (n - 1) w`. The two are built differently (derived loops of the
  space here, kernels of the restrictions of the homotopy groups there); they agree because the
  restriction `Z(𝔾ₘ × V) ⟶ Z(V)` has a section, so the long exact sequence of its homotopy fibre
  splits in positive degrees (`gmFiberPiMap`, `MotivicLoopsPi.lean`), and because sheafification
  commutes with the underlying sets (`grpSheafifyToSetIso`, mathlib's `PreservesSheafification`).

## What is not

The base point of the sheaf of sets is not recorded (the atlas's statements at the set level are
bijections of sheaves of sets). That the sheaf is Morel's `π_{a,b}(X)`, the sheaf of
`V ↦ [S^{a-b} ∧ 𝔾ₘ^{∧b} ∧ V₊, X]`, rests on what `MotivicHomotopy.lean` lists (the model structure
of the literature) and on the homotopy fibre of `Z(𝔾ₘ × -) ⟶ Z` being the derived pointed mapping
space `Map_*(𝔾ₘ, Z)`: the cofibre sequence `V₊ ⟶ (𝔾ₘ × V)₊ ⟶ 𝔾ₘ ∧ V₊`. Neither is formalized. The
abelian level (`motivicPiAb`, the sheaf of the abelianizations) is not compared; that the groups are
commutative already is proved in `EtaMotivic.lean`. Functoriality in `X` at the set level is not built, and no map of the atlas
(stabilization, realization) is defined on it.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti
open SSet.KanComplex

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-- The presheaf of sets `V ↦ π_n(Y(V), y)` of a simplicial presheaf with a base point. -/
def SPsh.piSet (Y : SPsh S) (y : Y.BasePoint) (n : ℕ) : (SmFtSite S)ᵒᵖ ⥤ Type u where
  obj V := π n (Y.obj V) (y.pt V)
  map f := TypeCat.ofHom (π.map (Y.map f) (y.map_pt f))
  map_id V := by
    ext a
    exact (pi_map_congr (Y.map_id V) _ a).trans (π.map_id a)
  map_comp f g := by
    ext a
    exact (pi_map_congr (Y.map_comp f g) _ a).trans
      (π.map_map (Y.map f) (y.map_pt f) (Y.map g) (y.map_pt g) a).symm

/-- The underlying presheaf of sets of the presheaf of groups `π_{n+1}`. -/
def SPsh.piGrpForgetIso (Y : SPsh S) [∀ V, SSet.KanComplex (Y.obj V)] (y : Y.BasePoint) (n : ℕ) :
    SPsh.piGrp Y y n ⋙ forget GrpCat.{u} ≅ SPsh.piSet Y y (n + 1) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    ext a
    rfl

namespace MotSpaceFtOn

/-- The presheaf of sets `V ↦ π_n(Z(V))` of a pointed space. -/
def piSet (Z : MotSpaceFtOn S) (n : ℕ) : (SmFtSite S)ᵒᵖ ⥤ Type u :=
  SPsh.piSet ((forget S).obj Z) Z.basePoint n

/-- The `w`-fold derived `𝔾ₘ`-loops `Ω_{𝔾ₘ}^w Z`: the homotopy fibre of `Z(𝔾ₘ × -) ⟶ Z`
(`gmHomotopyFiber`), `w` times. -/
def gmLoopSpace : ℕ → MotSpaceFtOn S → MotSpaceFtOn S
  | 0, Z => Z
  | w + 1, Z => gmLoopSpace w (gmHomotopyFiber Z)

instance gmLoopSpace_isFibrant : ∀ (w : ℕ) (Z : MotSpaceFtOn S) [Z.IsFibrant],
    (gmLoopSpace w Z).IsFibrant
  | 0, _, h => h
  | w + 1, Z, _ => gmLoopSpace_isFibrant w (gmHomotopyFiber Z)

/-- **The homotopy groups of the derived `𝔾ₘ`-loops are the `𝔾ₘ`-loops of the homotopy groups**:
`π_{m+1}(Ω_{𝔾ₘ}^w Z) ≅ gmLoops^[w] (π_{m+1} Z)`, the iterated kernels of the restrictions along the
unit sections, for a fibrant pointed space `Z` (`gmFiberPiMap`, `w` times). -/
def gmLoopSpacePiIso : ∀ (w : ℕ) (Z : MotSpaceFtOn S) [Z.IsFibrant] (m : ℕ),
    piGrp (gmLoopSpace w Z) m ≅ gmLoops^[w] (piGrp Z m)
  | 0, _, _, _ => Iso.refl _
  | w + 1, Z, h, m =>
    haveI : Z.IsFibrant := h
    haveI : IsIso (gmFiberPiMap Z m) := inferInstance
    (gmLoopSpacePiIso w (gmHomotopyFiber Z) m).trans
      (show gmLoops^[w] (piGrp (gmHomotopyFiber Z) m) ≅ gmLoops^[w] (gmLoops (piGrp Z m)) from
        @asIso _ _ _ _ _ (isIso_gmLoopsIterMap w (gmFiberPiMap Z m)))

/-- The presheaf of sets `V ↦ π_n((Ω_{𝔾ₘ}^w R X)(V))` behind `π_{n+w, w}(X)`. -/
def motivicPiSetPresheaf (X : MotSpaceFtOn S) (n w : ℕ) : (SmFtSite S)ᵒᵖ ⥤ Type u :=
  piSet (gmLoopSpace w X.fibrantReplacement) n

/-- The presheaf of sets behind `π_{n+1+w, w}(X)` is the underlying presheaf of sets of the
presheaf of groups behind it (`motivicPiPresheaf`, the kernel formula). -/
def motivicPiPresheafForgetIso (X : MotSpaceFtOn S) (n w : ℕ) :
    motivicPiPresheaf X n w ⋙ CategoryTheory.forget GrpCat.{u} ≅ motivicPiSetPresheaf X (n + 1) w :=
  Functor.isoWhiskerRight (eqToIso (motivicPiPresheaf_eq X n w) ≪≫
    (gmLoopSpacePiIso w X.fibrantReplacement n).symm) (CategoryTheory.forget GrpCat.{u}) ≪≫
    SPsh.piGrpForgetIso _ _ n

end MotSpaceFtOn

variable (S) in
/-- The Nisnevich sheaf of sets on `Sm/S` of a presheaf of sets on the site of finite type, as a
functor: restricted to the affine smooth schemes, sheafified there, and carried to `Sm/S` by the
equivalence of the sheaves on the two sites. -/
def setSheafifyFunctor : ((SmFtSite S)ᵒᵖ ⥤ Type u) ⥤ Sheaf (smNisnevichTopology S) (Type u) :=
  (Functor.whiskeringLeft _ _ _).obj (AffSmSite.toSmFt S).op ⋙
    presheafToSheaf (AffSmSite.nisnevichTopology S) (Type u) ⋙
    ((AffSmSite.toSm S).sheafPushforwardContinuous (Type u)
      (AffSmSite.nisnevichTopology S) (smNisnevichTopology S)).inv

/-- The Nisnevich sheaf of sets on `Sm/S` of a presheaf of sets on the site of finite type. -/
def setSheafify (P : (SmFtSite S)ᵒᵖ ⥤ Type u) : Sheaf (smNisnevichTopology S) (Type u) :=
  (setSheafifyFunctor S).obj P

/-- **The motivic homotopy sheaf `π_{n+w, w}(X)`, as a Nisnevich sheaf of sets**, for every
`n ≥ 0`: the sheaf of `V ↦ π_n((Ω_{𝔾ₘ}^w R X)(V))`. For `n = 0` this is the sheaf of the connected
components of the `w`-fold `𝔾ₘ`-loops of the fibrant replacement (`SSet.KanComplex.π.zeroEquiv`). -/
def motivicPiSet (X : MotSpaceFtOn S) (n w : ℕ) : Sheaf (smNisnevichTopology S) (Type u) :=
  setSheafify (MotSpaceFtOn.motivicPiSetPresheaf X n w)

/-- The underlying sheaf of sets of a sheaf of groups: a sheaf because the forgetful functor is
corepresented by `ℤ`. -/
def grpSheafToSet (F : Sheaf (smNisnevichTopology S) AddGrpCat.{u}) :
    Sheaf (smNisnevichTopology S) (Type u) where
  obj := F.obj ⋙ forget AddGrpCat.{u}
  property := (isSheaf_iff_isSheaf_of_type _ _).2 <|
    Presieve.isSheaf_iso _ (Functor.isoWhiskerLeft F.obj AddGrpCat.coyonedaObjIsoForget)
      (F.property (AddGrpCat.of (ULift.{u} ℤ)))

/-- The underlying set of the additive group of a group is the underlying set of the group. -/
def toAddGrpForgetIso : GrpCat.toAddGrp ⋙ forget AddGrpCat.{u} ≅ forget GrpCat.{u} :=
  NatIso.ofComponents (fun G ↦
    { hom := TypeCat.ofHom (Additive.toMul (α := G))
      inv := TypeCat.ofHom (Additive.ofMul (α := G)) }) fun f ↦ by
    ext a
    rfl

/-- **Sheafification commutes with the underlying sets**: the underlying sheaf of sets of the
sheaf of groups of a presheaf of groups is the sheaf of sets of its underlying presheaf. -/
def grpSheafifyToSetIso (P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) :
    grpSheafToSet (grpSheafify P) ≅ setSheafify (P ⋙ forget GrpCat.{u}) :=
  let J := AffSmSite.nisnevichTopology S
  let E₁ := (AffSmSite.toSm S).sheafPushforwardContinuous AddGrpCat.{u} J (smNisnevichTopology S)
  let E₂ := (AffSmSite.toSm S).sheafPushforwardContinuous (Type u) J (smNisnevichTopology S)
  let Q := (AffSmSite.toSmFt S).op ⋙ P ⋙ GrpCat.toAddGrp
  let G := (presheafToSheaf J AddGrpCat.{u}).obj Q
  let i₁ : grpSheafToSet (E₁.inv.obj G) ≅ E₂.inv.obj (E₂.obj (grpSheafToSet (E₁.inv.obj G))) :=
    E₂.asEquivalence.unitIso.app _
  let i₂ : E₂.obj (grpSheafToSet (E₁.inv.obj G)) ≅ (sheafCompose J (forget AddGrpCat.{u})).obj G :=
    show (sheafCompose J (forget AddGrpCat.{u})).obj (E₁.obj (E₁.inv.obj G)) ≅
        (sheafCompose J (forget AddGrpCat.{u})).obj G from
      (sheafCompose J (forget AddGrpCat.{u})).mapIso (E₁.asEquivalence.counitIso.app G)
  let i₃ : (sheafCompose J (forget AddGrpCat.{u})).obj G ≅
      (presheafToSheaf J (Type u)).obj (Q ⋙ forget AddGrpCat.{u}) :=
    ((sheafComposeNatIso J (forget AddGrpCat.{u})
      (sheafificationAdjunction J _) (sheafificationAdjunction J _)).app Q).symm
  let i₄ : Q ⋙ forget AddGrpCat.{u} ≅ (AffSmSite.toSmFt S).op ⋙ P ⋙ forget GrpCat.{u} :=
    Functor.isoWhiskerLeft (AffSmSite.toSmFt S).op (Functor.isoWhiskerLeft P toAddGrpForgetIso)
  i₁ ≪≫ E₂.inv.mapIso (i₂ ≪≫ i₃ ≪≫ (presheafToSheaf J (Type u)).mapIso i₄)

/-- **The set level is the underlying sheaf of sets of the group level**: for `n ≥ 1` the sheaf of
sets `π_{n+w, w}(X)` defined through the derived `𝔾ₘ`-loops is the underlying sheaf of sets of the
sheaf of groups `motivicPiGrp`, which is defined through the kernel formula. -/
def motivicPiGrpToSetIso (X : MotSpaceFtOn S) (n w : ℕ) :
    grpSheafToSet (motivicPiGrp X n w) ≅ motivicPiSet X (n + 1) w :=
  grpSheafifyToSetIso _ ≪≫
    (setSheafifyFunctor S).mapIso (MotSpaceFtOn.motivicPiPresheafForgetIso X n w)

end AtlasOfSpheres
