import AtlasOfSpheres.GmProduct
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Monoidal.PushoutProduct
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.SmallObject.Basic
import TauCeti.AlgebraicGeometry.Sites.Nisnevich.DistinguishedSquare
import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.AddBasepoint

/-!
# The maps whose injective objects are the motivically fibrant spaces

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The third and fourth steps towards a real `π_{a,b}`: the set `J` (`motivicJ`, pointed
`motivicJPointed`), the small object argument for it, and the fibrant replacement functor it gives
(`SPsh.fibrantReplacement`). Unpointed simplicial presheaves on the essentially small site of smooth
`S`-schemes of finite type are `SPsh S`; `y U` is the representable (`SPsh.rep`), discrete in the
simplicial direction. The motivic model structure (Morel–Voevodsky; as a left Bousfield
localization of the projective model structure, Dugger–Hollander–Isaksen and Blander) inverts
three kinds of maps (`SPsh.localizing`):

* the empty presheaf to `y ∅` (the value on the empty scheme is a point);
* for each elementary distinguished square `U ⟶ X ⟵ V` with `W = U ×_X V` (TauCeti's
  `ElementaryDistinguishedSquare`, `SmFtSite.DistSquare`), the homotopy pushout
  `y U ∪_{y W ⊗ Δ[1]} y V ⟶ y X` (the double mapping cylinder, `SPsh.hoPushoutπ`): Nisnevich
  descent;
* `y (U × 𝔸¹) ⟶ y U` (mathlib's `𝔸(PUnit; U)`): `𝔸¹`-invariance.

The generating maps (`motivicJBase`) are the horn inclusions `F_U Λ[n+1, i] ⟶ F_U Δ[n+1]`, with
`F_U K = K ⊗ y U` as mathlib's left adjoint of evaluation at `U` (`evaluationLeftAdjoint`), and,
for each localizing map `s`, the pushout products of the mapping cylinder inclusion of `s` with
`∂Δ[n] ⟶ Δ[n]` (Hirschhorn, Model Categories and Their Localizations, 4.2.1). Their injective
objects are the projectively fibrant presheaves that are local for the localizing maps
(Hirschhorn 4.2.4), which are the fibrant objects of the localization (3.4.1). That the motivic
model structure is this localization is the literature's theorem, not formalized here; nor is the
model structure itself.

The generating maps are a set: they are indexed by a small category of representatives of the site
(`SPsh.SmallGenIndex`); that the maps over all of the site have the same injective objects is not
formalized.

`J` (`motivicJ`) consists of the generating maps and of their left Kan extensions along the
powers of `𝔾ₘ × -` (`SPsh.genGm`). The left Kan extension along `𝔾ₘ × -` (`SPsh.gmLan`, which is
`A ↦ A × y 𝔾ₘ`) sends the generating map over `U` to the one over `𝔾ₘ × U`: a horn `F_U Λ ⟶ F_U Δ`
to `F_{𝔾ₘ × U} Λ ⟶ F_{𝔾ₘ × U} Δ`, and a localizing map to the localizing map of the empty scheme
`𝔾ₘ × ∅`, of the distinguished square `𝔾ₘ × D`, of the projection `𝔾ₘ × U × 𝔸¹ ⟶ 𝔾ₘ × U`. So these
are generating maps over all of the site and `J` has the same injective objects as the generating
maps (neither statement is formalized, and neither is used). The reason for adding them: `J` is
closed under the left adjoint of `Y ↦ Y(𝔾ₘ × -)`, so `Y(𝔾ₘ × -)` is motivically fibrant when `Y` is
(`SPsh.rlp_gmShift`, `SPsh.IsMotivicFibrant.gmShift`) by the adjunction alone; without them this
needs the comparison of the generating maps over the site with those over the representatives.
That closure is what the `𝔾ₘ`-loops of a fibrant presheaf, and with them the suspension maps of the
stable homotopy sheaves, need. The small object argument applies (`HasSmallObjectArgument (motivicJ S)`), because
simplicial presheaves on an essentially small category are locally presentable (mathlib), so the
domains of a small set of maps are `κ`-presentable for one regular cardinal `κ`. It gives the
functor `SPsh.fibrantReplacement` with `X ⟶ R X` natural (`SPsh.toFibrantReplacement`), where `R X`
is motivically fibrant (`SPsh.IsMotivicFibrant`, the right lifting property against `J`) and
`X ⟶ R X` is a retract of a transfinite composition of pushouts of coproducts of maps in `J`.

A motivically fibrant presheaf is objectwise a Kan complex (`SPsh.IsMotivicFibrant.kanComplex`): by
the adjunction, a lift against `F_U Λ ⟶ F_U Δ` is a horn filler in `X(U)`. So the values of `R X`
have homotopy groups.
-/

universe u
open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-- Simplicial presheaves on smooth `S`-schemes of finite type (unpointed). -/
abbrev SPsh (S : Scheme.{u}) : Type (u + 1) := (SmFtSite S)ᵒᵖ ⥤ SSet.{u}

namespace SPsh


/-- The constant simplicial presheaf. -/
abbrev const (S : Scheme.{u}) : SSet.{u} ⥤ SPsh S := Functor.const _

/-- The representable presheaf `y U`, as a discrete simplicial presheaf. -/
def rep (S : Scheme.{u}) : SmFtSite S ⥤ SPsh S :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (Functor.const SimplexCategoryᵒᵖ)

/-- The vertex `i` of `Δ[1]`, from the unit. -/
def vertex (i : Fin 2) : 𝟙_ (SPsh S) ⟶ (const S).obj Δ[1] :=
  (const S).map (SSet.stdSimplex.isTerminalObj₀.from (𝟙_ SSet) ≫ SSet.stdSimplex.map (SimplexCategory.δ i))

/-- The cylinder `F ⊗ Δ[1]`. -/
def cyl (F : SPsh S) : SPsh S := F ⊗ (const S).obj Δ[1]

/-- The ends `F ⟶ F ⊗ Δ[1]` of the cylinder. -/
def cylι (F : SPsh S) (i : Fin 2) : F ⟶ cyl F := (ρ_ F).inv ≫ F ◁ vertex i

/-- The map `Δ[1] ⟶ *`, constant. -/
def cylToUnit : (const S).obj Δ[1] ⟶ 𝟙_ (SPsh S) :=
  (const S).map (CartesianMonoidalCategory.toUnit Δ[1])

@[reassoc (attr := simp)]
lemma vertex_cylToUnit (i : Fin 2) : vertex (S := S) i ≫ cylToUnit = 𝟙 _ := by
  simp only [vertex, cylToUnit, ← Functor.map_comp]
  rw [CartesianMonoidalCategory.toUnit_unique (_ ≫ _) (𝟙 _)]
  exact (const S).map_id _

/-- The projection of the cylinder. -/
def cylπ (F : SPsh S) : cyl F ⟶ F := F ◁ cylToUnit ≫ (ρ_ F).hom

@[reassoc (attr := simp)]
lemma cylι_π (F : SPsh S) (i : Fin 2) : cylι F i ≫ cylπ F = 𝟙 F := by
  have h := congrArg (fun g ↦ (ρ_ F).inv ≫ F ◁ g ≫ (ρ_ F).hom) (vertex_cylToUnit (S := S) i)
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id] at h
  simp only [cylι, cylπ, Category.assoc]
  exact h

/-- The mapping cylinder of `s : A ⟶ B`: `A ⊗ Δ[1]` glued to `B` along `A ⊗ {1}`. -/
def mapCyl {A B : SPsh S} (s : A ⟶ B) : SPsh S := pushout (cylι A 1) s

/-- The inclusion of `A` at the free end of the mapping cylinder, a projective cofibration when
`A` and `B` are cofibrant. -/
def mapCylι {A B : SPsh S} (s : A ⟶ B) : A ⟶ mapCyl s := cylι A 0 ≫ pushout.inl _ _

/-- The projection of the mapping cylinder to `B`, a simplicial homotopy equivalence. -/
def mapCylπ {A B : SPsh S} (s : A ⟶ B) : mapCyl s ⟶ B :=
  pushout.desc (cylπ A ≫ s) (𝟙 B) (by simp)

@[reassoc (attr := simp)]
lemma mapCylι_π {A B : SPsh S} (s : A ⟶ B) : mapCylι s ≫ mapCylπ s = s := by
  erw [mapCylι, mapCylπ, Category.assoc, pushout.inl_desc, cylι_π_assoc]

end SPsh

open TauCeti.AlgebraicGeometry.Scheme in
/-- An elementary distinguished square of smooth `S`-schemes of finite type: an elementary
distinguished square `U ⟶ X ⟵ V` (TauCeti, Morel–Voevodsky §3.1, Definition 1.3) over an object
`X` of the site, whose schemes `U`, `V` and `U ×_X V` are quasi-compact (automatic over a noetherian
base, where every open of a scheme of finite type is of finite type) and `V` separated (then so are
`U` and `U ×_X V`, which are open in `X` and `V`). -/
structure SmFtSite.DistSquare (S : Scheme.{u}) where
  /-- The scheme that is covered. -/
  X : SmFtSite S
  /-- The square. -/
  Q : ElementaryDistinguishedSquare X.obj.left
  [compactSpace_U : CompactSpace Q.U]
  [compactSpace_V : CompactSpace Q.V]
  [compactSpace_W : CompactSpace (Limits.pullback (C := Scheme.{u}) Q.j Q.p)]
  [isSeparated_V : Q.V.IsSeparated]

namespace SmFtSite.DistSquare

attribute [instance] compactSpace_U compactSpace_V compactSpace_W isSeparated_V

variable (D : SmFtSite.DistSquare S)

instance : D.Q.U.IsSeparated := .of_hom D.Q.j

instance : (pullback D.Q.j D.Q.p).IsSeparated := .of_hom (pullback.snd D.Q.j D.Q.p)

/-- The open `U`, as an object of the site. -/
def U : SmFtSite S := SmFtSite.mk' (D.Q.j ≫ D.X.obj.hom)

/-- The étale neighbourhood `V`, as an object of the site. -/
def V : SmFtSite S := SmFtSite.mk' (D.Q.p ≫ D.X.obj.hom)

/-- The intersection `W = U ×_X V`, as an object of the site. -/
def W : SmFtSite S := SmFtSite.mk' (pullback.snd D.Q.j D.Q.p ≫ D.Q.p ≫ D.X.obj.hom)

/-- `j : U ⟶ X`. -/
def j : D.U ⟶ D.X := SmFtSite.homMk D.Q.j rfl

/-- `p : V ⟶ X`. -/
def p : D.V ⟶ D.X := SmFtSite.homMk D.Q.p rfl

/-- `W ⟶ U`. -/
def wu : D.W ⟶ D.U := SmFtSite.homMk (pullback.fst D.Q.j D.Q.p)
  (pullback.condition_assoc D.X.obj.hom)

/-- `W ⟶ V`. -/
def wv : D.W ⟶ D.V := SmFtSite.homMk (pullback.snd D.Q.j D.Q.p) rfl

lemma comm : D.wu ≫ D.j = D.wv ≫ D.p :=
  ObjectProperty.hom_ext _ (MorphismProperty.Over.Hom.ext (by exact pullback.condition))

end SmFtSite.DistSquare

/-- The affine line `U × 𝔸¹` over an object `U` of the site. -/
def SmFtSite.affineLine (U : SmFtSite S) : SmFtSite S :=
  haveI : CompactSpace 𝔸(PUnit.{u + 1}; U.obj.left) :=
    QuasiCompact.compactSpace_of_compactSpace (𝔸(PUnit.{u + 1}; U.obj.left) ↘ U.obj.left)
  haveI : 𝔸(PUnit.{u + 1}; U.obj.left).IsSeparated :=
    .of_hom (𝔸(PUnit.{u + 1}; U.obj.left) ↘ U.obj.left)
  SmFtSite.mk' ((𝔸(PUnit.{u + 1}; U.obj.left) ↘ U.obj.left) ≫ U.obj.hom)

/-- The projection `U × 𝔸¹ ⟶ U`. -/
def SmFtSite.affineLineπ (U : SmFtSite S) : U.affineLine ⟶ U :=
  SmFtSite.homMk (𝔸(PUnit.{u + 1}; U.obj.left) ↘ U.obj.left) rfl

/-- The empty scheme, as an object of the site. -/
def SmFtSite.empty (S : Scheme.{u}) : SmFtSite S := SmFtSite.mk' (Scheme.emptyTo S)

namespace SPsh

/-- The homotopy pushout `y U ∪_{y W × Δ[1]} y V` of a distinguished square (the double mapping
cylinder). -/
def hoPushout (D : SmFtSite.DistSquare S) : SPsh S :=
  pushout (mapCylι ((rep S).map D.wu)) ((rep S).map D.wv)

/-- The comparison map from the homotopy pushout of a distinguished square to `y X`. -/
def hoPushoutπ (D : SmFtSite.DistSquare S) : hoPushout D ⟶ (rep S).obj D.X :=
  pushout.desc (mapCylπ _ ≫ (rep S).map D.j) ((rep S).map D.p) (by
    erw [mapCylι_π_assoc, ← Functor.map_comp, ← Functor.map_comp, D.comm])

/-- The maps that the motivic localization inverts (Morel–Voevodsky; in this form Dugger–Hollander–
Isaksen and Blander): the empty presheaf to the empty scheme, the homotopy pushout of a
distinguished square to its base, and `𝔸¹`-projections. -/
inductive LocalizingIndex (S : Scheme.{u}) : Type (u + 1)
  | empty
  | square (D : SmFtSite.DistSquare S)
  | affineLine (U : SmFtSite S)

/-- The map of a `LocalizingIndex`. -/
def localizing : LocalizingIndex S → Arrow (SPsh S)
  | .empty => Arrow.mk (initial.to ((rep S).obj (SmFtSite.empty S)))
  | .square D => Arrow.mk (hoPushoutπ D)
  | .affineLine U => Arrow.mk ((rep S).map U.affineLineπ)

/-- The index of the generating trivial cofibrations: horns `F_U Λ[n+1, i] ⟶ F_U Δ[n+1]`, where
`F_U K = ∐_{Hom(-, U)} K ≅ K ⊗ y U` is the left adjoint of evaluation at `U`
(objectwise weak equivalences, the projective model structure), and for every localizing map `s`
and `n` the pushout product of the mapping cylinder inclusion of `s` with `∂Δ[n] ⟶ Δ[n]`
(Hirschhorn's horns on `s`, Model Categories and Their Localizations, 4.2.1). -/
inductive GenIndex (S : Scheme.{u}) : Type (u + 1)
  | horn (n : ℕ) (i : Fin (n + 2)) (U : SmFtSite S)
  | localizing (s : LocalizingIndex S) (n : ℕ)

open MonoidalCategory.Arrow in
/-- The generating trivial cofibration of an index. -/
def gen : GenIndex S → Arrow (SPsh S)
  | .horn n i U =>
      Arrow.mk ((evaluationLeftAdjoint SSet.{u} (Opposite.op U)).map (SSet.horn (n + 1) i).ι)
  | .localizing s n =>
      (pushoutProduct.obj (Arrow.mk (mapCylι (localizing s).hom))).obj
        (Arrow.mk ((const S).map (SSet.boundary n).ι))

end SPsh

/-! ### A small set of representatives

The small object argument needs a set of maps, so `J` is indexed by a small category of
representatives of the site (`SmFtSite.Sk`, mathlib's small model): the horns and `𝔸¹`-projections
over its objects, and the distinguished squares `O ⟶ X ⟵ V` with `X` and `V` among its objects
and `O` an open subscheme of `X`. Every distinguished square of the site is isomorphic to one of
these (its open immersion to the inclusion of its image), so the injective objects are the same
as for all of `SPsh.gen`; that comparison is not formalized. -/

/-- A small category of representatives of the smooth `S`-schemes of finite type. -/
abbrev SmFtSite.Sk (S : Scheme.{u}) : Type u := SmallModel.{u} (SmFtSite S)

/-- The representatives, as objects of the site. -/
def SmFtSite.sk (S : Scheme.{u}) : SmFtSite.Sk S ⥤ SmFtSite S := (equivSmallModel _).inverse

open AlgebraicGeometry.Scheme.IdealSheafData in
/-- An elementary distinguished square on representatives: an open `O` of a representative `X`
and an étale `p : V ⟶ X` from a representative, an isomorphism over the reduced complement of `O`;
`O` and `O ×_X V` quasi-compact. A `u`-small type. -/
structure SmFtSite.SmallDistSquare (S : Scheme.{u}) : Type u where
  /-- The scheme that is covered. -/
  X : SmFtSite.Sk S
  /-- The open subscheme. -/
  O : ((SmFtSite.sk S).obj X).obj.left.Opens
  /-- The étale neighbourhood of the complement. -/
  V : SmFtSite.Sk S
  /-- The étale morphism `V ⟶ X`. -/
  p : (SmFtSite.sk S).obj V ⟶ (SmFtSite.sk S).obj X
  [etale : Etale p.hom.left]
  isIso : IsIso (Limits.pullback.snd p.hom.left (vanishingIdeal O.ι.opensRange.compl).subschemeι)
  [compactSpace_O : CompactSpace O.toScheme]
  [compactSpace_W : CompactSpace (Limits.pullback (C := Scheme.{u}) O.ι p.hom.left)]

attribute [instance] SmFtSite.SmallDistSquare.etale SmFtSite.SmallDistSquare.compactSpace_O
  SmFtSite.SmallDistSquare.compactSpace_W

/-- The distinguished square of the site. -/
def SmFtSite.SmallDistSquare.toDistSquare (D : SmFtSite.SmallDistSquare S) :
    SmFtSite.DistSquare S where
  X := (SmFtSite.sk S).obj D.X
  Q :=
    { U := D.O.toScheme
      V := ((SmFtSite.sk S).obj D.V).obj.left
      j := D.O.ι
      p := D.p.hom.left
      isIso_pullback_snd := D.isIso }

namespace SPsh

/-- The small index of `J`: `GenIndex` on representatives. -/
inductive SmallGenIndex (S : Scheme.{u}) : Type u
  | horn (n : ℕ) (i : Fin (n + 2)) (U : SmFtSite.Sk S)
  | empty (n : ℕ)
  | square (D : SmFtSite.SmallDistSquare S) (n : ℕ)
  | affineLine (U : SmFtSite.Sk S) (n : ℕ)

/-- The index of the generating map. -/
def SmallGenIndex.toGenIndex : SmallGenIndex S → GenIndex S
  | .horn n i U => .horn n i ((SmFtSite.sk S).obj U)
  | .empty n => .localizing .empty n
  | .square D n => .localizing (.square D.toDistSquare) n
  | .affineLine U n => .localizing (.affineLine ((SmFtSite.sk S).obj U)) n

end SPsh

/-- The generating maps over the representatives: horns, which detect the projectively fibrant
presheaves, and Hirschhorn's horns on the localizing maps (4.2.4 with 3.4.1), which detect the
local ones; over a small set of representatives (`SPsh.SmallGenIndex`). `motivicJ` adds their
products with powers of `𝔾ₘ`. -/
def motivicJBase (S : Scheme.{u}) : MorphismProperty (SPsh S) :=
  .ofHoms fun i : SPsh.SmallGenIndex S ↦ (SPsh.gen i.toGenIndex).hom

/-! ### Closing up under `𝔾ₘ × -`

`Y ↦ Y(𝔾ₘ × -)` (`SPsh.gmShift`) has a left adjoint, the left Kan extension along `𝔾ₘ × -`
(`SPsh.gmLan`; it is `A ↦ A × y 𝔾ₘ`, which is not formalized and not used). `J` is closed under
it by construction, so that `Y(𝔾ₘ × -)` is motivically fibrant when `Y` is
(`SPsh.rlp_gmShift`). The left Kan extension sends a generator over `U` to the generator over
`𝔾ₘ × U`, which is not a representative; that the generators over all of the site have the same
injective objects as those over the representatives is not formalized, and with the closure it is
not needed. -/

instance (S : Scheme.{u}) (Y : (SmFtSite S)ᵒᵖ) :
    HasColimitsOfShape (CostructuredArrow (SmFtSite.gmProd S).op Y) SSet.{u} :=
  hasColimitsOfShape_of_essentiallySmall.{u} _ _

namespace SPsh

/-- `Y ↦ Y(𝔾ₘ × -)`. -/
def gmShift (S : Scheme.{u}) : SPsh S ⥤ SPsh S :=
  (Functor.whiskeringLeft _ _ _).obj (SmFtSite.gmProd S).op

/-- The left adjoint of `Y ↦ Y(𝔾ₘ × -)`: the left Kan extension along `𝔾ₘ × -`. -/
def gmLan (S : Scheme.{u}) : SPsh S ⥤ SPsh S := (SmFtSite.gmProd S).op.lan

/-- The left Kan extension along `𝔾ₘ × -` is left adjoint to `Y ↦ Y(𝔾ₘ × -)`. -/
def gmAdjunction (S : Scheme.{u}) : gmLan S ⊣ gmShift S := Functor.lanAdjunction _ _

instance (S : Scheme.{u}) : (gmShift S).IsRightAdjoint := ⟨_, ⟨gmAdjunction S⟩⟩

/-- The generating map of an index, extended `k` times along `𝔾ₘ × -`. -/
def genGm (i : SmallGenIndex S) : ℕ → Arrow (SPsh S)
  | 0 => gen i.toGenIndex
  | k + 1 => (gmLan S).mapArrow.obj (genGm i k)

end SPsh

/-- The set `J` whose injective objects are the motivically fibrant simplicial presheaves on
smooth `S`-schemes of finite type: the generating maps over the representatives
(`motivicJBase`: its injective objects are projectively fibrant, by the horns, and local with
respect to the localizing maps), and their left Kan extensions along the powers of `𝔾ₘ × -`,
which are generating maps over `𝔾ₘ^k × U`. Every map in `J` is a trivial cofibration of the
motivic model structure, so the small object argument for `J` is a fibrant replacement. `J` is not
claimed to generate the trivial cofibrations of that model structure. -/
def motivicJ (S : Scheme.{u}) : MorphismProperty (SPsh S) :=
  .ofHoms fun i : SPsh.SmallGenIndex S × ℕ ↦ (SPsh.genGm i.1 i.2).hom

/-- The generating maps over the representatives are in `J`. -/
lemma motivicJBase_le (S : Scheme.{u}) : motivicJBase S ≤ motivicJ S := by
  rintro _ _ _ ⟨i⟩
  exact MorphismProperty.ofHoms.mk (i, 0)

/-- A map with the right lifting property against `J` has it against the generating maps over
the representatives. -/
lemma rlp_motivicJBase {X Y : SPsh S} {p : X ⟶ Y} (hp : (motivicJ S).rlp p) :
    (motivicJBase S).rlp p :=
  MorphismProperty.antitone_rlp (motivicJBase_le S) _ hp

/-- `p ↦ p(𝔾ₘ × -)` preserves the right lifting property against `J`. -/
theorem SPsh.rlp_gmShift {X Y : SPsh S} {p : X ⟶ Y} (hp : (motivicJ S).rlp p) :
    (motivicJ S).rlp ((SPsh.gmShift S).map p) := by
  rintro _ _ _ ⟨i, k⟩
  exact ((SPsh.gmAdjunction S).hasLiftingProperty_iff _ p).1
    (hp _ (MorphismProperty.ofHoms.mk (i, k + 1)))

/-- Adjoining a disjoint basepoint, objectwise. -/
def SPsh.addBasepoint (S : Scheme.{u}) : SPsh S ⥤ MotSpaceFtOn S :=
  (Functor.whiskeringRight _ _ _).obj TauCeti.PointedSSet.addBasepoint

/-- `J₊`, for pointed motivic spaces: a pointed space has the right lifting property against
`J₊` exactly when its underlying space has it against `J` (`(-)₊ ⊣ forget`). -/
def motivicJPointed (S : Scheme.{u}) : MorphismProperty (MotSpaceFtOn S) :=
  .ofHoms fun i : SPsh.SmallGenIndex S × ℕ ↦ (SPsh.addBasepoint S).map (SPsh.genGm i.1 i.2).hom

/-! ### The small object argument -/

instance : IsLocallyPresentable.{u} SSet.{u} :=
  inferInstanceAs (IsLocallyPresentable.{u} (SimplexCategoryᵒᵖ ⥤ Type u))

/-- A small family of presentable objects is `κ`-presentable for one regular cardinal `κ`. -/
lemma exists_isCardinalPresentable_forall {C : Type*} [Category* C] {ι : Type u} (X : ι → C)
    [∀ i, IsPresentable.{u} (X i)] :
    ∃ (κ : Cardinal.{u}) (_ : Fact κ.IsRegular), ∀ i, IsCardinalPresentable (X i) κ := by
  choose κ' hκ' h using fun i ↦
    Functor.IsAccessible.exists_cardinal (F := coyoneda.obj (Opposite.op (X i)))
  obtain ⟨κ, hκ, hlt⟩ := HasCardinalLT.exists_regular_cardinal_forall.{u} fun i ↦ (κ' i).out
  have : Fact κ.IsRegular := ⟨hκ⟩
  refine ⟨κ, inferInstance, fun i ↦ ?_⟩
  have := hκ' i
  have : IsCardinalPresentable (X i) (κ' i) := h i
  exact isCardinalPresentable_of_le _ (le_of_lt (by simpa [HasCardinalLT] using hlt i))

/-- The small object argument applies to `J`: simplicial presheaves on an essentially small
category are locally presentable, so the domains of the maps of the small set `J` are
`κ`-presentable for one regular cardinal `κ`. -/
instance (S : Scheme.{u}) : (motivicJ S).HasSmallObjectArgument.{u} := by
  obtain ⟨κ, hκ, h⟩ := exists_isCardinalPresentable_forall
    fun i : SPsh.SmallGenIndex S × ℕ ↦ (SPsh.genGm i.1 i.2).left
  have : Nonempty κ.ord.ToType := by simpa using hκ.out.ne_zero
  have := WellFoundedLT.toOrderBot κ.ord.ToType
  exact ⟨κ, inferInstance, inferInstance,
    { isSmall := by rw [motivicJ]; infer_instance
      preservesColimit := fun {A B X Y} i hi f hf ↦ by
        obtain ⟨j⟩ := hi
        have := h j
        have := preservesColimitsOfShape_of_isCardinalPresentable_of_essentiallySmall
          (SPsh.genGm j.1 j.2).left κ κ.ord.ToType
        infer_instance }⟩

/-! ### Fibrant replacement -/

namespace SPsh

/-- A simplicial presheaf is motivically fibrant when `X ⟶ *` has the right lifting property
against `J`. -/
def IsMotivicFibrant (X : SPsh S) : Prop := (motivicJ S).rlp (terminal.from X)

/-- `X ↦ (X ⟶ *)`, as a functor to arrows. -/
def toTerminalArrow (S : Scheme.{u}) : SPsh S ⥤ Arrow (SPsh S) where
  obj X := Arrow.mk (terminal.from X)
  map f := Arrow.homMk f (𝟙 _)

/-- The functorial factorization of the small object argument for `J`. -/
def factorization (S : Scheme.{u}) :
    MorphismProperty.FunctorialFactorizationData (motivicJ S).rlp.llp (motivicJ S).rlp :=
  MorphismProperty.functorialFactorizationData _ _

/-- The motivic fibrant replacement functor: the small object argument for `J`, applied to
`X ⟶ *`. -/
def fibrantReplacement (S : Scheme.{u}) : SPsh S ⥤ SPsh S :=
  toTerminalArrow S ⋙ (factorization S).Z

/-- The map `X ⟶ R X` to the fibrant replacement, natural in `X`. -/
def toFibrantReplacement (S : Scheme.{u}) : 𝟭 (SPsh S) ⟶ fibrantReplacement S :=
  Functor.whiskerLeft (toTerminalArrow S) (factorization S).i

/-- The fibrant replacement is motivically fibrant. -/
theorem isMotivicFibrant_fibrantReplacement (X : SPsh S) :
    IsMotivicFibrant ((fibrantReplacement S).obj X) := by
  have h := (factorization S).hp ((toTerminalArrow S).obj X)
  have e : (factorization S).p.app ((toTerminalArrow S).obj X) =
      terminal.from ((fibrantReplacement S).obj X) := terminalIsTerminal.hom_ext _ _
  rwa [e] at h

/-- `X ⟶ R X` has the left lifting property against every map that has the right lifting
property against `J`: it is a retract of a transfinite composition of pushouts of coproducts of
maps in `J`, a trivial cofibration of the motivic model structure. -/
theorem toFibrantReplacement_mem (X : SPsh S) :
    (motivicJ S).rlp.llp ((toFibrantReplacement S).app X) :=
  (factorization S).hi ((toTerminalArrow S).obj X)

/-- A simplicial presheaf is motivically fibrant when its map to some terminal object has the
right lifting property against `J`. -/
lemma isMotivicFibrant_iff_of_isTerminal {X T : SPsh S} (f : X ⟶ T) (hT : IsTerminal T) :
    IsMotivicFibrant X ↔ (motivicJ S).rlp f :=
  (motivicJ S).rlp.arrow_mk_iso_iff
    (Arrow.isoMk (Iso.refl _) (terminalIsTerminal.uniqueUpToIso hT) (hT.hom_ext _ _))

/-- `Y(𝔾ₘ × -)` is motivically fibrant when `Y` is. -/
theorem IsMotivicFibrant.gmShift {Y : SPsh S} (hY : IsMotivicFibrant Y) :
    IsMotivicFibrant ((gmShift S).obj Y) :=
  (isMotivicFibrant_iff_of_isTerminal _
    (terminalIsTerminal.isTerminalObj (SPsh.gmShift S) _)).2 (rlp_gmShift hY)

/-! ### Fibrant presheaves are objectwise Kan complexes -/

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- The values of a motivically fibrant presheaf on the representatives are Kan complexes: a horn
in `X(U)` is a map from the free presheaf on the horn, by the adjunction of evaluation at `U`. -/
theorem IsMotivicFibrant.kanComplex_sk {X : SPsh S} (hX : IsMotivicFibrant X)
    (U : SmFtSite.Sk S) : SSet.KanComplex (X.obj (Opposite.op ((SmFtSite.sk S).obj U))) := by
  let c := Opposite.op ((SmFtSite.sk S).obj U)
  have hT : IsTerminal ((⊤_ SPsh S).obj c) :=
    terminalIsTerminal.isTerminalObj ((evaluation _ _).obj c) _
  refine (isFibrant_iff_of_isTerminal
    (((evaluation _ _).obj c).map (terminal.from X)) hT).2 ((fibration_iff _).2 ?_)
  intro A B j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  rw [← (evaluationAdjunctionRight SSet.{u} c).hasLiftingProperty_iff]
  exact hX _ (MorphismProperty.ofHoms.mk (SmallGenIndex.horn n i U, 0))

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- The values of a motivically fibrant presheaf are Kan complexes. -/
theorem IsMotivicFibrant.kanComplex {X : SPsh S} (hX : IsMotivicFibrant X) (U : SmFtSite S) :
    SSet.KanComplex (X.obj (Opposite.op U)) := by
  have h := hX.kanComplex_sk ((equivSmallModel (SmFtSite S)).functor.obj U)
  let e : X.obj (Opposite.op ((SmFtSite.sk S).obj ((equivSmallModel (SmFtSite S)).functor.obj U))) ≅
      X.obj (Opposite.op U) := X.mapIso ((equivSmallModel (SmFtSite S)).unitIso.app U).op
  exact (HomotopicalAlgebra.fibration_iff _).2
    (((HomotopicalAlgebra.fibrations SSet.{u}).arrow_mk_iso_iff
      (Arrow.isoMk e (Iso.refl _) (terminalIsTerminal.hom_ext _ _))).1
      ((HomotopicalAlgebra.fibration_iff _).1 h))

instance (X : SPsh S) (U : SmFtSite S) :
    SSet.KanComplex (((fibrantReplacement S).obj X).obj (Opposite.op U)) :=
  (isMotivicFibrant_fibrantReplacement X).kanComplex U

end SPsh

end AtlasOfSpheres
