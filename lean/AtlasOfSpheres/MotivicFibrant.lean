import AtlasOfSpheres.MotivicSpace
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.CategoryTheory.Monoidal.PushoutProduct
import TauCeti.AlgebraicGeometry.Sites.Nisnevich.DistinguishedSquare
import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.AddBasepoint

/-!
# The maps whose injective objects are the motivically fibrant spaces

Hand-written, not generated; mathlib and TauCeti only, no `sorry`, no axioms beyond the standard
three.

The third step towards a real `π_{a,b}`: the set `J` (`motivicJ`, pointed `motivicJPointed`) for
the small object argument. Unpointed simplicial presheaves on the essentially small site of smooth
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

`J` consists of the horn inclusions `Λ[n+1, i] ⊗ y U ⟶ Δ[n+1] ⊗ y U` and, for each localizing
map `s`, the pushout products of the mapping cylinder inclusion of `s` with `∂Δ[n] ⟶ Δ[n]`
(Hirschhorn, Model Categories and Their Localizations, 4.2.1). Its injective objects are the
projectively fibrant presheaves that are local for the localizing maps (Hirschhorn 4.2.4), which
are the fibrant objects of the localization (3.4.1). That the motivic model structure is this
localization is the literature's theorem, not formalized here; nor is the model structure itself.
-/

universe u
open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-- Simplicial presheaves on smooth `S`-schemes of finite type (unpointed). -/
abbrev SPsh (S : Scheme.{u}) : Type (u + 1) := (SmFtSite S)ᵒᵖ ⥤ SSet.{u}

/-! ### Objects and morphisms of the site -/

instance (X : SmFtSite S) : Smooth X.obj.hom := X.obj.prop
instance (X : SmFtSite S) : CompactSpace X.obj.left := X.property

/-- A smooth `S`-scheme with quasi-compact total space, as an object of the site. -/
def SmFtSite.mk' {S X : Scheme.{u}} (f : X ⟶ S) [Smooth f] [CompactSpace X] : SmFtSite S :=
  ⟨MorphismProperty.Over.mk ⊤ f ‹_›, ‹_›⟩

/-- A morphism of the site from a morphism of schemes over `S`. -/
def SmFtSite.homMk {S : Scheme.{u}} {U V : SmFtSite S} (g : U.obj.left ⟶ V.obj.left)
    (w : g ≫ V.obj.hom = U.obj.hom := by cat_disch) : U ⟶ V :=
  ObjectProperty.homMk (MorphismProperty.Over.homMk g w)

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
base, where every open of a scheme of finite type is of finite type). -/
structure SmFtSite.DistSquare (S : Scheme.{u}) where
  /-- The scheme that is covered. -/
  X : SmFtSite S
  /-- The square. -/
  Q : ElementaryDistinguishedSquare X.obj.left
  [compactSpace_U : CompactSpace Q.U]
  [compactSpace_V : CompactSpace Q.V]
  [compactSpace_W : CompactSpace (Limits.pullback (C := Scheme.{u}) Q.j Q.p)]

namespace SmFtSite.DistSquare

attribute [instance] compactSpace_U compactSpace_V compactSpace_W

variable (D : SmFtSite.DistSquare S)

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

/-- The index of the generating trivial cofibrations: horns `Λ[n+1, i] ⊗ y U ⟶ Δ[n+1] ⊗ y U`
(objectwise weak equivalences, the projective model structure), and for every localizing map `s`
and `n` the pushout product of the mapping cylinder inclusion of `s` with `∂Δ[n] ⟶ Δ[n]`
(Hirschhorn's horns on `s`, Model Categories and Their Localizations, 4.2.1). -/
inductive GenIndex (S : Scheme.{u}) : Type (u + 1)
  | horn (n : ℕ) (i : Fin (n + 2)) (U : SmFtSite S)
  | localizing (s : LocalizingIndex S) (n : ℕ)

open MonoidalCategory.Arrow in
/-- The generating trivial cofibration of an index. -/
def gen : GenIndex S → Arrow (SPsh S)
  | .horn n i U => Arrow.mk ((const S).map (SSet.horn (n + 1) i).ι ▷ (rep S).obj U)
  | .localizing s n =>
      (pushoutProduct.obj (Arrow.mk (mapCylι (localizing s).hom))).obj
        (Arrow.mk ((const S).map (SSet.boundary n).ι))

end SPsh

/-- The set `J` whose injective objects are the motivically fibrant simplicial presheaves on
smooth `S`-schemes of finite type: projectively fibrant (the horns) and local with respect to the
localizing maps (Hirschhorn's horns on them, 4.2.4 with 3.4.1). Every map in `J` is a trivial
cofibration of the motivic model structure, so the small object argument for `J` is a fibrant
replacement. `J` is not claimed to generate the trivial cofibrations of that model structure. -/
def motivicJ (S : Scheme.{u}) : MorphismProperty (SPsh S) :=
  .ofHoms fun i : SPsh.GenIndex S ↦ (SPsh.gen i).hom

/-- Adjoining a disjoint basepoint, objectwise. -/
def SPsh.addBasepoint (S : Scheme.{u}) : SPsh S ⥤ MotSpaceFtOn S :=
  (Functor.whiskeringRight _ _ _).obj TauCeti.PointedSSet.addBasepoint

/-- `J₊`, for pointed motivic spaces: a pointed space has the right lifting property against
`J₊` exactly when its underlying space has it against `J` (`(-)₊ ⊣ forget`). -/
def motivicJPointed (S : Scheme.{u}) : MorphismProperty (MotSpaceFtOn S) :=
  .ofHoms fun i : SPsh.GenIndex S ↦ (SPsh.addBasepoint S).map (SPsh.gen i).hom


end AtlasOfSpheres
