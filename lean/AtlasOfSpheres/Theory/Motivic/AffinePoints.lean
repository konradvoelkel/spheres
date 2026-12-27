import AtlasOfSpheres.Theory.Motivic.MotivicGm
import AtlasOfSpheres.Theory.Motivic.MotivicHomotopySet

/-!
# Maps of the smooth site by coordinates

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Morphisms $`U \to X` of the site of smooth `S`-schemes of finite type, written by functions on `U`,
for the targets that the proof of the Steinberg relation needs (`SteinbergRelation.lean`):

* `away X f`, the open of `X` where the function `f` is invertible: a map to it is a map to `X`
  that makes `f` invertible (`awayLift`, `away_ext`);
* `awaySquare X f g`, the distinguished square of two such opens that cover `X`, and its
  intersection `inter` (`exists_inter`);
* `aff S n`, the affine space, and `U.affineLine` (`affPt`, `aff_ext`, `lineSec`);
* `gmTwo S` $`= \mathbb{G}_m \times \mathbb{G}_m` (`gmPt`, `gmTwo_ext`).

So identities of maps are checked on coordinates, in commutative rings, over every base.

## Generality

The opens are for any base; `aff` and `gmTwo` need a quasi-compact and separated base, because then
the base and the affine spaces over it are objects of the site.

## References

None was read for this file.
-/

universe u
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace AtlasOfSpheres.Steinberg
variable {S : Scheme.{u}}

/-- Functions on an object of the site. -/
abbrev Fun (U : SmFtSite S) : Type u := Γ(U.scheme, ⊤)

/-- Pullback of functions along a map of the site. -/
def pull {U V : SmFtSite S} (g : U ⟶ V) : Fun V →+* Fun U := g.hom.left.appTop.hom

/-- Pullback of functions along a composite. -/
lemma pull_comp {U V W : SmFtSite S} (g : U ⟶ V) (h : V ⟶ W) (f : Fun W) :
    pull (g ≫ h) f = pull g (pull h f) := by
  change (g.hom.left ≫ h.hom.left).appTop.hom f = _
  rw [Scheme.Hom.comp_appTop]; rfl

/-- Pullback of functions along the identity. -/
lemma pull_id {U : SmFtSite S} (f : Fun U) : pull (𝟙 U) f = f := by
  change (𝟙 U.scheme : U.scheme ⟶ _).appTop.hom f = _
  rw [Scheme.Hom.id_appTop]; rfl

/-! ## The open where a function is invertible -/

/-- The open subscheme of `X` where the function `f` is invertible. -/
def away (X : SmFtSite S) (f : Fun X) : SmFtSite S :=
  haveI : CompactSpace (X.scheme.basicOpen f) :=
    isCompact_iff_compactSpace.mp (isCompact_basicOpen _ isCompact_univ f)
  haveI : (X.scheme.basicOpen f : Scheme).IsSeparated := .of_hom (X.scheme.basicOpen f).ι
  SmFtSite.mk' ((X.scheme.basicOpen f).ι ≫ X.str)

/-- The inclusion of the open where `f` is invertible. -/
def awayι (X : SmFtSite S) (f : Fun X) : away X f ⟶ X :=
  SmFtSite.homMk (X.scheme.basicOpen f).ι rfl

/-- The inclusion of the open where `f` is invertible is an open immersion. -/
instance (X : SmFtSite S) (f : Fun X) : IsOpenImmersion (awayι X f).hom.left :=
  inferInstanceAs (IsOpenImmersion (X.scheme.basicOpen f).ι)

/-- The image of `awayι X f` is the basic open of `f`. -/
lemma range_awayι (X : SmFtSite S) (f : Fun X) :
    Set.range (awayι X f).hom.left = (X.scheme.basicOpen f : Set X.scheme) :=
  Scheme.Opens.range_ι _

/-- The pullback of `f` along `g` is a unit if and only if `g` lands in the open where `f` is
invertible. -/
lemma isUnit_pull_iff {U X : SmFtSite S} (g : U ⟶ X) (f : Fun X) :
    IsUnit (pull g f) ↔ Set.range g.hom.left ⊆ (X.scheme.basicOpen f : Set X.scheme) := by
  have h : g.hom.left ⁻¹ᵁ (X.scheme.basicOpen f) = U.scheme.basicOpen (pull g f) :=
    Scheme.preimage_basicOpen_top _ _
  constructor
  · intro hu
    rw [Scheme.basicOpen_of_isUnit _ hu] at h
    rintro _ ⟨u, rfl⟩
    exact (h ▸ (trivial : u ∈ (⊤ : U.scheme.Opens)) : u ∈ g.hom.left ⁻¹ᵁ (X.scheme.basicOpen f))
  · intro hr
    have h' : U.scheme.basicOpen (pull g f) = ⊤ := by
      rw [← h]; exact top_le_iff.1 fun u _ ↦ hr ⟨u, rfl⟩
    refine RingedSpace.isUnit_of_isUnit_germ U.scheme.toRingedSpace _ _ fun x hx ↦ ?_
    exact (Scheme.mem_basicOpen U.scheme (pull g f) x hx).1 (h'.symm ▸ hx)

/-- A map to `X` along which `f` becomes a unit, as a map to `away X f`. -/
def awayLift {U X : SmFtSite S} (g : U ⟶ X) (f : Fun X) (h : IsUnit (pull g f)) : U ⟶ away X f :=
  SmFtSite.homMk (IsOpenImmersion.lift (awayι X f).hom.left g.hom.left
    (by rw [range_awayι]; exact (isUnit_pull_iff g f).1 h))
    ((IsOpenImmersion.lift_fac_assoc _ _ _ _).trans (MorphismProperty.Over.w g.hom))

/-- `awayLift g f h`, followed by the inclusion, is `g`. -/
@[reassoc (attr := simp)]
lemma awayLift_ι {U X : SmFtSite S} (g : U ⟶ X) (f : Fun X) (h : IsUnit (pull g f)) :
    awayLift g f h ≫ awayι X f = g :=
  SmFtSite.hom_ext (IsOpenImmersion.lift_fac _ _ _)

/-- Two maps to `away X f` are equal if they are equal as maps to `X`. -/
lemma away_ext {U X : SmFtSite S} {f : Fun X} {g g' : U ⟶ away X f}
    (h : g ≫ awayι X f = g' ≫ awayι X f) : g = g' :=
  SmFtSite.hom_ext ((cancel_mono (awayι X f).hom.left).1 (congrArg (fun t ↦ t.hom.left) h))

/-- On `away X f` the function `f` is a unit. -/
lemma isUnit_pull_awayι (X : SmFtSite S) (f : Fun X) : IsUnit (pull (awayι X f) f) :=
  (isUnit_pull_iff _ _).2 (range_awayι X f).subset

/-- Two functions that generate the unit ideal have basic opens that cover. -/
lemma sup_basicOpen {X : Scheme.{u}} {f g : Γ(X, ⊤)} (h : ∃ a b, a * f + b * g = 1) :
    X.basicOpen f ⊔ X.basicOpen g = ⊤ := by
  obtain ⟨a, b, h⟩ := h
  refine top_le_iff.1 ?_
  calc ⊤ = X.basicOpen (a * f + b * g) := by rw [h, Scheme.basicOpen_of_isUnit _ isUnit_one]
    _ ≤ X.basicOpen (a * f) ⊔ X.basicOpen (b * g) := Scheme.basicOpen_add_le _ _ _
    _ ≤ _ := by
      rw [Scheme.basicOpen_mul, Scheme.basicOpen_mul]
      exact sup_le_sup inf_le_right inf_le_right

open TauCeti.AlgebraicGeometry.Scheme in

/-- The distinguished square of the opens where `f` and where `g` is invertible, for two functions
that generate the unit ideal. -/
def awaySquare (X : SmFtSite S) (f g : Fun X) (h : ∃ a b, a * f + b * g = 1) :
    SmFtSite.DistSquare S :=
  let Q := ElementaryDistinguishedSquare.ofZariski (X.scheme.basicOpen f) (X.scheme.basicOpen g)
    (sup_basicOpen h)
  haveI : CompactSpace Q.U := inferInstanceAs (CompactSpace (away X f).scheme)
  haveI : CompactSpace Q.V := inferInstanceAs (CompactSpace (away X g).scheme)
  haveI : Q.V.IsSeparated := inferInstanceAs ((away X g).scheme.IsSeparated)
  haveI : Q.U.IsSeparated := inferInstanceAs ((away X f).scheme.IsSeparated)
  haveI : QuasiCompact Q.j := quasiCompact_of_compactSpace _
  haveI : CompactSpace (Limits.pullback (C := Scheme.{u}) Q.j Q.p) :=
    QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.snd (C := Scheme.{u}) Q.j Q.p)
  { X := X, Q := Q }

/-- The map to the intersection `D.W` of a distinguished square from maps to `D.U` and `D.V` that
agree in `D.X`. -/
def interLift (D : SmFtSite.DistSquare S) {U : SmFtSite S} (a : U ⟶ D.U) (b : U ⟶ D.V)
    (h : a ≫ D.j = b ≫ D.p) : U ⟶ D.W :=
  SmFtSite.homMk (pullback.lift a.hom.left b.hom.left (congrArg (fun t ↦ t.hom.left) h))
    ((pullback.lift_snd_assoc _ _ _ _).trans (MorphismProperty.Over.w b.hom))

/-- `interLift D a b h`, followed by the map to `D.U`, is `a`. -/
@[reassoc (attr := simp)]
lemma interLift_wu (D : SmFtSite.DistSquare S) {U : SmFtSite S} (a : U ⟶ D.U) (b : U ⟶ D.V)
    (h : a ≫ D.j = b ≫ D.p) : interLift D a b h ≫ D.wu = a :=
  SmFtSite.hom_ext (pullback.lift_fst _ _ _)

/-- `interLift D a b h`, followed by the map to `D.V`, is `b`. -/
@[reassoc (attr := simp)]
lemma interLift_wv (D : SmFtSite.DistSquare S) {U : SmFtSite S} (a : U ⟶ D.U) (b : U ⟶ D.V)
    (h : a ≫ D.j = b ≫ D.p) : interLift D a b h ≫ D.wv = b :=
  SmFtSite.hom_ext (pullback.lift_snd _ _ _)

/-- The intersection of the opens where `f` and where `g` is invertible, as the corner of
`awaySquare`. -/
def inter (X : SmFtSite S) (f g : Fun X) (h : ∃ a b, a * f + b * g = 1) : SmFtSite S :=
  (awaySquare X f g h).W

section inter
variable {X : SmFtSite S} {f g : Fun X} (h : ∃ a b, a * f + b * g = 1)

/-- The inclusion of the intersection in the first open. -/
def inter₁ : inter X f g h ⟶ away X f := (awaySquare X f g h).wu

/-- The inclusion of the intersection in the second open. -/
def inter₂ : inter X f g h ⟶ away X g := (awaySquare X f g h).wv

/-- The two inclusions of the intersection agree in `X`. -/
lemma inter_comm : inter₁ h ≫ awayι X f = inter₂ h ≫ awayι X g := (awaySquare X f g h).comm

/-- Maps to the two opens that agree in `X` come from a map to the intersection. -/
lemma exists_inter {U : SmFtSite S} (a : U ⟶ away X f) (b : U ⟶ away X g)
    (hab : a ≫ awayι X f = b ≫ awayι X g) :
    ∃ c : U ⟶ inter X f g h, c ≫ inter₁ h = a ∧ c ≫ inter₂ h = b :=
  ⟨interLift (awaySquare X f g h) a b hab, interLift_wu _ _ _ _, interLift_wv _ _ _ _⟩

end inter

/-! ## Points of affine spaces -/

variable (S) in
/-- The affine space $`\mathbb{A}^n_S`, for a finite type `n` of coordinates, as an object of the
site. -/
def aff (n : Type u) [Finite n] [CompactSpace S] [S.IsSeparated] : SmFtSite S :=
  haveI : CompactSpace 𝔸(n; S) := QuasiCompact.compactSpace_of_compactSpace (𝔸(n; S) ↘ S)
  haveI : 𝔸(n; S).IsSeparated := .of_hom (𝔸(n; S) ↘ S)
  SmFtSite.mk' (𝔸(n; S) ↘ S)

section aff
variable {n : Type u} [Finite n] [CompactSpace S] [S.IsSeparated]

/-- The coordinate `i` of the affine space. -/
def crd (i : n) : Fun (aff S n) := AffineSpace.coord S i

/-- The point of the affine space with the coordinates `v`. -/
def affPt {U : SmFtSite S} (v : n → Fun U) : U ⟶ aff S n :=
  SmFtSite.homMk (AffineSpace.homOfVector U.str v) (AffineSpace.homOfVector_over _ _)

/-- The coordinate `i` of the point `affPt v` is `v i`. -/
@[simp]
lemma pull_affPt {U : SmFtSite S} (v : n → Fun U) (i : n) : pull (affPt v) (crd i) = v i :=
  AffineSpace.homOfVector_appTop_coord _ _ _

/-- Two maps to the affine space are equal if they have the same coordinates. -/
lemma aff_ext {U : SmFtSite S} {g g' : U ⟶ aff S n} (h : ∀ i, pull g (crd i) = pull g' (crd i)) :
    g = g' :=
  SmFtSite.hom_ext (AffineSpace.hom_ext
    ((MorphismProperty.Over.w g.hom).trans (MorphismProperty.Over.w g'.hom).symm) h)

end aff

/-! ## The affine line over an object: the coordinate and the sections -/

/-- The coordinate of the affine line over `U`. -/
def lineCrd (U : SmFtSite S) : Fun U.affineLine := AffineSpace.coord U.scheme PUnit.unit

/-- The section $`U \to U \times \mathbb{A}^1` with the coordinate `a`. -/
def lineSec {U : SmFtSite S} (a : Fun U) : U ⟶ U.affineLine :=
  SmFtSite.homMk (AffineSpace.homOfVector (𝟙 _) fun _ ↦ a)
    ((AffineSpace.homOfVector_over_assoc _ _ _).trans (Category.id_comp _))

/-- `lineSec a` is a section of the projection. -/
@[reassoc (attr := simp)]
lemma lineSec_π {U : SmFtSite S} (a : Fun U) : lineSec a ≫ U.affineLineπ = 𝟙 U :=
  SmFtSite.hom_ext (AffineSpace.homOfVector_over _ _)

/-- The coordinate of the section `lineSec a` is `a`. -/
@[simp]
lemma pull_lineSec {U : SmFtSite S} (a : Fun U) : pull (lineSec a) (lineCrd U) = a :=
  AffineSpace.homOfVector_appTop_coord _ _ _

/-- A function on `U`, pulled back to the affine line and restricted to a section, is itself. -/
@[simp]
lemma pull_lineSec_π {U : SmFtSite S} (a f : Fun U) :
    pull (lineSec a) (pull U.affineLineπ f) = f := by
  rw [← pull_comp, lineSec_π, pull_id]

/-! ## Points of `𝔾ₘ × 𝔾ₘ` -/

section Gm
variable [CompactSpace S] [S.IsSeparated]

variable (S) in
/-- The base scheme, as an object of the site. -/
def base : SmFtSite S := SmFtSite.mk' (𝟙 S)

variable (S) in
/-- $`\mathbb{G}_m \times \mathbb{G}_m` over the base. -/
def gmTwo : SmFtSite S := (base S).gmProdObj.gmProdObj

variable (S) in
/-- The first coordinate of $`\mathbb{G}_m \times \mathbb{G}_m`, a unit. -/
def coordFst : Γ((gmTwo S).scheme, ⊤)ˣ := gmTautUnit (base S).gmProdObj.str

variable (S) in
/-- The second coordinate of $`\mathbb{G}_m \times \mathbb{G}_m`, a unit. -/
def coordSnd : Γ((gmTwo S).scheme, ⊤)ˣ :=
  unitsMap (pullback.snd (gmScheme S).hom (base S).gmProdObj.str) (gmTautUnit (base S).str)

/-- The map to $`\mathbb{G}_m \times V` with the unit `a` and the map `g` as its components. -/
def gmLift {U V : SmFtSite S} (a : (Fun U)ˣ) (g : U ⟶ V) : U ⟶ V.gmProdObj :=
  SmFtSite.homMk (pullback.lift ((gmPointsEquiv U).symm a).left g.hom.left
    ((MorphismProperty.Over.w ((gmPointsEquiv U).symm a)).trans
      (MorphismProperty.Over.w g.hom).symm))
    ((pullback.lift_snd_assoc _ _ _ _).trans (MorphismProperty.Over.w g.hom))

variable (S) in
/-- The structure map, as a map of the site to the base. -/
def toBase (U : SmFtSite S) : U ⟶ base S := SmFtSite.homMk U.str (Category.comp_id _)

/-- The point $`(a, b)` of $`\mathbb{G}_m \times \mathbb{G}_m`. -/
def gmPt {U : SmFtSite S} (a b : (Fun U)ˣ) : U ⟶ gmTwo S := gmLift a (gmLift b (toBase S U))

omit [CompactSpace S] [S.IsSeparated] in
/-- Two maps to $`\mathbb{G}_m \times X` are equal if they have the same unit and the same component
in `X`. -/
lemma gmProd_ext {T X : Scheme.{u}} {f : X ⟶ S} {g g' : T ⟶ pullback (gmScheme S).hom f}
    (h : unitsMap g (gmTautUnit f) = unitsMap g' (gmTautUnit f))
    (h' : g ≫ pullback.snd _ _ = g' ≫ pullback.snd _ _) : g = g' := by
  refine pullback.hom_ext (gmPoint_ext ?_ ?_) h'
  · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% h']
  · rw [gmTautUnit, ← unitsMap_comp, ← unitsMap_comp] at h
    exact h

omit [CompactSpace S] [S.IsSeparated] in
/-- The unit of `gmLift a g` is `a`. -/
lemma unitsMap_gmLift {U V : SmFtSite S} (a : (Fun U)ˣ) (g : U ⟶ V) :
    unitsMap (gmLift a g).hom.left (gmTautUnit V.str) = a := by
  refine (unitsMap_comp (gmLift a g).hom.left (pullback.fst (gmScheme S).hom V.str)
    (gmFunOn S)).symm.trans ?_
  refine (congrArg (fun t ↦ unitsMap t (gmFunOn S)) (pullback.lift_fst _ _ _)).trans ?_
  exact (gmPointsEquiv U).apply_symm_apply a

/-- The first coordinate of the point `gmPt a b` is `a`. -/
lemma fst_gmPt {U : SmFtSite S} (a b : (Fun U)ˣ) :
    unitsMap (gmPt a b).hom.left (coordFst S) = a := unitsMap_gmLift _ _

/-- The second coordinate of a map to $`\mathbb{G}_m \times \mathbb{G}_m` is the unit of its second
component. -/
lemma unitsMap_coordSnd {U : SmFtSite S} (g : U ⟶ gmTwo S) :
    unitsMap g.hom.left (coordSnd S) =
      unitsMap (Y := pullback (gmScheme S).hom (base S).str)
        (g.hom.left ≫ pullback.snd (gmScheme S).hom (base S).gmProdObj.str)
        (gmTautUnit (base S).str) :=
  (unitsMap_comp _ _ _).symm

/-- The second coordinate of the point `gmPt a b` is `b`. -/
lemma snd_gmPt {U : SmFtSite S} (a b : (Fun U)ˣ) :
    unitsMap (gmPt a b).hom.left (coordSnd S) = b := by
  refine (unitsMap_coordSnd _).trans ?_
  refine (congrArg (fun t ↦ unitsMap t (gmTautUnit (base S).str))
    (pullback.lift_snd _ _ _)).trans ?_
  exact unitsMap_gmLift _ _

/-- Two maps to $`\mathbb{G}_m \times \mathbb{G}_m` are equal if they have the same coordinates. -/
lemma gmTwo_ext {U : SmFtSite S} {g g' : U ⟶ gmTwo S}
    (h : unitsMap g.hom.left (coordFst S) = unitsMap g'.hom.left (coordFst S))
    (h' : unitsMap g.hom.left (coordSnd S) = unitsMap g'.hom.left (coordSnd S)) : g = g' := by
  rw [unitsMap_coordSnd, unitsMap_coordSnd] at h'
  have w (g : U ⟶ gmTwo S) : (g.hom.left ≫ pullback.snd (gmScheme S).hom (base S).gmProdObj.str) ≫
      pullback.snd (gmScheme S).hom (base S).str = U.str := by
    refine Eq.trans ?_ (MorphismProperty.Over.w g.hom)
    refine (Category.assoc _ _ _).trans (congrArg (g.hom.left ≫ ·) ?_)
    exact congrArg (pullback.snd (gmScheme S).hom (base S).gmProdObj.str ≫ ·)
      (Category.comp_id _).symm
  exact SmFtSite.hom_ext (gmProd_ext h (gmProd_ext h' ((w g).trans (w g').symm)))

/-- The point `gmPt a b`, restricted along `r`, is the point with the restricted coordinates. -/
lemma comp_gmPt {U V : SmFtSite S} (r : U ⟶ V) (a b : (Fun V)ˣ) (a' b' : (Fun U)ˣ)
    (ha : pull r a = a') (hb : pull r b = b') : r ≫ gmPt a b = gmPt a' b' := by
  refine gmTwo_ext ?_ ?_
  · refine (unitsMap_comp r.hom.left (gmPt a b).hom.left (coordFst S)).trans ?_
    rw [fst_gmPt, fst_gmPt]
    exact Units.ext ha
  · refine (unitsMap_comp r.hom.left (gmPt a b).hom.left (coordSnd S)).trans ?_
    rw [snd_gmPt, snd_gmPt]
    exact Units.ext hb

end Gm

end AtlasOfSpheres.Steinberg
