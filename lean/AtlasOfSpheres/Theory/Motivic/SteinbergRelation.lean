import AtlasOfSpheres.Theory.Motivic.AffinePoints
import AtlasOfSpheres.Theory.Motivic.MotivicHomotopySet

/-!
# The Steinberg relation from gluing and invariance under the affine line

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `G` be a presheaf of groups and `P` a presheaf of sets on the smooth `S`-schemes of finite type.
From two properties of `G` and `P` the file proves (`steinbergRelation`): *a class
$`\alpha \in G(\mathbb{G}_m \times \mathbb{G}_m)` that is trivial on both axes is trivial at each
point $`(a, b)` with $`a + b = 1`* (`SteinbergRelation`). The properties are

* `MayerVietoris G P`: for two opens that cover, classes that agree on the intersection glue, and
  there is a natural boundary from `G` of the intersection to `P`, trivial on classes from the first
  open, such that a class with trivial boundary is a product of classes on the two opens;
* `LineInvariant G P`: every class over $`U \times \mathbb{A}^1` comes from `U`.

`MotivicSteinberg.lean` proves both for $`G = \pi_{n+1}(Z(-))` and $`P = \pi_n(Z(-))`, for every
motivically fibrant space `Z` (with $`Z(U)` replaced by the isomorphic `Map(y U, Z)`), so there the
relation has no hypotheses left.

## The argument

Let `V` (`vee`) be the open $`1 + xz \neq 0` of the plane, with $`y = 1 + xz`. Its part with
$`x \neq 0` is $`\mathbb{G}_m \times \mathbb{G}_m`, by $`(x, y)`. The class $`\alpha` extends to `V`
(`exists_extension`): the obstruction is a boundary over the plane, which vanishes because it
vanishes where $`x \neq 0`. By symmetry $`\alpha` also extends to the like open for the exchanged
coordinates. The curve $`(a, 1 - a)` continues over $`a = 0` in the first and over $`a = 1` in the
second. The two restrictions glue to a class on the affine line, which is constant, and its value
at $`a = 0` is $`\alpha(1, 1) = 1`.

Milnor–Witt K-theory, where the relation is part of the definition, does not occur.

## Generality

Every quasi-compact and separated base scheme: then the base is an object of the site.

## References

* M. Hoyois, _The Steinberg relation_ (2018), for the theorem and the idea of the proof.
* P. Hu, I. Kriz, _The Steinberg relation in A¹-stable homotopy_, IMRN 2001, 907–912.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

noncomputable section

namespace AtlasOfSpheres.Steinberg

variable {S : Scheme.{u}}

/-! ## The two hypotheses -/

/-- *Mayer–Vietoris* for a presheaf of groups `G` and a presheaf of sets `P`, on the distinguished
squares of two open subschemes: a natural boundary `d` from `G` of the intersection to `P` of the
whole, exact as far as the argument needs it, and gluing. For $`G = \pi_{n+1}` and $`P = \pi_n` of
the maps from representables to a fibrant space it is `SPsh.mayerVietoris`. -/
structure MayerVietoris (G : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) (P : (SmFtSite S)ᵒᵖ ⥤ Type u) where
  /-- The boundary, from the intersection to the whole. -/
  d (D : SmFtSite.DistSquare S) [IsOpenImmersion D.p.hom.left] : G.obj (op D.W) → P.obj (op D.X)
  /-- The boundary is natural in the square. -/
  d_natural {D D' : SmFtSite.DistSquare S} [IsOpenImmersion D.p.hom.left]
    [IsOpenImmersion D'.p.hom.left] (fX : D.X ⟶ D'.X) (fU : D.U ⟶ D'.U) (fV : D.V ⟶ D'.V)
    (fW : D.W ⟶ D'.W) (hU : fU ≫ D'.j = D.j ≫ fX) (hV : fV ≫ D'.p = D.p ≫ fX)
    (hWU : fW ≫ D'.wu = D.wu ≫ fU) (hWV : fW ≫ D'.wv = D.wv ≫ fV) (w) :
    d D (G.map fW.op w) = P.map fX.op (d D' w)
  /-- The boundary is trivial on classes that extend to the first open. -/
  d_left (D : SmFtSite.DistSquare S) [IsOpenImmersion D.p.hom.left] (u) :
    d D (G.map D.wu.op u) = d D 1
  /-- A class with trivial boundary is a product of classes on the two opens. -/
  exists_mul_of_d_eq (D : SmFtSite.DistSquare S) [IsOpenImmersion D.p.hom.left] (w)
    (hw : d D w = d D 1) : ∃ u v, w = G.map D.wu.op u * G.map D.wv.op v
  /-- Classes on the two opens that agree on the intersection glue. -/
  glue (D : SmFtSite.DistSquare S) [IsOpenImmersion D.p.hom.left] (u v)
    (h : G.map D.wu.op u = G.map D.wv.op v) :
    ∃ x, G.map D.j.op x = u ∧ G.map D.p.op x = v

/-- In the square of two basic opens both maps are open immersions. -/
instance isOpenImmersion_awaySquare_p (X : SmFtSite S) (f g : Fun X)
    (h : ∃ a b, a * f + b * g = 1) : IsOpenImmersion (awaySquare X f g h).p.hom.left :=
  inferInstanceAs (IsOpenImmersion (X.scheme.basicOpen g).ι)

/-- *Invariance under the affine line*, the half that the argument needs: every class over
$`U \times \mathbb{A}^1` comes from `U`. -/
structure LineInvariant (G : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) (P : (SmFtSite S)ᵒᵖ ⥤ Type u) :
    Prop where
  /-- Every class of `G` over the affine line of `U` comes from `U`. -/
  group (U : SmFtSite S) : Function.Surjective (G.map U.affineLineπ.op)
  /-- Every class of `P` over the affine line of `U` comes from `U`. -/
  set (U : SmFtSite S) : Function.Surjective (P.map U.affineLineπ.op)

variable {G : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}} {P : (SmFtSite S)ᵒᵖ ⥤ Type u}

/-- Restriction of a class of `G` along a composite. -/
lemma map_map {U V W : SmFtSite S} (g : U ⟶ V) (h : V ⟶ W) (x : G.obj (op W)) :
    G.map g.op (G.map h.op x) = G.map (g ≫ h).op x := by
  rw [op_comp, G.map_comp]; rfl

/-- Restriction of a class of `G` along the identity. -/
lemma map_id' {U : SmFtSite S} (x : G.obj (op U)) : G.map (𝟙 U).op x = x := by
  rw [op_id, G.map_id]; rfl

/-- Restriction of a class of `P` along a composite. -/
lemma set_map_map {U V W : SmFtSite S} (g : U ⟶ V) (h : V ⟶ W) (x : P.obj (op W)) :
    P.map g.op (P.map h.op x) = P.map (g ≫ h).op x := by
  rw [op_comp, P.map_comp]; rfl

/-- Restriction of a class of `P` along the identity. -/
lemma set_map_id {U : SmFtSite S} (x : P.obj (op U)) : P.map (𝟙 U).op x = x := by
  rw [op_id, P.map_id]; rfl

/-- A class of `G` has the same value at two points of a line. -/
lemma LineInvariant.eval_eq (hL : LineInvariant G P) {U X : SmFtSite S} (H : U.affineLine ⟶ X)
    (a b : Fun U) (x : G.obj (op X)) :
    G.map (lineSec a ≫ H).op x = G.map (lineSec b ≫ H).op x := by
  obtain ⟨y, hy⟩ := hL.group U (G.map H.op x)
  rw [← map_map, ← map_map, ← hy, map_map, map_map, lineSec_π, lineSec_π]

/-- A class of `P` has the same value at two points of a line. -/
lemma LineInvariant.set_eval_eq (hL : LineInvariant G P) {U X : SmFtSite S} (H : U.affineLine ⟶ X)
    (a b : Fun U) (x : P.obj (op X)) :
    P.map (lineSec a ≫ H).op x = P.map (lineSec b ≫ H).op x := by
  obtain ⟨y, hy⟩ := hL.set U (P.map H.op x)
  rw [← set_map_map, ← set_map_map, ← hy, set_map_map, set_map_map, lineSec_π, lineSec_π]

/-- Classes on two basic opens that cover and that agree at the points of both glue. -/
lemma MayerVietoris.exists_glue (hM : MayerVietoris G P) (X : SmFtSite S) (f g : Fun X)
    (h : ∃ a b, a * f + b * g = 1) (u : G.obj (op (away X f))) (v : G.obj (op (away X g)))
    (huv : ∀ (U : SmFtSite S) (a : U ⟶ away X f) (b : U ⟶ away X g),
      a ≫ awayι X f = b ≫ awayι X g → G.map a.op u = G.map b.op v) :
    ∃ x : G.obj (op X), G.map (awayι X f).op x = u ∧ G.map (awayι X g).op x = v :=
  hM.glue (awaySquare X f g h) u v (huv _ _ _ (awaySquare X f g h).comm)

/-- The boundary is natural for maps of squares of basic opens. -/
lemma MayerVietoris.d_away (hM : MayerVietoris G P) {X X' : SmFtSite S} {f g : Fun X}
    {f' g' : Fun X'} (h : ∃ a b, a * f + b * g = 1) (h' : ∃ a b, a * f' + b * g' = 1)
    (r : X ⟶ X') (rf : away X f ⟶ away X' f') (rg : away X g ⟶ away X' g')
    (rw' : inter X f g h ⟶ inter X' f' g' h') (hf : rf ≫ awayι X' f' = awayι X f ≫ r)
    (hg : rg ≫ awayι X' g' = awayι X g ≫ r) (h₁ : rw' ≫ inter₁ h' = inter₁ h ≫ rf)
    (h₂ : rw' ≫ inter₂ h' = inter₂ h ≫ rg) (w : G.obj (op (inter X' f' g' h'))) :
    hM.d (awaySquare X f g h) (G.map rw'.op w) =
      P.map r.op (hM.d (awaySquare X' f' g' h') w) :=
  hM.d_natural (D := awaySquare X f g h) (D' := awaySquare X' f' g' h') r rf rg rw' hf hg h₁ h₂ w

/-- The boundary of a class that extends to the first open is trivial. -/
lemma MayerVietoris.d_away_left (hM : MayerVietoris G P) {X : SmFtSite S} {f g : Fun X}
    (h : ∃ a b, a * f + b * g = 1) (u : G.obj (op (away X f))) :
    hM.d (awaySquare X f g h) (G.map (inter₁ h).op u) =
      hM.d (awaySquare X f g h) (1 : G.obj (op (inter X f g h))) :=
  hM.d_left (awaySquare X f g h) u

/-- A class on the intersection with trivial boundary is a product of classes on the two opens. -/
lemma MayerVietoris.exists_mul_of_d_away_eq (hM : MayerVietoris G P) {X : SmFtSite S}
    {f g : Fun X} (h : ∃ a b, a * f + b * g = 1) (w : G.obj (op (inter X f g h)))
    (hw : hM.d (awaySquare X f g h) w =
      hM.d (awaySquare X f g h) (1 : G.obj (op (inter X f g h)))) :
    ∃ (u : G.obj (op (away X f))) (v : G.obj (op (away X g))),
      w = G.map (inter₁ h).op u * G.map (inter₂ h).op v :=
  hM.exists_mul_of_d_eq (awaySquare X f g h) w hw

/-- The part of the open $`f \neq 0` where also $`e \neq 0`, as an open of `away X f`. -/
def awayMap (X : SmFtSite S) (e f : Fun X) :
    away (away X e) (pull (awayι X e) f) ⟶ away X f :=
  awayLift (awayι _ _ ≫ awayι X e) f (by rw [pull_comp]; exact isUnit_pull_awayι _ _)

/-- Let $`f` and $`eg` generate the unit ideal on `X`, and let `P` of `X` inject into `P` of the
open $`e \neq 0`. Then *a class on the open $`e, f \neq 0` is the product of a class on $`f \neq 0`
and a class on $`e \neq 0`*.

Proof: the boundary of the class for the cover of `X` by $`f \neq 0` and $`eg \neq 0` becomes
trivial over $`e \neq 0`, where the class extends to the first open, so it is trivial. Then the
class is a product $`v \cdot t`, and $`v^{-1}` times the class agrees with $`t` where both are
defined, so the two glue over $`e \neq 0`. -/
lemma MayerVietoris.exists_mul (hM : MayerVietoris G P) (X : SmFtSite S) (e f g : Fun X)
    (h : ∃ a b, a * f + b * (e * g) = 1) (hP : Function.Injective (P.map (awayι X e).op))
    (α : G.obj (op (away (away X e) (pull (awayι X e) f)))) :
    ∃ (v : G.obj (op (away X f))) (γ : G.obj (op (away X e))),
      α = G.map (awayMap X e f).op v * G.map (awayι _ _).op γ := by
  have h₁ : ∃ a b, a * pull (awayι X e) f + b * pull (awayι X e) (e * g) = 1 := by
    obtain ⟨a, b, h⟩ := h
    exact ⟨pull _ a, pull _ b, by rw [← map_mul, ← map_mul, ← map_add, h, map_one]⟩
  have hw : IsUnit (pull (inter₂ h ≫ awayι X (e * g)) e) := by
    have h2 : IsUnit (pull (inter₂ h ≫ awayι X (e * g)) (e * g)) := by
      rw [pull_comp]; exact (isUnit_pull_awayι X (e * g)).map (pull (inter₂ h))
    rw [map_mul] at h2
    exact isUnit_of_mul_isUnit_left h2
  let c : inter X f (e * g) h ⟶ away (away X e) (pull (awayι X e) f) :=
    awayLift (awayLift _ e hw) _ (by
      rw [← pull_comp, awayLift_ι, ← inter_comm, pull_comp]
      exact (isUnit_pull_awayι X f).map (pull (inter₁ h)))
  have hc : c ≫ awayι _ _ ≫ awayι X e = inter₂ h ≫ awayι X (e * g) := by
    simp only [c, awayLift_ι_assoc, awayLift_ι]
  obtain ⟨fW, hfu, hfv⟩ := exists_inter h (inter₁ h₁ ≫ awayMap X e f)
    (inter₂ h₁ ≫ awayMap X e (e * g)) (by
      simp only [awayMap, Category.assoc, awayLift_ι]
      rw [← Category.assoc, inter_comm h₁, Category.assoc])
  have hfc : fW ≫ c = inter₁ h₁ := by
    refine away_ext (away_ext ?_)
    rw [Category.assoc, Category.assoc, hc, ← Category.assoc, hfv, inter_comm h₁]
    simp only [awayMap, Category.assoc, awayLift_ι]
  have nat := hM.d_away h₁ h (awayι X e) (awayMap X e f) (awayMap X e (e * g))
    fW (awayLift_ι _ _ _) (awayLift_ι _ _ _) hfu hfv
  have hd : hM.d (awaySquare X f (e * g) h) (G.map c.op α) =
      hM.d (awaySquare X f (e * g) h) (1 : G.obj (op (inter X f (e * g) h))) := by
    apply hP
    rw [← nat, ← nat, map_one, map_map, hfc]
    exact hM.d_away_left h₁ α
  obtain ⟨v, t, hvt⟩ := hM.exists_mul_of_d_away_eq h _ hd
  have h3 := congrArg (G.map fW.op) hvt
  rw [map_map, hfc, map_mul (G.map fW.op).hom, map_map, map_map, hfu, hfv] at h3
  obtain ⟨γ, hγ, -⟩ := hM.exists_glue (away X e) _ _ h₁ ((G.map (awayMap X e f).op v)⁻¹ * α)
    (G.map (awayMap X e (e * g)).op t) (by
      intro U a b hab
      obtain ⟨m, rfl, rfl⟩ := exists_inter h₁ a b hab
      have h4 := congrArg (G.map m.op) h3
      rw [map_mul (G.map m.op).hom, map_map, map_map, map_map] at h4
      rw [map_mul, map_inv, map_map, map_map, h4, Category.assoc, Category.assoc,
        inv_mul_cancel_left])
  exact ⟨v, γ, eq_mul_of_inv_mul_eq hγ.symm⟩

/-! ## The plane -/

section Plane
variable [CompactSpace S] [S.IsSeparated]

variable (S) in
/-- The plane $`\mathbb{A}^2` over the base. -/
def plane : SmFtSite S := aff S (ULift.{u} Bool)

variable (S) in
/-- The coordinate $`x` of the plane. -/
def cx : Fun (plane S) := crd ⟨true⟩

variable (S) in
/-- The coordinate $`z` of the plane. -/
def cz : Fun (plane S) := crd ⟨false⟩

/-- The point $`(a, b)` of the plane. -/
def pt {U : SmFtSite S} (a b : Fun U) : U ⟶ plane S := affPt fun i ↦ bif i.down then a else b

/-- The first coordinate of the point $`(a, b)` is $`a`. -/
@[simp] lemma pull_pt_cx {U : SmFtSite S} (a b : Fun U) : pull (pt a b) (cx S) = a := pull_affPt _ _

/-- The second coordinate of the point $`(a, b)` is $`b`. -/
@[simp] lemma pull_pt_cz {U : SmFtSite S} (a b : Fun U) : pull (pt a b) (cz S) = b := pull_affPt _ _

/-- Two maps to the plane are equal if they have the same coordinates. -/
lemma plane_ext {U : SmFtSite S} {g g' : U ⟶ plane S} (h : pull g (cx S) = pull g' (cx S))
    (h' : pull g (cz S) = pull g' (cz S)) : g = g' :=
  aff_ext fun ⟨i⟩ ↦ by cases i; exacts [h', h]

/-- The point $`(a, b)`, restricted along `r`. -/
lemma comp_pt {U V : SmFtSite S} (r : U ⟶ V) (a b : Fun V) :
    r ≫ pt a b = pt (pull r a) (pull r b) :=
  plane_ext (by rw [pull_comp, pull_pt_cx, pull_pt_cx]) (by rw [pull_comp, pull_pt_cz, pull_pt_cz])

variable (S) in
/-- The open $`V` of the plane where $`y = 1 + xz` is invertible. -/
abbrev vee : SmFtSite S := away (plane S) (1 + cx S * cz S)

/-- The value of $`1 + xz` at the point $`(a, b)`. -/
lemma pull_pt_eq {U : SmFtSite S} (a b : Fun U) :
    pull (pt a b) (1 + cx S * cz S) = 1 + a * b := by simp

/-- The point of $`V` with $`x = a` and $`z = b`. -/
def vPt {U : SmFtSite S} (a b : Fun U) (h : IsUnit (1 + a * b)) : U ⟶ vee S :=
  awayLift (pt a b) _ (by rwa [pull_pt_eq])

/-- The point of $`V` with given coordinates, restricted along `r`. -/
lemma comp_vPt {U V : SmFtSite S} (r : U ⟶ V) (a b : Fun V) (h) (a' b' : Fun U) (h')
    (ha : pull r a = a') (hb : pull r b = b') : r ≫ vPt a b h = vPt a' b' h' := by
  subst ha hb
  exact away_ext (by rw [Category.assoc, vPt, vPt, awayLift_ι, awayLift_ι, comp_pt])

/-- On the axis $`z = 0` a class on $`V` is constant. -/
lemma vee_axis₁ (hL : LineInvariant G P) {U : SmFtSite S} (a : Fun U) (h h')
    (v : G.obj (op (vee S))) : G.map (vPt a 0 h).op v = G.map (vPt 0 0 h').op v := by
  have := hL.eval_eq (vPt (lineCrd U * pull U.affineLineπ a) 0 (by simp)) 1 0 v
  rwa [comp_vPt (lineSec 1) _ _ _ a 0 h (by simp) (map_zero _),
    comp_vPt (lineSec 0) _ _ _ 0 0 h' (by simp) (map_zero _)] at this

/-- On the axis $`x = 0` a class on $`V` is constant. -/
lemma vee_axis₂ (hL : LineInvariant G P) {U : SmFtSite S} (b : Fun U) (h h')
    (v : G.obj (op (vee S))) : G.map (vPt 0 b h).op v = G.map (vPt 0 0 h').op v := by
  have := hL.eval_eq (vPt 0 (lineCrd U * pull U.affineLineπ b) (by simp)) 1 0 v
  rwa [comp_vPt (lineSec 1) _ _ _ 0 b h (map_zero _) (by simp),
    comp_vPt (lineSec 0) _ _ _ 0 0 h' (map_zero _) (by simp)] at this

/-- `P` of the plane injects into `P` of its part with $`x \neq 0`, which has a point over the base.
-/
lemma injective_map_plane (hL : LineInvariant G P) :
    Function.Injective (P.map (awayι (plane S) (cx S)).op) := by
  have key (p : P.obj (op (plane S))) : P.map (pt (1 : Fun (plane S)) 0).op p = p := by
    have := hL.set_eval_eq (U := plane S)
      (pt (pull (plane S).affineLineπ (cx S) +
        lineCrd (plane S) * (1 - pull (plane S).affineLineπ (cx S)))
        ((1 - lineCrd (plane S)) * pull (plane S).affineLineπ (cz S))) 1 0 p
    rw [comp_pt, comp_pt] at this
    simp only [map_add, map_mul, map_sub, map_one, pull_lineSec, pull_lineSec_π, one_mul,
      add_sub_cancel, sub_self, zero_mul, add_zero, sub_zero] at this
    rw [this, show pt (cx S) (cz S) = 𝟙 (plane S) from
      plane_ext (by rw [pull_pt_cx, pull_id]) (by rw [pull_pt_cz, pull_id]), set_map_id]
  intro p p' h
  have h' := congrArg (P.map (awayLift (pt (1 : Fun (plane S)) 0) (cx S) (by simp)).op) h
  rwa [set_map_map, set_map_map, awayLift_ι, key, key] at h'

/-- *A class on $`\mathbb{G}_m \times \mathbb{G}_m` that is trivial on the axis $`y = 1` extends to
$`V`*, along $`(x, y) = (x, 1 + xz)`.

Proof: by `MayerVietoris.exists_mul` with $`e = x`, $`f = 1 + xz` and $`g = z`, the class is a
product $`v \cdot \gamma`, with $`v` on $`V` and $`\gamma` on the part of the plane with
$`x \neq 0`; the hypothesis on `P` is `injective_map_plane`. On the lines in the direction of $`z`
the class $`\gamma` is constant, and at $`z = 0` it is $`v^{-1}`, which is constant along that axis
(`vee_axis₁`). -/
theorem exists_extension (hM : MayerVietoris G P) (hL : LineInvariant G P)
    (α : G.obj (op (gmTwo S)))
    (hα : ∀ (U : SmFtSite S) (a : (Fun U)ˣ), G.map (gmPt a 1).op α = 1) :
    ∃ β : G.obj (op (vee S)), ∀ (U : SmFtSite S) (a b : Fun U) (a' c' : (Fun U)ˣ) (h),
      (a' : Fun U) = a → (c' : Fun U) = 1 + a * b →
      G.map (vPt a b h).op β = G.map (gmPt a' c').op α := by
  let X₁ := away (plane S) (cx S)
  let f₁ : Fun X₁ := pull (awayι _ _) (1 + cx S * cz S)
  have hx : IsUnit (pull (awayι X₁ f₁) (pull (awayι _ _) (cx S))) :=
    (isUnit_pull_awayι (plane S) (cx S)).map _
  have hy : IsUnit (pull (awayι X₁ f₁) f₁) := isUnit_pull_awayι X₁ f₁
  obtain ⟨v, γ, hvγ⟩ := hM.exists_mul (plane S) (cx S) (1 + cx S * cz S) (cz S)
    ⟨1, -1, by ring⟩ (injective_map_plane hL) (G.map (gmPt hx.unit hy.unit).op α)
  -- the decomposition at a point
  have E (U : SmFtSite S) (a b : Fun U) (a' c' : (Fun U)ˣ) (h) (ha : (a' : Fun U) = a)
      (hc : (c' : Fun U) = 1 + a * b) (hu : IsUnit (pull (pt a b) (cx S))) :
      G.map (gmPt a' c').op α = G.map (vPt a b h).op v * G.map (awayLift (pt a b) _ hu).op γ := by
    let q : U ⟶ away X₁ f₁ := awayLift (awayLift (pt a b) _ hu) f₁ (by
      rw [← pull_comp, awayLift_ι, pull_pt_eq]; exact h)
    have hq : q ≫ awayι X₁ f₁ = awayLift (pt a b) _ hu := awayLift_ι _ _ _
    have e := congrArg (G.map q.op) hvγ
    rw [map_mul (G.map q.op).hom, map_map, map_map, map_map, hq] at e
    rw [comp_gmPt q _ _ a' c' ?_ ?_] at e
    · rw [e]
      congr 3
      refine congrArg _ (congrArg _ (away_ext ?_))
      rw [Category.assoc, awayMap, awayLift_ι, reassoc_of% hq, awayLift_ι]
      exact (awayLift_ι _ _ _).symm
    · rw [IsUnit.unit_spec, ← pull_comp, ← pull_comp, Category.assoc, reassoc_of% hq, awayLift_ι,
        pull_pt_cx, ha]
    · rw [IsUnit.unit_spec, ← pull_comp, hq, ← pull_comp, awayLift_ι, pull_pt_eq, hc]
  refine ⟨v * (G.map (vPt (0 : Fun (vee S)) 0 (by simp)).op v)⁻¹, fun U a b a' c' h ha hc ↦ ?_⟩
  have h0 : IsUnit (1 + a * 0) := by simp
  have h00 : IsUnit (1 + (0 : Fun U) * 0) := by simp
  have hu (b : Fun U) : IsUnit (pull (pt a b) (cx S)) := by rw [pull_pt_cx, ← ha]; exact a'.isUnit
  have hγ : G.map (awayLift (pt a b) _ (hu b)).op γ = G.map (awayLift (pt a 0) _ (hu 0)).op γ := by
    have hH : IsUnit (pull (pt (pull U.affineLineπ a) (lineCrd U * pull U.affineLineπ b))
        (cx S)) := by
      rw [pull_pt_cx, ← ha]; exact a'.isUnit.map _
    have := hL.eval_eq (awayLift _ _ hH) 1 0 γ
    have e (t c : Fun U) (hc : t * b = c) :
        lineSec t ≫ awayLift _ _ hH = awayLift (pt a c) _ (hu c) :=
      away_ext (by rw [Category.assoc, awayLift_ι, awayLift_ι, comp_pt]; simp [hc])
    rwa [e 1 b (one_mul b), e 0 0 (zero_mul b)] at this
  have E1 := E U a b a' c' h ha hc (hu b)
  have E2 := E U a 0 a' 1 h0 ha (by simp) (hu 0)
  rw [hα, vee_axis₁ hL a h0 h00] at E2
  rw [E1, hγ, map_mul, map_inv, map_map, comp_vPt _ _ _ _ 0 0 h00 (map_zero _) (map_zero _),
    eq_inv_of_mul_eq_one_right E2.symm]

/-! ## The theorem -/

/-- The first coordinate of a map to $`\mathbb{G}_m \times \mathbb{G}_m`. -/
def fstUnit {U : SmFtSite S} (g : U ⟶ gmTwo S) : (Fun U)ˣ := unitsMap g.hom.left (coordFst S)

/-- The second coordinate of a map to $`\mathbb{G}_m \times \mathbb{G}_m`. -/
def sndUnit {U : SmFtSite S} (g : U ⟶ gmTwo S) : (Fun U)ˣ := unitsMap g.hom.left (coordSnd S)

/-- A map to $`\mathbb{G}_m \times \mathbb{G}_m` is the point with its coordinates. -/
lemma gmPt_units {U : SmFtSite S} (g : U ⟶ gmTwo S) : gmPt (fstUnit g) (sndUnit g) = g :=
  gmTwo_ext (fst_gmPt _ _) (snd_gmPt _ _)

variable (S) in
/-- The exchange of the two coordinates of $`\mathbb{G}_m \times \mathbb{G}_m`. -/
def gmSwap : gmTwo S ⟶ gmTwo S := gmPt (sndUnit (𝟙 _)) (fstUnit (𝟙 _))

/-- The point $`(a, b)`, followed by the exchange of the coordinates, is $`(b, a)`. -/
lemma gmPt_gmSwap {V : SmFtSite S} (a b : (Fun V)ˣ) : gmPt a b ≫ gmSwap S = gmPt b a := by
  have f (c : (Fun (gmTwo S))ˣ) : pull (gmPt a b) c = unitsMap (gmPt a b).hom.left c := rfl
  refine comp_gmPt _ _ _ _ _ ?_ ?_
  · rw [f]
    refine congrArg Units.val ((unitsMap_comp _ _ _).symm.trans ?_)
    exact (congrArg (fun t ↦ unitsMap t (coordSnd S)) (Category.comp_id _)).trans (snd_gmPt a b)
  · rw [f]
    refine congrArg Units.val ((unitsMap_comp _ _ _).symm.trans ?_)
    exact (congrArg (fun t ↦ unitsMap t (coordFst S)) (Category.comp_id _)).trans (fst_gmPt a b)

/-- The *Steinberg relation* for a presheaf of groups `G`: a class on
$`\mathbb{G}_m \times \mathbb{G}_m` that is trivial at the points with a coordinate 1 is trivial at
the points $`(a, b)` with $`a + b = 1`. -/
def SteinbergRelation (G : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) : Prop :=
  ∀ α : G.obj (op (gmTwo S)),
    (∀ (V : SmFtSite S) (g : V ⟶ gmTwo S), fstUnit g = 1 → G.map g.op α = 1) →
    (∀ (V : SmFtSite S) (g : V ⟶ gmTwo S), sndUnit g = 1 → G.map g.op α = 1) →
    ∀ (U : SmFtSite S) (g : U ⟶ gmTwo S),
      (fstUnit g : Fun U) + (sndUnit g : Fun U) = 1 → G.map g.op α = 1

/-- *Mayer–Vietoris for two opens and invariance under the affine line imply the Steinberg
relation.*

Proof: the class $`\alpha` and its image under the exchange of the coordinates extend to $`V`
(`exists_extension`). The point $`(a, 1 - a)` is $`(x, 1 + xz)` for $`x = a` and $`z = -1`; this
makes sense where $`1 - a` is invertible, and the exchanged extension where $`a` is. The two glue
over the affine line (`MayerVietoris.exists_glue`), so the value at $`(a, 1 - a)` is constant in
$`a` (`LineInvariant.eval_eq`), and at $`a = 0` it is the value at $`(1, 1)` by the two axes of $`V`
(`vee_axis₁`, `vee_axis₂`). -/
theorem steinbergRelation (hM : MayerVietoris G P) (hL : LineInvariant G P) :
    SteinbergRelation G := by
  intro α h₁ h₂ U g hg
  obtain ⟨β, hβ⟩ := exists_extension hM hL α fun V a ↦ h₂ V _ (snd_gmPt a 1)
  obtain ⟨β', hβ'⟩ := exists_extension hM hL (G.map (gmSwap S).op α) fun V a ↦ by
    rw [map_map, gmPt_gmSwap]; exact h₁ V _ (fst_gmPt 1 a)
  -- the affine line and its two opens
  let L : SmFtSite S := aff S PUnit.{u + 1}
  let t : Fun L := crd PUnit.unit
  have hV : IsUnit (1 + pull (awayι L (1 - t)) t * (-1)) := by
    have := isUnit_pull_awayι L (1 - t)
    rw [map_sub, map_one] at this
    convert this using 1
    ring
  have hW : IsUnit (1 + pull (awayι L t) (1 - t) * (-1)) := by
    have := isUnit_pull_awayι L t
    rw [map_sub, map_one]
    convert this using 1
    ring
  obtain ⟨δ, hδ, -⟩ := hM.exists_glue L (1 - t) t ⟨1, 1, by ring⟩
    (G.map (vPt _ _ hV).op β) (G.map (vPt _ _ hW).op β') (by
      intro V a b hab
      have hs : IsUnit (pull (a ≫ awayι L (1 - t)) t) := by
        rw [hab, pull_comp]; exact (isUnit_pull_awayι L t).map _
      have hs' : IsUnit (1 - pull (a ≫ awayι L (1 - t)) t) := by
        have := (isUnit_pull_awayι L (1 - t)).map (pull a)
        rwa [← pull_comp, map_sub, map_one] at this
      have k₁ : IsUnit (1 + pull (a ≫ awayι L (1 - t)) t * (-1)) := by
        rwa [mul_neg_one, ← sub_eq_add_neg]
      have k₂ : IsUnit (1 + (1 - pull (a ≫ awayι L (1 - t)) t) * (-1)) := by
        convert hs using 1; ring
      rw [map_map, map_map, comp_vPt a _ _ _ _ _ k₁ (pull_comp _ _ _).symm (by simp),
        comp_vPt b _ _ _ _ _ k₂ (by rw [← pull_comp, ← hab, map_sub, map_one]) (by simp),
        hβ V _ _ hs.unit hs'.unit k₁ hs.unit_spec (by rw [IsUnit.unit_spec]; ring),
        hβ' V _ _ hs'.unit hs.unit k₂ hs'.unit_spec (by rw [IsUnit.unit_spec]; ring), map_map,
        gmPt_gmSwap])
  -- the class on the line at a point where `1 - t` is invertible
  have ev (a : Fun U) (ha : IsUnit (1 + a * (-1))) :
      G.map (affPt (S := S) (n := PUnit.{u + 1}) fun _ ↦ a).op δ = G.map (vPt a (-1) ha).op β := by
    have h' : IsUnit (pull (affPt (S := S) (n := PUnit.{u + 1}) fun _ ↦ a) (1 - t)) := by
      rw [map_sub, map_one, pull_affPt]; convert ha using 1; ring
    rw [← awayLift_ι _ _ h', ← map_map, hδ, map_map]
    refine congrArg (fun k ↦ G.map (Quiver.Hom.op k) β) (comp_vPt _ _ _ _ _ _ _ ?_ (by simp))
    rw [← pull_comp, awayLift_ι, pull_affPt]
  have hs : (sndUnit g : Fun U) = 1 + (fstUnit g : Fun U) * (-1) := by linear_combination hg
  have line := hL.eval_eq (affPt (S := S) (n := PUnit.{u + 1}) fun _ ↦ lineCrd U)
    (fstUnit g : Fun U) 0 δ
  have e (a : Fun U) : lineSec a ≫ (affPt (S := S) (n := PUnit.{u + 1}) fun _ ↦ lineCrd U) =
      affPt fun _ ↦ a := aff_ext fun i ↦ by rw [pull_comp, pull_affPt, pull_affPt, pull_lineSec]
  rw [e, e, ev _ (hs ▸ (sndUnit g).isUnit), ev 0 (by simp), hβ U _ _ _ _ _ rfl hs, gmPt_units,
    vee_axis₂ hL _ _ (by simp), ← vee_axis₁ hL 1 (by simp),
    hβ U 1 0 1 1 _ Units.val_one (by simp)] at line
  rw [line]
  exact h₂ U _ (snd_gmPt 1 1)

end Plane

end AtlasOfSpheres.Steinberg
