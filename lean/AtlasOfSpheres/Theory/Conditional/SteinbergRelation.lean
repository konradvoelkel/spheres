import AtlasOfSpheres.Theory.Motivic.AffinePoints
import AtlasOfSpheres.Theory.Motivic.MotivicHomotopySet

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

noncomputable section

namespace AtlasOfSpheres.Steinberg

variable {S : Scheme.{u}}

/-! ## The two hypotheses -/

/-- Mayer–Vietoris -/
structure MayerVietoris (G : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) (P : (SmFtSite S)ᵒᵖ ⥤ Type u) where
  d (D : SmFtSite.DistSquare S) [IsOpenImmersion D.p.hom.left] : G.obj (op D.W) → P.obj (op D.X)
  d_natural {D D' : SmFtSite.DistSquare S} [IsOpenImmersion D.p.hom.left]
    [IsOpenImmersion D'.p.hom.left] (fX : D.X ⟶ D'.X) (fU : D.U ⟶ D'.U) (fV : D.V ⟶ D'.V)
    (fW : D.W ⟶ D'.W) (hU : fU ≫ D'.j = D.j ≫ fX) (hV : fV ≫ D'.p = D.p ≫ fX)
    (hWU : fW ≫ D'.wu = D.wu ≫ fU) (hWV : fW ≫ D'.wv = D.wv ≫ fV) (w) :
    d D (G.map fW.op w) = P.map fX.op (d D' w)
  d_left (D : SmFtSite.DistSquare S) [IsOpenImmersion D.p.hom.left] (u) :
    d D (G.map D.wu.op u) = d D 1
  exists_mul_of_d_eq (D : SmFtSite.DistSquare S) [IsOpenImmersion D.p.hom.left] (w)
    (hw : d D w = d D 1) : ∃ u v, w = G.map D.wu.op u * G.map D.wv.op v
  glue (D : SmFtSite.DistSquare S) [IsOpenImmersion D.p.hom.left] (u v)
    (h : G.map D.wu.op u = G.map D.wv.op v) :
    ∃ x, G.map D.j.op x = u ∧ G.map D.p.op x = v

instance isOpenImmersion_awaySquare_p (X : SmFtSite S) (f g : Fun X)
    (h : ∃ a b, a * f + b * g = 1) : IsOpenImmersion (awaySquare X f g h).p.hom.left :=
  inferInstanceAs (IsOpenImmersion (X.scheme.basicOpen g).ι)

/-- invariance -/
structure LineInvariant (G : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) (P : (SmFtSite S)ᵒᵖ ⥤ Type u) :
    Prop where
  group (U : SmFtSite S) : Function.Surjective (G.map U.affineLineπ.op)
  set (U : SmFtSite S) : Function.Surjective (P.map U.affineLineπ.op)

variable {G : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}} {P : (SmFtSite S)ᵒᵖ ⥤ Type u}

lemma map_map {U V W : SmFtSite S} (g : U ⟶ V) (h : V ⟶ W) (x : G.obj (op W)) :
    G.map g.op (G.map h.op x) = G.map (g ≫ h).op x := by
  rw [op_comp, G.map_comp]; rfl

lemma map_id' {U : SmFtSite S} (x : G.obj (op U)) : G.map (𝟙 U).op x = x := by
  rw [op_id, G.map_id]; rfl

lemma set_map_map {U V W : SmFtSite S} (g : U ⟶ V) (h : V ⟶ W) (x : P.obj (op W)) :
    P.map g.op (P.map h.op x) = P.map (g ≫ h).op x := by
  rw [op_comp, P.map_comp]; rfl

lemma set_map_id {U : SmFtSite S} (x : P.obj (op U)) : P.map (𝟙 U).op x = x := by
  rw [op_id, P.map_id]; rfl

/-- homotopic points -/
lemma LineInvariant.eval_eq (hL : LineInvariant G P) {U X : SmFtSite S} (H : U.affineLine ⟶ X)
    (a b : Fun U) (x : G.obj (op X)) :
    G.map (lineSec a ≫ H).op x = G.map (lineSec b ≫ H).op x := by
  obtain ⟨y, hy⟩ := hL.group U (G.map H.op x)
  rw [← map_map, ← map_map, ← hy, map_map, map_map, lineSec_π, lineSec_π]

lemma LineInvariant.set_eval_eq (hL : LineInvariant G P) {U X : SmFtSite S} (H : U.affineLine ⟶ X)
    (a b : Fun U) (x : P.obj (op X)) :
    P.map (lineSec a ≫ H).op x = P.map (lineSec b ≫ H).op x := by
  obtain ⟨y, hy⟩ := hL.set U (P.map H.op x)
  rw [← set_map_map, ← set_map_map, ← hy, set_map_map, set_map_map, lineSec_π, lineSec_π]

/-- gluing over two opens, by points -/
lemma MayerVietoris.exists_glue (hM : MayerVietoris G P) (X : SmFtSite S) (f g : Fun X)
    (h : ∃ a b, a * f + b * g = 1) (u : G.obj (op (away X f))) (v : G.obj (op (away X g)))
    (huv : ∀ (U : SmFtSite S) (a : U ⟶ away X f) (b : U ⟶ away X g),
      a ≫ awayι X f = b ≫ awayι X g → G.map a.op u = G.map b.op v) :
    ∃ x : G.obj (op X), G.map (awayι X f).op x = u ∧ G.map (awayι X g).op x = v :=
  hM.glue (awaySquare X f g h) u v (huv _ _ _ (awaySquare X f g h).comm)

/-- naturality of the boundary for opens -/
lemma MayerVietoris.d_away (hM : MayerVietoris G P) {X X' : SmFtSite S} {f g : Fun X}
    {f' g' : Fun X'} (h : ∃ a b, a * f + b * g = 1) (h' : ∃ a b, a * f' + b * g' = 1)
    (r : X ⟶ X') (rf : away X f ⟶ away X' f') (rg : away X g ⟶ away X' g')
    (rw' : inter X f g h ⟶ inter X' f' g' h') (hf : rf ≫ awayι X' f' = awayι X f ≫ r)
    (hg : rg ≫ awayι X' g' = awayι X g ≫ r) (h₁ : rw' ≫ inter₁ h' = inter₁ h ≫ rf)
    (h₂ : rw' ≫ inter₂ h' = inter₂ h ≫ rg) (w : G.obj (op (inter X' f' g' h'))) :
    hM.d (awaySquare X f g h) (G.map rw'.op w) =
      P.map r.op (hM.d (awaySquare X' f' g' h') w) :=
  hM.d_natural (D := awaySquare X f g h) (D' := awaySquare X' f' g' h') r rf rg rw' hf hg h₁ h₂ w

lemma MayerVietoris.d_away_left (hM : MayerVietoris G P) {X : SmFtSite S} {f g : Fun X}
    (h : ∃ a b, a * f + b * g = 1) (u : G.obj (op (away X f))) :
    hM.d (awaySquare X f g h) (G.map (inter₁ h).op u) =
      hM.d (awaySquare X f g h) (1 : G.obj (op (inter X f g h))) :=
  hM.d_left (awaySquare X f g h) u

lemma MayerVietoris.exists_mul_of_d_away_eq (hM : MayerVietoris G P) {X : SmFtSite S}
    {f g : Fun X} (h : ∃ a b, a * f + b * g = 1) (w : G.obj (op (inter X f g h)))
    (hw : hM.d (awaySquare X f g h) w =
      hM.d (awaySquare X f g h) (1 : G.obj (op (inter X f g h)))) :
    ∃ (u : G.obj (op (away X f))) (v : G.obj (op (away X g))),
      w = G.map (inter₁ h).op u * G.map (inter₂ h).op v :=
  hM.exists_mul_of_d_eq (awaySquare X f g h) w hw

/-- the inclusion of a smaller open -/
def awayMap (X : SmFtSite S) (e f : Fun X) :
    away (away X e) (pull (awayι X e) f) ⟶ away X f :=
  awayLift (awayι _ _ ≫ awayι X e) f (by rw [pull_comp]; exact isUnit_pull_awayι _ _)

/-- *Step 1 in general.* -/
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
def plane : SmFtSite S := aff S (ULift.{u} Bool)

variable (S) in
def cx : Fun (plane S) := crd ⟨true⟩

variable (S) in
def cz : Fun (plane S) := crd ⟨false⟩

def pt {U : SmFtSite S} (a b : Fun U) : U ⟶ plane S := affPt fun i ↦ bif i.down then a else b

@[simp] lemma pull_pt_cx {U : SmFtSite S} (a b : Fun U) : pull (pt a b) (cx S) = a := pull_affPt _ _

@[simp] lemma pull_pt_cz {U : SmFtSite S} (a b : Fun U) : pull (pt a b) (cz S) = b := pull_affPt _ _

lemma plane_ext {U : SmFtSite S} {g g' : U ⟶ plane S} (h : pull g (cx S) = pull g' (cx S))
    (h' : pull g (cz S) = pull g' (cz S)) : g = g' :=
  aff_ext fun ⟨i⟩ ↦ by cases i; exacts [h', h]

lemma comp_pt {U V : SmFtSite S} (r : U ⟶ V) (a b : Fun V) :
    r ≫ pt a b = pt (pull r a) (pull r b) :=
  plane_ext (by rw [pull_comp, pull_pt_cx, pull_pt_cx]) (by rw [pull_comp, pull_pt_cz, pull_pt_cz])

variable (S) in
abbrev vee : SmFtSite S := away (plane S) (1 + cx S * cz S)

lemma pull_pt_eq {U : SmFtSite S} (a b : Fun U) :
    pull (pt a b) (1 + cx S * cz S) = 1 + a * b := by simp

def vPt {U : SmFtSite S} (a b : Fun U) (h : IsUnit (1 + a * b)) : U ⟶ vee S :=
  awayLift (pt a b) _ (by rwa [pull_pt_eq])

lemma comp_vPt {U V : SmFtSite S} (r : U ⟶ V) (a b : Fun V) (h) (a' b' : Fun U) (h')
    (ha : pull r a = a') (hb : pull r b = b') : r ≫ vPt a b h = vPt a' b' h' := by
  subst ha hb
  exact away_ext (by rw [Category.assoc, vPt, vPt, awayLift_ι, awayLift_ι, comp_pt])

/-- on the axis `z = 0` a class on `V` is constant -/
lemma vee_axis₁ (hL : LineInvariant G P) {U : SmFtSite S} (a : Fun U) (h h')
    (v : G.obj (op (vee S))) : G.map (vPt a 0 h).op v = G.map (vPt 0 0 h').op v := by
  have := hL.eval_eq (vPt (lineCrd U * pull U.affineLineπ a) 0 (by simp)) 1 0 v
  rwa [comp_vPt (lineSec 1) _ _ _ a 0 h (by simp) (map_zero _),
    comp_vPt (lineSec 0) _ _ _ 0 0 h' (by simp) (map_zero _)] at this

/-- on the axis `x = 0` a class on `V` is constant -/
lemma vee_axis₂ (hL : LineInvariant G P) {U : SmFtSite S} (b : Fun U) (h h')
    (v : G.obj (op (vee S))) : G.map (vPt 0 b h).op v = G.map (vPt 0 0 h').op v := by
  have := hL.eval_eq (vPt 0 (lineCrd U * pull U.affineLineπ b) (by simp)) 1 0 v
  rwa [comp_vPt (lineSec 1) _ _ _ 0 b h (map_zero _) (by simp),
    comp_vPt (lineSec 0) _ _ _ 0 0 h' (map_zero _) (by simp)] at this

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

/-- *Step 1.* -/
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

def fstUnit {U : SmFtSite S} (g : U ⟶ gmTwo S) : (Fun U)ˣ := unitsMap g.hom.left (coordFst S)

def sndUnit {U : SmFtSite S} (g : U ⟶ gmTwo S) : (Fun U)ˣ := unitsMap g.hom.left (coordSnd S)

lemma gmPt_units {U : SmFtSite S} (g : U ⟶ gmTwo S) : gmPt (fstUnit g) (sndUnit g) = g :=
  gmTwo_ext (fst_gmPt _ _) (snd_gmPt _ _)

def SteinbergRelation (G : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) : Prop :=
  ∀ α : G.obj (op (gmTwo S)),
    (∀ (V : SmFtSite S) (g : V ⟶ gmTwo S), fstUnit g = 1 → G.map g.op α = 1) →
    (∀ (V : SmFtSite S) (g : V ⟶ gmTwo S), sndUnit g = 1 → G.map g.op α = 1) →
    ∀ (U : SmFtSite S) (g : U ⟶ gmTwo S),
      (fstUnit g : Fun U) + (sndUnit g : Fun U) = 1 → G.map g.op α = 1

theorem steinbergRelation (hM : MayerVietoris G P) (hL : LineInvariant G P) :
    SteinbergRelation G := by
  intro α h₁ h₂ U g hg
  let σ : gmTwo S ⟶ gmTwo S := gmPt (sndUnit (𝟙 _)) (fstUnit (𝟙 _))
  have hσ {V : SmFtSite S} (a b : (Fun V)ˣ) : gmPt a b ≫ σ = gmPt b a := by
    have e : 𝟙 (gmTwo S) = gmPt (fstUnit (𝟙 _)) (sndUnit (𝟙 _)) := (gmPt_units _).symm
    have f (c : (Fun (gmTwo S))ˣ) : pull (gmPt a b) c = unitsMap (gmPt a b).hom.left c := rfl
    refine comp_gmPt _ _ _ _ _ ?_ ?_
    · rw [f]
      refine congrArg Units.val ((unitsMap_comp _ _ _).symm.trans ?_)
      exact (congrArg (fun t ↦ unitsMap t (coordSnd S)) (Category.comp_id _)).trans (snd_gmPt a b)
    · rw [f]
      refine congrArg Units.val ((unitsMap_comp _ _ _).symm.trans ?_)
      exact (congrArg (fun t ↦ unitsMap t (coordFst S)) (Category.comp_id _)).trans (fst_gmPt a b)
  obtain ⟨β, hβ⟩ := exists_extension hM hL α fun V a ↦ h₂ V _ (snd_gmPt a 1)
  obtain ⟨β', hβ'⟩ := exists_extension hM hL (G.map σ.op α) fun V a ↦ by
    rw [map_map, hσ]; exact h₁ V _ (fst_gmPt 1 a)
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
        hβ' V _ _ hs'.unit hs.unit k₂ hs'.unit_spec (by rw [IsUnit.unit_spec]; ring), map_map, hσ])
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
    vee_axis₂ hL _ _ (by simp), ← vee_axis₁ hL 1 (by simp), hβ U 1 0 1 1 _ Units.val_one (by simp)] at line
  rw [line]
  exact h₂ U _ (snd_gmPt 1 1)

end Plane

end AtlasOfSpheres.Steinberg
