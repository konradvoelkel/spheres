import AtlasOfSpheres.Theory.Motivic.PlaneGlued

/-!
# The complement of the pole of the plane

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `ℓ` be the first basis vector. The *pole* is the locus `n = 0`, `A ℓ = ℓ` of the plane. Its
complement is the part where at every point a coordinate of `n` or of `ℓ - A ℓ` is invertible. In
the chart we take the part over the projections `e` with `e ℓ ≠ ℓ` at every point.

Main results: `locSquare_pole`, the analogue of `locSquare_plane` for the complement of the pole,
and `pole_equiv_glued`. From the hypothesis `NisnevichLocal S`, the complement of the pole is
A¹-equivalent to the homotopy pushout of `𝔸⁶ ∖ 0` and the part `e ℓ ≠ ℓ` of the bundle.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-! ## Shrinking a square -/

section Shrink

variable {A B C Y : Pts S} {i : A ⟶ B} {q : A ⟶ C} {p : B ⟶ Y} {j : C ⟶ Y}

/-- A map that lands in a part. -/
def Part.lift {F G : Pts S} (f : F ⟶ G) (P : Part G) (h : ∀ V x, P.mem V (f.app V x)) :
    F ⟶ P.pts where
  app V := TypeCat.ofHom fun x ↦ ⟨f.app V x, h V x⟩
  naturality V W g := typ_ext fun x ↦ Subtype.ext (by
    change f.app W (F.map g x) = G.map g (f.app V x)
    exact NatTrans.naturality_apply f g x)

/-- The inclusion of a part. -/
def Part.ι {F : Pts S} (P : Part F) : P.pts ⟶ F where
  app _ := TypeCat.ofHom fun x ↦ x.1
  naturality _ _ _ := rfl

/-- *A locally cocartesian square, cut down* to a part `R` of `Y` that contains `C` and a part `B₀`
of `B` that lies over `R` and still covers `R` together with `C`. -/
theorem LocSquare.shrink (sq : LocSquare i q p j) (R : Part Y) (B₀ : Part B)
    (hj : ∀ V c, R.mem V (j.app V c)) (hB : ∀ V b, B₀.mem V b → R.mem V (p.app V b))
    (cov : ∀ (V : SmFtSite S) (y : Y.obj (op V)), R.mem _ y → ∃ T : Sieve V, NisCover T ∧
      ∀ ⦃W⦄ (g : W ⟶ V), T g → (∃ c, j.app _ c = Y.map g.op y) ∨
        ∃ b, B₀.mem _ b ∧ p.app _ b = Y.map g.op y) :
    LocSquare (Part.restr i B₀) ((B₀.comap i).ι ≫ q)
      (Part.lift (B₀.ι ≫ p) R fun V b ↦ hB V b.1 b.2) (Part.lift j R hj) where
  w := NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ Subtype.ext (by
    change (i ≫ p).app V x.1 = (q ≫ j).app V x.1
    rw [sq.w]))
  inj_i V x y h := Subtype.ext (sq.inj_i V (congrArg (fun t ↦ t.1) h))
  inj_j V x y h := sq.inj_j V (congrArg (fun t ↦ t.1) h)
  pull V b c h := by
    obtain ⟨a, ha⟩ := sq.pull V b.1 c (congrArg (fun t ↦ t.1) h)
    exact ⟨⟨a, by change B₀.mem V _; rw [ha]; exact b.2⟩, Subtype.ext ha⟩
  cover V y := by
    obtain ⟨T, hT, h⟩ := cov V y.1 y.2
    refine ⟨T, hT, fun W g hg ↦ ?_⟩
    rcases h g hg with ⟨c, hc⟩ | ⟨b, hb, e⟩
    · exact .inl ⟨c, Subtype.ext hc⟩
    · exact .inr ⟨⟨b, hb⟩, Subtype.ext e⟩
  glue V b b' h := by
    obtain ⟨T, hT, k⟩ := sq.glue V b.1 b'.1 (congrArg (fun t ↦ t.1) h)
    refine ⟨T, hT, fun W g hg ↦ ?_⟩
    rcases k g hg with e | ⟨a, ha⟩
    · exact .inl (Subtype.ext e)
    · refine .inr ⟨⟨a, ?_⟩, Subtype.ext ha⟩
      change B₀.mem _ _
      rw [ha]
      exact B₀.map _ _ b.2

/-- *A locally cocartesian square, restricted* to a part of `Y`. -/
theorem LocSquare.restrict (sq : LocSquare i q p j) (R : Part Y) :
    LocSquare (Part.restr i (R.comap p))
      (Part.lift (((R.comap p).comap i).ι ≫ q) (R.comap j) fun V a ↦ by
        change R.mem V ((q ≫ j).app V a.1)
        rw [← sq.w]
        exact a.2) (Part.restr p R) (Part.restr j R) where
  w := NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ Subtype.ext (by
    change (i ≫ p).app V x.1 = (q ≫ j).app V x.1
    rw [sq.w]))
  inj_i V x y h := Subtype.ext (sq.inj_i V (congrArg (fun t ↦ t.1) h))
  inj_j V x y h := Subtype.ext (sq.inj_j V (congrArg (fun t ↦ t.1) h))
  pull V b c h := by
    obtain ⟨a, ha⟩ := sq.pull V b.1 c.1 (congrArg (fun t ↦ t.1) h)
    refine ⟨⟨a, ?_⟩, Subtype.ext ha⟩
    change (R.comap p).mem V _
    rw [ha]
    exact b.2
  cover V y := by
    obtain ⟨T, hT, h⟩ := sq.cover V y.1
    refine ⟨T, hT, fun W g hg ↦ ?_⟩
    rcases h g hg with ⟨c, hc⟩ | ⟨b, hb⟩
    · refine .inl ⟨⟨c, ?_⟩, Subtype.ext hc⟩
      change R.mem _ _
      rw [hc]
      exact R.map _ _ y.2
    · refine .inr ⟨⟨b, ?_⟩, Subtype.ext hb⟩
      change R.mem _ _
      rw [hb]
      exact R.map _ _ y.2
  glue V b b' h := by
    obtain ⟨T, hT, k⟩ := sq.glue V b.1 b'.1 (congrArg (fun t ↦ t.1) h)
    refine ⟨T, hT, fun W g hg ↦ ?_⟩
    rcases k g hg with e | ⟨a, ha⟩
    · exact .inl (Subtype.ext e)
    · refine .inr ⟨⟨a, ?_⟩, Subtype.ext ha⟩
      change (R.comap p).mem _ _
      rw [ha]
      exact (R.comap p).map _ _ b.2

end Shrink

namespace OP2.Symplectic

/-! ## The étale algebra of the eigenvalue, pointed -/

section Algebra

variable {R T : Type u} [CommRing R] [CommRing T]

lemma rootPair_hom_X (β : R) (h : R →+* T) (φ : (rootPair β).Ring →+* T)
    (hφ : φ.comp (algebraMap R _) = h) :
    φ (rootPair β).X * (1 - φ (rootPair β).X) = h β := by
  let := h.toAlgebra
  let ψ : (rootPair β).Ring →ₐ[R] T := { φ with commutes' := fun r ↦ RingHom.congr_fun hφ r }
  have h₁ := ((rootPair β).hasMap_X.map ψ).1
  rw [aeval_rootPair_f] at h₁
  change ψ _ * (1 - ψ _) = algebraMap R T β
  linear_combination -h₁

lemma rootPair_one_X (β : R) (h : R →+* T) (hβ : h β = 0) :
    ∃ φ : (rootPair β).Ring →+* T, φ.comp (algebraMap R _) = h ∧ φ (rootPair β).X = 1 := by
  let := h.toAlgebra
  have k : (rootPair β).HasMap (1 : T) := by
    constructor
    · rw [aeval_rootPair_f, show algebraMap R T β = 0 from hβ]
      ring
    · rw [aeval_rootPair_g]
      norm_num
  exact ⟨((rootPair β).lift 1 k).toRingHom, RingHom.ext fun r ↦
    ((rootPair β).lift 1 k).commutes r, (rootPair β).lift_X 1 k⟩

lemma exists_rootInv (β : R) :
    ∃ d : (rootPair β).Ring, d * ((rootPair β).X * (2 * (rootPair β).X - 1)) = 1 := by
  have h := (rootPair β).hasMap_X.2
  rw [aeval_rootPair_g] at h
  exact h.exists_left_inv

/-- The vector `ℓ - A ℓ`. -/
def off (A : Biv R) : Vec R := Vec.lin 1 e₁ (-1) (Biv.act A e₁) 0 e₁

lemma map_off (f : R →+* T) (A : Biv R) : (off A).map f = off (A.map f) := by
  ext <;> simp only [off, Vec.map, Vec.lin, Biv.act, Biv.map, e₁, map_add, map_sub, map_mul,
    map_neg, map_one, map_zero]

lemma map_proj (f : R →+* T) (A : Biv R) (n w : Vec R) (c d : R) :
    (proj A n w c d).map f = proj (A.map f) (n.map f) (w.map f) (f c) (f d) := by
  ext <;> simp only [proj, Biv.map, Biv.comb, Biv.sharp, Biv.unit, Vec.form, Vec.map, map_add,
    map_sub, map_mul, map_neg, map_one, map_zero]

/-- Where `n = 0`, the projection for the eigenvalue one is the point itself. -/
lemma proj_of_zero {A : Biv R} {w : Vec R} (h : IsPlane A Vec.zero w) :
    proj A Vec.zero w 1 1 = A := by
  rw [proj, h.sharp]
  ext <;> simp only [Biv.comb, Biv.wedge, Biv.unit, Vec.form, Vec.zero] <;> ring

/-- Where `n = 0`, the chart does not change `e`. -/
lemma toPlane_of_zero {y : Tri R} (h : y.2.1 = Vec.zero) : y.toPlane.1 = y.1 := by
  have hc : y.c = 1 := by
    rw [Tri.c, h]
    simp only [Vec.form, Vec.zero]
    ring
  change ofProj _ _ _ _ = _
  rw [hc, h]
  ext <;> simp only [ofProj, Biv.comb, Biv.wedge, Biv.unit, Vec.zero] <;> ring

end Algebra

/-- A vector whose coordinates are not invertible at a point has the value zero there. -/
lemma valAt_vec_eq_zero {V : SmFtSite S} (n : Vec (Fun V)) (x : V.scheme)
    (h : ∀ i, x ∉ V.scheme.basicOpen (n.crd i)) : n.map (valAt x) = Vec.zero := by
  have k (i) : valAt x (n.crd i) = 0 := by
    by_contra hne
    exact h i ((V.scheme.evaluation_ne_zero_iff_mem_basicOpen x trivial _).1 hne)
  exact Vec.ext (k 0) (k 1) (k 2) (k 3) (k 4) (k 5)

lemma mem_basicOpen_iff_valAt {V : SmFtSite S} (f : Fun V) (x : V.scheme) :
    x ∈ V.scheme.basicOpen f ↔ valAt x f ≠ 0 :=
  (V.scheme.evaluation_ne_zero_iff_mem_basicOpen x trivial _).symm

/-! ## The parts -/

variable (S)

/-- The complement of the pole. -/
def polePart : Part (planeP S) := ⟨fun V y ↦ ∀ x : V.unop.scheme,
    (∃ i, x ∈ V.unop.scheme.basicOpen (y.1.2.1.crd i)) ∨
      ∃ i, x ∈ V.unop.scheme.basicOpen ((off y.1.1).crd i), fun {V W} g y h x ↦ by
  have k (f : Fun V.unop) (hf : g.unop.hom.left x ∈ V.unop.scheme.basicOpen f) :
      x ∈ W.unop.scheme.basicOpen (pull g.unop f) := by
    change x ∈ W.unop.scheme.basicOpen (g.unop.hom.left.appTop f)
    rw [← Scheme.preimage_basicOpen_top]
    exact hf
  refine (h (g.unop.hom.left x)).imp (fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩) fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩
  · change x ∈ W.unop.scheme.basicOpen ((y.1.2.1.map (pull g.unop)).crd i)
    rw [crd_map]
    exact k _ hi
  · change x ∈ W.unop.scheme.basicOpen ((off (y.1.1.map (pull g.unop))).crd i)
    rw [← map_off, crd_map]
    exact k _ hi⟩

/-- The part of the chart where `e ℓ ≠ ℓ` at every point. -/
def chartPart : Part (chartP S) := ⟨fun _ y ↦ (off y.1.1).Nonzero, fun g y h ↦ by
  change (off (y.1.1.map (pull g.unop))).Nonzero
  rw [← map_off]
  exact Vec.Nonzero.map h g.unop⟩

variable {S} in
/-- The part of the chart maps to the complement of the pole. -/
lemma chartPart_le (V) (b : (chartP S).obj V) (hb : (chartPart S).mem V b) :
    (polePart S).mem V ((chartToPlane S).app V b) := fun x ↦ by
  by_cases hx : ∃ i, x ∈ V.unop.scheme.basicOpen (b.1.2.1.crd i)
  · exact .inl hx
  · refine .inr ?_
    obtain ⟨i, hi⟩ := hb x
    refine ⟨i, (mem_basicOpen_iff_valAt _ x).2 ?_⟩
    have hn := valAt_vec_eq_zero _ x (not_exists.1 hx)
    change valAt x ((off b.1.toPlane.1).crd i) ≠ 0
    rw [← crd_map, map_off]
    have e : b.1.toPlane.1.map (valAt x) = b.1.1.map (valAt x) := by
      have k := congrArg Prod.fst (Tri.toPlane_map (valAt x) b.1)
      exact k.symm.trans (toPlane_of_zero hn)
    rw [e, ← map_off, crd_map]
    exact (mem_basicOpen_iff_valAt _ x).1 hi

/-- *The complement of the pole is locally the pushout of the part `e ℓ ≠ ℓ` of the chart and the
locus `n ≠ 0`.* -/
theorem locSquare_pole : LocSquare (Part.restr (chartIncl S) (chartPart S))
    (((chartPart S).comap (chartIncl S)).ι ≫ chartToPlaneN S)
    (Part.lift ((chartPart S).ι ≫ chartToPlane S) (polePart S) fun V b ↦ chartPart_le V b.1 b.2)
    (Part.lift (planeIncl S) (polePart S) fun _ c x ↦ .inl (c.2.2 x)) := by
  refine (locSquare_plane S).shrink (polePart S) (chartPart S) (fun _ c x ↦ .inl (c.2.2 x))
    chartPart_le fun V y hy ↦ ?_
  let T : Sieve V :=
    { arrows := fun W g ↦ (∃ c, (planeIncl S).app _ c = (planeP S).map g.op y) ∨
        ∃ b, (chartPart S).mem _ b ∧ (chartToPlane S).app _ b = (planeP S).map g.op y
      downward_closed := by
        rintro W Z g (⟨c, hc⟩ | ⟨b, hb, e⟩) h
        · refine .inl ⟨(planeNP S).map h.op c, ?_⟩
          rw [NatTrans.naturality_apply, hc, op_comp, Functor.map_comp_apply]
        · refine .inr ⟨(chartP S).map h.op b, (chartPart S).map _ _ hb, ?_⟩
          rw [NatTrans.naturality_apply, e, op_comp, Functor.map_comp_apply] }
  refine ⟨T, ?_, fun W g hg ↦ hg⟩
  let β : Fun V := Vec.form y.1.2.1 y.1.2.2
  let E := (rootPair β).Ring
  let al : Fun V →+* E := algebraMap _ _
  obtain ⟨d, hd⟩ := exists_rootInv β
  -- the coordinates of `ℓ - e ℓ` over the étale algebra
  let f (i : Fin 6) : E := (off (proj (y.1.1.map al) (y.1.2.1.map al) (y.1.2.2.map al)
    (rootPair β).X d)).crd i
  have hf {T' : Type u} [CommRing T'] (φ : E →+* T') (h : Fun V →+* T') (hφ : φ.comp al = h) (i) :
      φ (f i) = (off (proj (y.1.1.map h) (y.1.2.1.map h) (y.1.2.2.map h)
        (φ (rootPair β).X) (φ d))).crd i := by
    subst hφ
    rw [← crd_map, map_off, map_proj]
    rfl
  let E' (i : Fin 6) : Type u := Localization.Away (f i)
  have et (i) : Algebra.Etale (Fun V) (E' i) := by
    have : Algebra.Etale E (E' i) := Algebra.Etale.of_isLocalizationAway (f i)
    exact Algebra.Etale.comp (Fun V) E (E' i)
  refine nisCover_of_etaleFamily V y.1.2.1.crd E' (fun x ↦ ?_) T (fun W g i hi ↦ ?_)
    fun W g i φ hφ ↦ ?_
  · by_cases hx : ∃ i, x ∈ V.scheme.basicOpen (y.1.2.1.crd i)
    · exact .inl hx
    · obtain ⟨i, hi⟩ := (hy x).resolve_left hx
      obtain ⟨ψ, hψ, h1⟩ := rootPair_one_X β (valAt x)
        (valAt_form_eq_zero _ _ x (not_exists.1 hx))
      have hn := valAt_vec_eq_zero _ x (not_exists.1 hx)
      have hd1 : ψ d = 1 := by
        have k := congrArg ψ hd
        rw [map_mul, map_mul, map_sub, map_mul, h1, map_one, map_ofNat] at k
        linear_combination k
      have hu : IsUnit (ψ (f i)) := by
        refine isUnit_iff_ne_zero.2 ?_
        have pl := y.2.map (valAt x)
        rw [hn] at pl
        rw [hf ψ _ hψ, h1, hd1, hn, proj_of_zero pl, ← map_off, crd_map]
        exact (mem_basicOpen_iff_valAt _ x).1 hi
      refine .inr ⟨i, IsLocalization.Away.lift (f i) hu, ?_⟩
      rw [IsScalarTower.algebraMap_eq (Fun V) E (E' i), ← RingHom.comp_assoc]
      have k : (IsLocalization.Away.lift (f i) hu : E' i →+* _).comp (algebraMap E (E' i)) = ψ :=
        IsLocalization.Away.lift_comp (f i) hu
      rw [k]
      exact hψ
  · refine .inl ⟨⟨y.1.map (pull g), y.2.map (pull g), Vec.nonzero_of_isUnit i ?_⟩, rfl⟩
    change IsUnit ((y.1.2.1.map (pull g)).crd i)
    rwa [crd_map]
  · let φ₀ : E →+* Fun W := φ.comp (algebraMap E (E' i))
    have h₀ : φ₀.comp al = pull g := by
      rw [← hφ, IsScalarTower.algebraMap_eq (Fun V) E (E' i), ← RingHom.comp_assoc]
    have hc := rootPair_hom_X β (pull g) φ₀ h₀
    have hd' : φ₀ d * (φ₀ (rootPair β).X * (2 * φ₀ (rootPair β).X - 1)) = 1 := by
      have k := congrArg φ₀ hd
      rwa [map_mul, map_mul, map_sub, map_mul, map_one, map_ofNat] at k
    obtain ⟨z, hz, e, e'⟩ := exists_chart_of (y := y.1.map (pull g)) (y.2.map (pull g))
      (hc.trans (map_form _ _ _)) hd'
    refine .inr ⟨⟨z, hz⟩, ?_, Subtype.ext e⟩
    refine Vec.nonzero_of_isUnit i ?_
    have u : IsUnit (φ₀ (f i)) := (IsLocalization.Away.algebraMap_isUnit (f i)).map φ
    rw [hf φ₀ _ h₀] at u
    change IsUnit ((off z.1).crd i)
    rw [e']
    exact u

/-! ## The complement of the pole as a homotopy pushout -/

/-- The part of the bundle where `e ℓ ≠ ℓ` at every point. -/
def bundlePart : Part (bundleP S) := ⟨fun _ y ↦ (off y.1.1).Nonzero, fun g y h ↦ by
  change (off (y.1.1.map (pull g.unop))).Nonzero
  rw [← map_off]
  exact Vec.Nonzero.map h g.unop⟩

/-- The inclusion of the part of the chart in that of the bundle, where `n ≠ 0`. -/
def chartPartToBundleN : ((chartPart S).comap (chartIncl S)).pts ⟶
    ((bundlePart S).comap (bundleIncl S)).pts :=
  Part.lift (((chartPart S).comap (chartIncl S)).ι ≫ chartToBundleN S)
    ((bundlePart S).comap (bundleIncl S)) fun _ a ↦ a.2

/-- The inclusion of the part of the chart in that of the bundle. -/
def chartPartToBundle : (chartPart S).pts ⟶ (bundlePart S).pts :=
  Part.restr (chartToBundle S) (bundlePart S)

/-- The square of the bundle over the part `e ℓ ≠ ℓ`. -/
theorem locSquare_bundlePart : LocSquare (Part.restr (chartIncl S) (chartPart S))
    (chartPartToBundleN S) (chartPartToBundle S) (Part.restr (bundleIncl S) (bundlePart S)) :=
  (locSquare_bundle S).restrict (bundlePart S)

/-- The map `(e, n, w') ↦ n` on the part of the bundle. -/
def nBundlePart : ((bundlePart S).comap (bundleIncl S)).pts ⟶ punctP S :=
  ((bundlePart S).comap (bundleIncl S)).ι ≫ nBundle S

/-- The *glued space without the pole*. -/
def gluedPart : Pts S := pushout (Part.restr (bundleIncl S) (bundlePart S)) (nBundlePart S)

/-- The attaching map of the chart. -/
def chartPartToPlaneN : ((chartPart S).comap (chartIncl S)).pts ⟶ planeNP S :=
  ((chartPart S).comap (chartIncl S)).ι ≫ chartToPlaneN S

/-- The pushout of the part of the chart and the locus `n ≠ 0` of the plane. -/
def poleCover : Pts S := pushout (Part.restr (chartIncl S) (chartPart S)) (chartPartToPlaneN S)

/-- The pushout of the part of the chart and `𝔸⁶ ∖ 0`. -/
def poleMiddle : Pts S :=
  pushout (Part.restr (chartIncl S) (chartPart S)) (chartPartToPlaneN S ≫ nMap S)

/-- The map to the complement of the pole. -/
def coverToPole : poleCover S ⟶ (polePart S).pts :=
  pushout.desc _ _ (locSquare_pole S).w

/-- The map that forgets all but `n`. -/
def poleCoverToMiddle : poleCover S ⟶ poleMiddle S :=
  pushout.map _ _ _ _ (𝟙 _) (nMap S) (𝟙 _) rfl rfl

/-- The map to the glued space without the pole. -/
def poleMiddleToGlued : poleMiddle S ⟶ gluedPart S :=
  pushout.map _ _ _ _ (chartPartToBundle S) (𝟙 _) (chartPartToBundleN S)
    (locSquare_bundlePart S).w.symm (Category.comp_id _).symm

variable {S}

/-- *The complement of the pole is A¹-equivalent to the glued space without the pole.* -/
theorem pole_equiv_glued (H : NisnevichLocal S) :
    IsA1Equiv (dis.map (coverToPole S)) ∧ IsA1Equiv (dis.map (poleCoverToMiddle S)) ∧
      IsA1Equiv (dis.map (poleMiddleToGlued S)) :=
  ⟨H _ (locSquare_pole S).isLocBij,
    isA1Equiv_pushoutMap (locSquare_pole S).inj_i (locSquare_pole S).inj_i
      (isA1Equiv_of_isIso (dis.map (𝟙 _))) (isA1Equiv_of_isIso (dis.map (𝟙 _)))
      (isA1Equiv_nMap H) rfl rfl,
    isA1Equiv_pushout_excision H (locSquare_bundlePart S) (nBundlePart S)⟩

end OP2.Symplectic

end AtlasOfSpheres

end
