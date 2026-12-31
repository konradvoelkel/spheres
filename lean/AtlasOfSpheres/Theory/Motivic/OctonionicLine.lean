import AtlasOfSpheres.Theory.Motivic.LinePoints
import AtlasOfSpheres.Theory.Motivic.QuaternionicJoinSquare

/-!
# The octonionic line and the complement of the pole

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Main result: `isA1Equiv_lineToPole`. Over every scheme `S` that satisfies the hypothesis
`NisnevichLocal S`, the inclusion of the octonionic line `linePart S` in the complement
`polePart S` of the pole of the split octonionic plane is an A¹-equivalence.

Both spaces are glued from a chart, a bundle over a quaternionic line or plane, and a space of
vectors `n ≠ 0`. `isA1Equiv_of_rows` compares two such gluings.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-! ## Two spaces glued in the same way -/

section Rows

variable {A B C Y C' B' N : Pts S} {i : A ⟶ B} {q : A ⟶ C} {p : B ⟶ Y} {j : C ⟶ Y}
  {q' : A ⟶ C'} {p' : B ⟶ B'} {j' : C' ⟶ B'} {n : C ⟶ N} {n' : C' ⟶ N}

/-- The map from the cover of `Y` to the glued space is an A¹-equivalence. -/
theorem isA1Equiv_row (H : NisnevichLocal S) (sq : LocSquare i q p j) (sq' : LocSquare i q' p' j')
    (w : q ≫ n = q' ≫ n') (hn : IsA1Equiv (dis.map n)) :
    IsA1Equiv (dis.map (pushout.map i q j' n' p' n q' sq'.w.symm w.symm)) := by
  have m₁ := isA1Equiv_pushoutMap (i := i) (q := q) (i' := i) (q' := q' ≫ n') sq.inj_i sq.inj_i
    (a := 𝟙 A) (b := 𝟙 B) (c := n) (isA1Equiv_of_isIso (dis.map (𝟙 A)))
    (isA1Equiv_of_isIso (dis.map (𝟙 B))) hn ((Category.comp_id _).trans (Category.id_comp _).symm)
    (w.trans (Category.id_comp _).symm)
  have k := m₁.comp (isA1Equiv_pushout_excision H sq' n')
  rw [← Functor.map_comp] at k
  convert k using 2
  refine pushout.hom_ext ?_ ?_ <;> simp

variable {A₀ B₀ C₀ Y₀ C₀' B₀' N₀ : Pts S} {i₀ : A₀ ⟶ B₀} {q₀ : A₀ ⟶ C₀} {p₀ : B₀ ⟶ Y₀}
  {j₀ : C₀ ⟶ Y₀} {q₀' : A₀ ⟶ C₀'} {p₀' : B₀ ⟶ B₀'} {j₀' : C₀' ⟶ B₀'} {n₀ : C₀ ⟶ N₀}
  {n₀' : C₀' ⟶ N₀}

/-- *Comparison of two gluings*: a map `Y₀ ⟶ Y` is an A¹-equivalence if the map of the glued
spaces is one. -/
theorem isA1Equiv_of_rows (H : NisnevichLocal S) (sq : LocSquare i q p j)
    (sq' : LocSquare i q' p' j') (w : q ≫ n = q' ≫ n') (hn : IsA1Equiv (dis.map n))
    (sq₀ : LocSquare i₀ q₀ p₀ j₀) (sq₀' : LocSquare i₀ q₀' p₀' j₀') (w₀ : q₀ ≫ n₀ = q₀' ≫ n₀')
    (hn₀ : IsA1Equiv (dis.map n₀)) {a : A₀ ⟶ A} {b : B₀ ⟶ B} {c : C₀ ⟶ C} {y : Y₀ ⟶ Y}
    {b' : B₀' ⟶ B'} {c' : C₀' ⟶ C'} {m : N₀ ⟶ N} (e₁ : i₀ ≫ b = a ≫ i) (e₂ : q₀ ≫ c = a ≫ q)
    (e₃ : p₀ ≫ y = b ≫ p) (e₄ : j₀ ≫ y = c ≫ j) (e₅ : p₀' ≫ b' = b ≫ p')
    (e₆ : j₀' ≫ b' = c' ≫ j') (e₇ : n₀ ≫ m = c ≫ n) (e₈ : n₀' ≫ m = c' ≫ n')
    (h : IsA1Equiv (dis.map (pushout.map j₀' n₀' j' n' b' m c' e₆.symm e₈.symm))) :
    IsA1Equiv (dis.map y) := by
  have r := isA1Equiv_row H sq sq' w hn
  have r₀ := isA1Equiv_row H sq₀ sq₀' w₀ hn₀
  let P : pushout i₀ q₀ ⟶ pushout i q := pushout.map i₀ q₀ i q b c a e₁.symm e₂.symm
  have hP : IsA1Equiv (dis.map P) := by
    refine .of_postcomp r ?_
    have k := r₀.comp h
    rw [← Functor.map_comp] at k ⊢
    convert k using 2
    refine pushout.hom_ext ?_ ?_
    · simp [P, reassoc_of% e₅]
    · simp [P, reassoc_of% e₇]
  have d : IsA1Equiv (dis.map (pushout.desc p j sq.w)) := H _ sq.isLocBij
  have d₀ : IsA1Equiv (dis.map (pushout.desc p₀ j₀ sq₀.w)) := H _ sq₀.isLocBij
  refine .of_precomp d₀ ?_
  have k := hP.comp d
  rw [← Functor.map_comp] at k ⊢
  convert k using 2
  refine pushout.hom_ext ?_ ?_
  · simp [P, e₃]
  · simp [P, e₄]

/-- `LocSquare.restrict`, with the part of the second corner given up to equality. -/
theorem LocSquare.restrict' (sq : LocSquare i q p j) (R : Part Y) (P : Part B)
    (hP : P = R.comap p) (hq : ∀ V x, (R.comap j).mem V (((P.comap i).ι ≫ q).app V x))
    (hp : ∀ V x, R.mem V ((P.ι ≫ p).app V x)) :
    LocSquare (Part.restr i P) (Part.lift ((P.comap i).ι ≫ q) (R.comap j) hq)
      (Part.lift (P.ι ≫ p) R hp) (Part.restr j R) := by
  subst hP
  exact sq.restrict R

end Rows

namespace OP2.Symplectic

/-! ## Parts of presheaves of triples -/

/-- The triples with a condition that describes a part. -/
def triPart {c d : ∀ V : SmFtSite S, Tri (Fun V) → Prop} {hc hd} (R : Part (triPts c hc))
    (h : ∀ (V : (SmFtSite S)ᵒᵖ) y, d V.unop y → ∃ k : c V.unop y, R.mem V ⟨y, k⟩) :
    triPts d hd ⟶ R.pts where
  app V := TypeCat.ofHom fun y ↦ ⟨⟨y.1, (h V y.1 y.2).choose⟩, (h V y.1 y.2).choose_spec⟩
  naturality _ _ _ := rfl

lemma isA1Equiv_triPart {c d : ∀ V : SmFtSite S, Tri (Fun V) → Prop} {hc hd}
    (R : Part (triPts c hc))
    (h : ∀ (V : (SmFtSite S)ᵒᵖ) y, d V.unop y → ∃ k : c V.unop y, R.mem V ⟨y, k⟩)
    (h' : ∀ (V : (SmFtSite S)ᵒᵖ) y (k : c V.unop y), R.mem V ⟨y, k⟩ → d V.unop y) :
    IsA1Equiv (dis.map (triPart (hd := hd) R h)) := by
  let g : R.pts ⟶ triPts d hd :=
    { app := fun V ↦ TypeCat.ofHom fun y ↦ ⟨y.1.1, h' V _ y.1.2 y.2⟩
      naturality := fun _ _ _ ↦ rfl }
  have : IsIso (triPart (hd := hd) R h) := ⟨g, rfl, rfl⟩
  exact isA1Equiv_of_isIso (dis.map (triPart (hd := hd) R h))

lemma isA1Equiv_triIncl_of_iff {c d : ∀ V : SmFtSite S, Tri (Fun V) → Prop} {hc hd}
    (h : ∀ V y, c V y → d V y) (h' : ∀ V y, d V y → c V y) :
    IsA1Equiv (dis.map (triIncl h : triPts c hc ⟶ triPts d hd)) := by
  have : IsIso (triIncl h : triPts c hc ⟶ triPts d hd) := ⟨triIncl h', rfl, rfl⟩
  exact isA1Equiv_of_isIso (dis.map (triIncl h : triPts c hc ⟶ triPts d hd))

/-! ## The line, glued -/

variable (S)

/-- The part of the bundle over the line. -/
def lineBundlePart : Part (bundleP S) := ⟨fun _ y ↦ OnLine y.1, fun g _ h ↦ h.map (pull g.unop)⟩

/-- The part of the chart over the line. -/
abbrev lineChartPart : Part (chartP S) := (lineBundlePart S).comap (chartToBundle S)

lemma lineChartPart_eq : lineChartPart S = (linePart S).comap (chartToPlane S) := by
  have h : (lineChartPart S).mem = ((linePart S).comap (chartToPlane S)).mem :=
    funext fun V ↦ funext fun x ↦ propext (chart_line_iff x.2).symm
  revert h
  generalize (linePart S).comap (chartToPlane S) = P
  generalize lineChartPart S = P'
  intro h
  cases P
  cases P'
  cases h
  rfl

/-- The chart of the line. -/
def lineChart : (lineChartPart S).pts ⟶ (linePart S).pts :=
  Part.lift ((lineChartPart S).ι ≫ chartToPlane S) (linePart S)
    fun _ x ↦ (chart_line_iff x.1.2).2 x.2

/-- The chart of the line, where `n ≠ 0`. -/
def lineChartN : ((lineChartPart S).comap (chartIncl S)).pts ⟶ lineNP S :=
  Part.lift (((lineChartPart S).comap (chartIncl S)).ι ≫ chartToPlaneN S)
    ((linePart S).comap (planeIncl S)) fun _ x ↦ (chart_line_iff x.1.2.1).2 x.2

/-- The square of the line. -/
theorem locSquare_line : LocSquare (Part.restr (chartIncl S) (lineChartPart S)) (lineChartN S)
    (lineChart S) (Part.restr (planeIncl S) (linePart S)) :=
  (locSquare_plane S).restrict' (linePart S) (lineChartPart S) (lineChartPart_eq S)
    (fun _ x ↦ (chart_line_iff x.1.2.1).2 x.2) fun _ x ↦ (chart_line_iff x.1.2).2 x.2

/-- The map `(e, n, w') ↦ n` over the line. -/
def nLineBundle : ((lineBundlePart S).comap (bundleIncl S)).pts ⟶ vecsP (VCond.nz₀ S) where
  app _ := TypeCat.ofHom fun y ↦
    ⟨(Biv.zero, y.1.1.2.1, Vec.zero), ⟨nzH_of_inK y.1.2.2 y.2.hn, y.2.hn⟩, rfl, rfl⟩
  naturality _ _ g := typ_ext fun _ ↦ Subtype.ext
    (Prod.ext (map_bzero (pull g.unop)).symm (Prod.ext rfl (map_vzero (pull g.unop)).symm))

variable {S}

lemma off_nonzero {V : SmFtSite S} {A : Biv (Fun V)} (h : Biv.act A e₁ = Vec.zero) :
    (off A).Nonzero := by
  have e : off A = e₁ := by
    rw [off, h]
    ext <;> simp only [Vec.lin, e₁, Vec.zero] <;> ring
  rw [e]
  exact Vec.nonzero_of_isUnit 0 isUnit_one

variable (S)

/-- *The inclusion of the octonionic line in the complement of the pole.* -/
def lineToPole : (linePart S).pts ⟶ (polePart S).pts :=
  Part.lift (linePart S).ι (polePart S) fun _ x p ↦ .inr (off_nonzero x.2.h₁ p)

/-- The part of the bundle over the line lies in the part `e ℓ ≠ ℓ`. -/
def lineToBundlePart : (lineBundlePart S).pts ⟶ (bundlePart S).pts :=
  Part.lift (lineBundlePart S).ι (bundlePart S) fun _ x ↦ off_nonzero x.2.h₁

/-- The same, where `n ≠ 0`. -/
def lineToBundlePartN : ((lineBundlePart S).comap (bundleIncl S)).pts ⟶
    ((bundlePart S).comap (bundleIncl S)).pts :=
  Part.lift ((lineBundlePart S).comap (bundleIncl S)).ι ((bundlePart S).comap (bundleIncl S))
    fun _ x ↦ off_nonzero x.2.h₁

/-- The vectors `n ≠ 0` in `H`. -/
def hToPunct : vecsP (VCond.nz₀ S) ⟶ punctP S := triIncl fun _ _ h ↦ ⟨nz_of_inH h.1.1, h.2⟩

/-! ## The glued spaces are equivalent -/

variable {S}

/-- The scaling of `w'`. -/
def scaleW {R : Type u} [CommRing R] (y : Tri R) (t : R) : Tri R := (y.1, y.2.1, Vec.smul t y.2.2)

lemma scaleW_map {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T) (y : Tri R) (t : R) :
    scaleW (y.map f) (f t) = (scaleW y t).map f :=
  Prod.ext rfl (Prod.ext rfl (map_smul' f t _).symm)

lemma scaleW_one {R : Type u} [CommRing R] (y : Tri R) : scaleW y 1 = y :=
  Prod.ext rfl (Prod.ext rfl (smul_one' _))

/-- *A part of a bundle that does not depend on `w'`* is equivalent to its part `w' = 0`. -/
theorem isA1Equiv_triPart_of_scaleW {c d : ∀ V : SmFtSite S, Tri (Fun V) → Prop} {hc hd}
    (R : Part (triPts c hc))
    (h : ∀ (V : (SmFtSite S)ᵒᵖ) y, d V.unop y → ∃ k : c V.unop y, R.mem V ⟨y, k⟩)
    (hw : ∀ V y, d V y → y.2.2 = Vec.zero)
    (hs : ∀ (V : (SmFtSite S)ᵒᵖ) y (k : c V.unop y), R.mem V ⟨y, k⟩ → ∀ t,
      ∃ k : c V.unop (scaleW y t), R.mem V ⟨scaleW y t, k⟩)
    (h₀ : ∀ (V : (SmFtSite S)ᵒᵖ) y (k : c V.unop y), R.mem V ⟨y, k⟩ → d V.unop (scaleW y 0)) :
    IsA1Equiv (dis.map (triPart (hd := hd) R h)) := by
  let e : ∀ V : SmFtSite S, Tri (Fun V) → Prop := fun V y ↦ ∃ k : c V y, R.mem (op V) ⟨y, k⟩
  have he : ∀ {V W : SmFtSite S} (g : W ⟶ V) y, e V y → e W (y.map (pull g)) :=
    fun g y ⟨k, l⟩ ↦ ⟨hc g y k, R.map g.op ⟨y, k⟩ l⟩
  have k₁ : IsA1Equiv (dis.map (triIncl (fun V y l ↦ h (op V) y l) :
      triPts d hd ⟶ triPts e he)) :=
    isA1Equiv_triIncl_of_scale _ scaleW scaleW_map (fun V y t l ↦ hs (op V) y l.1 l.2 t)
      scaleW_one (fun V y l ↦ h₀ (op V) y l.1 l.2) fun V y l ↦
        Prod.ext rfl (Prod.ext rfl ((smul_zero_left _).trans (hw V y l).symm))
  have k₂ : IsA1Equiv (dis.map (triPart (hd := he) R fun _ _ l ↦ l)) :=
    isA1Equiv_triPart R _ fun _ _ k l ↦ ⟨k, l⟩
  have k := k₁.comp k₂
  rwa [← Functor.map_comp] at k

lemma act_scaleW {R : Type u} [CommRing R] {e : Biv R} {w : Vec R} (h : Biv.act e w = Vec.zero)
    (t : R) : Biv.act e (Vec.smul t w) = Vec.zero :=
  (act_smul _ _ _).trans (by rw [h, smul_vzero])

variable (S)

/-- The pairs with `n` in `H`, in the bundle over the line. -/
def pairsToLine : pairsP (VCond.all S).inH ⟶ (lineBundlePart S).pts :=
  triPart (lineBundlePart S) fun V y h ↦
    ⟨⟨h.1.1.proj, h.1.2.1, by rw [h.2]; exact act_vzero _⟩, h.1.1.h₁, h.1.1.h₂, h.1.2.2.2, by
      change y.2.2.inK = _
      rw [h.2]
      rfl⟩

/-- The pairs with `n ≠ 0` in `H`, in the bundle over the line. -/
def pairsToLineN : pairsP (VCond.nz₀ S) ⟶ ((lineBundlePart S).comap (bundleIncl S)).pts :=
  triPart ((lineBundlePart S).comap (bundleIncl S)) fun V y h ↦
    ⟨⟨⟨h.1.1.proj, h.1.2.1, by rw [h.2]; exact act_vzero _⟩, nz_of_inH h.1.2.2.1⟩,
      h.1.1.h₁, h.1.1.h₂, h.1.2.2.2, by
      change y.2.2.inK = _
      rw [h.2]
      rfl⟩

variable {S}

theorem isA1Equiv_pairsToLine : IsA1Equiv (dis.map (pairsToLine S)) :=
  isA1Equiv_triPart_of_scaleW _ _ (fun _ _ h ↦ h.2)
    (fun _ _ k l t ↦ ⟨⟨k.proj, k.act_n, act_scaleW k.act_w t⟩, l.h₁, l.h₂, l.hn,
      (inK_smul _ _).trans ((congrArg (Vec.smul t) l.hw).trans (smul_vzero t))⟩)
    fun _ _ k l ↦ ⟨⟨⟨k.proj, l.h₁, l.h₂, act_vzero _, act_vzero _⟩, k.act_n, trivial, l.hn⟩,
      smul_zero_left _⟩

theorem isA1Equiv_pairsToLineN : IsA1Equiv (dis.map (pairsToLineN S)) :=
  isA1Equiv_triPart_of_scaleW _ _ (fun _ _ h ↦ h.2)
    (fun _ _ k l t ↦ ⟨⟨⟨k.1.proj, k.1.act_n, act_scaleW k.1.act_w t⟩, k.2⟩, l.h₁, l.h₂, l.hn,
      (inK_smul _ _).trans ((congrArg (Vec.smul t) l.hw).trans (smul_vzero t))⟩)
    fun _ _ k l ↦ ⟨⟨⟨k.1.proj, l.h₁, l.h₂, act_vzero _, act_vzero _⟩, k.1.act_n,
      nzH_of_inK k.2 l.hn, l.hn⟩, smul_zero_left _⟩

variable (S)

/-- The pairs over the line, as in `isA1Equiv_lineToY`. -/
def pairsToLineP : pairsP (VCond.all S) ⟶ lineP (VecCond.all S) :=
  triIncl fun _ _ h ↦ ⟨⟨h.1.1, h.1.2⟩, h.2⟩

/-- The same, where `n ≠ 0`. -/
def pairsToLinePN : pairsP (VCond.nz S) ⟶ lineP (VecCond.nonzero S) :=
  triIncl fun _ _ h ↦ ⟨⟨h.1.1, h.1.2⟩, h.2⟩

/-- The pairs with `e ℓ ≠ ℓ`, in the bundle. -/
def yToBundle : yP (VecCond.all S) ⟶ (bundlePart S).pts :=
  triPart (bundlePart S) fun V y h ↦
    ⟨⟨h.1.1, h.1.2.2, by rw [h.2.2]; exact act_vzero _⟩, h.1.2.1⟩

/-- The same, where `n ≠ 0`. -/
def yToBundleN : yP (VecCond.nonzero S) ⟶ ((bundlePart S).comap (bundleIncl S)).pts :=
  triPart ((bundlePart S).comap (bundleIncl S)) fun V y h ↦
    ⟨⟨⟨h.1.1, h.1.2.2, by rw [h.2.2]; exact act_vzero _⟩, h.2.1⟩, h.1.2.1⟩

/-- The pairs over the line, in the bundle over the plane. -/
def pairsToBundle : pairsP (VCond.all S) ⟶ (bundlePart S).pts :=
  pairsToLineP S ≫ lineToY (VecCond.all S) ≫ yToBundle S

/-- The same, where `n ≠ 0`. -/
def pairsToBundleN : pairsP (VCond.nz S) ⟶ ((bundlePart S).comap (bundleIncl S)).pts :=
  pairsToLinePN S ≫ lineToY (VecCond.nonzero S) ≫ yToBundleN S

/-- The vectors `n ≠ 0`. -/
def vecsToPunct : vecsP (VCond.nz S) ⟶ punctP S := triIncl fun _ _ h ↦ h

variable {S}

theorem isA1Equiv_pairsToBundle (H : NisnevichLocal S) :
    IsA1Equiv (dis.map (pairsToBundle S)) := by
  rw [pairsToBundle, Functor.map_comp, Functor.map_comp]
  refine IsA1Equiv.comp ?_ ((isA1Equiv_lineToY H _).comp ?_)
  · exact isA1Equiv_triIncl_of_iff _ fun _ _ h ↦ ⟨⟨h.1.1, h.1.2⟩, h.2⟩
  · exact isA1Equiv_triPart_of_scaleW _ _ (fun _ _ h ↦ h.2.2)
      (fun _ _ k l t ↦ ⟨⟨k.proj, k.act_n, act_scaleW k.act_w t⟩, l⟩)
      fun _ _ k l ↦ ⟨⟨k.proj, l, k.act_n⟩, trivial, smul_zero_left _⟩

theorem isA1Equiv_pairsToBundleN (H : NisnevichLocal S) :
    IsA1Equiv (dis.map (pairsToBundleN S)) := by
  rw [pairsToBundleN, Functor.map_comp, Functor.map_comp]
  refine IsA1Equiv.comp ?_ ((isA1Equiv_lineToY H _).comp ?_)
  · exact isA1Equiv_triIncl_of_iff _ fun _ _ h ↦ ⟨⟨h.1.1, h.1.2⟩, h.2⟩
  · exact isA1Equiv_triPart_of_scaleW _ _ (fun _ _ h ↦ h.2.2)
      (fun _ _ k l t ↦ ⟨⟨⟨k.1.proj, k.1.act_n, act_scaleW k.1.act_w t⟩, k.2⟩, l⟩)
      fun _ _ k l ↦ ⟨⟨k.1.proj, l, k.1.act_n⟩, k.2, smul_zero_left _⟩

theorem isA1Equiv_vecsToPunct : IsA1Equiv (dis.map (vecsToPunct S)) :=
  isA1Equiv_triIncl_of_iff _ fun _ _ h ↦ h

end OP2.Symplectic

/-- Comparison of two maps of pushouts along equivalences of the sources and targets. -/
theorem isA1Equiv_pushout_square {A₁ B₁ C₁ A₂ B₂ C₂ A₃ B₃ C₃ A₄ B₄ C₄ : Pts S}
    {i₁ : A₁ ⟶ B₁} {q₁ : A₁ ⟶ C₁} {i₂ : A₂ ⟶ B₂} {q₂ : A₂ ⟶ C₂} {i₃ : A₃ ⟶ B₃} {q₃ : A₃ ⟶ C₃}
    {i₄ : A₄ ⟶ B₄} {q₄ : A₄ ⟶ C₄} (h₁ : ∀ V, Function.Injective (i₁.app V))
    (h₂ : ∀ V, Function.Injective (i₂.app V)) (h₃ : ∀ V, Function.Injective (i₃.app V))
    (h₄ : ∀ V, Function.Injective (i₄.app V))
    {a : A₁ ⟶ A₂} {b : B₁ ⟶ B₂} {c : C₁ ⟶ C₂} (u : i₁ ≫ b = a ≫ i₂) (v : q₁ ≫ c = a ≫ q₂)
    {a' : A₃ ⟶ A₄} {b' : B₃ ⟶ B₄} {c' : C₃ ⟶ C₄} (u' : i₃ ≫ b' = a' ≫ i₄) (v' : q₃ ≫ c' = a' ≫ q₄)
    {r : A₁ ⟶ A₃} {s : B₁ ⟶ B₃} {t : C₁ ⟶ C₃} (x : i₁ ≫ s = r ≫ i₃) (y : q₁ ≫ t = r ≫ q₃)
    {r' : A₂ ⟶ A₄} {s' : B₂ ⟶ B₄} {t' : C₂ ⟶ C₄} (x' : i₂ ≫ s' = r' ≫ i₄) (y' : q₂ ≫ t' = r' ≫ q₄)
    (es : b ≫ s' = s ≫ b') (et : c ≫ t' = t ≫ c')
    (hr : IsA1Equiv (dis.map r)) (hs : IsA1Equiv (dis.map s)) (ht : IsA1Equiv (dis.map t))
    (hr' : IsA1Equiv (dis.map r')) (hs' : IsA1Equiv (dis.map s')) (ht' : IsA1Equiv (dis.map t'))
    (h : IsA1Equiv (dis.map (pushout.map i₁ q₁ i₂ q₂ b c a u.symm v.symm))) :
    IsA1Equiv (dis.map (pushout.map i₃ q₃ i₄ q₄ b' c' a' u'.symm v'.symm)) := by
  have m := isA1Equiv_pushoutMap h₁ h₃ hr hs ht x y
  have m' := isA1Equiv_pushoutMap h₂ h₄ hr' hs' ht' x' y'
  refine .of_precomp m ?_
  have k := h.comp m'
  rw [← Functor.map_comp] at k ⊢
  convert k using 2
  refine pushout.hom_ext ?_ ?_
  · simp [reassoc_of% es]
  · simp [reassoc_of% et]

namespace OP2.Symplectic

/-- The inclusion of the locus `n ≠ 0` of the bundle over the line. -/
def lineBundleIncl : ((lineBundlePart S).comap (bundleIncl S)).pts ⟶ (lineBundlePart S).pts :=
  Part.restr (bundleIncl S) (lineBundlePart S)

/-- The inclusion of the locus `n ≠ 0` of the part of the bundle. -/
def bundlePartIncl : ((bundlePart S).comap (bundleIncl S)).pts ⟶ (bundlePart S).pts :=
  Part.restr (bundleIncl S) (bundlePart S)

lemma lineBundleIncl_injective (V) : Function.Injective ((lineBundleIncl (S := S)).app V) :=
  fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun t ↦ t.1.1) h))

lemma bundlePartIncl_injective (V) : Function.Injective ((bundlePartIncl (S := S)).app V) :=
  fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun t ↦ t.1.1) h))

lemma glued_w₁ : lineBundleIncl ≫ lineToBundlePart S = lineToBundlePartN S ≫ bundlePartIncl := rfl

lemma glued_w₂ : nLineBundle S ≫ hToPunct S = lineToBundlePartN S ≫ nBundlePart S := rfl

lemma glued_w₃ : pairsNz₀ S ≫ pairsToLine S = pairsToLineN S ≫ lineBundleIncl := rfl

lemma glued_w₄ : toVec (VCond.nz₀ S) ≫ 𝟙 _ = pairsToLineN S ≫ nLineBundle S := rfl

lemma glued_w₅ : pairsNz S ≫ pairsToBundle S = pairsToBundleN S ≫ bundlePartIncl := rfl

lemma glued_w₆ : toVec (VCond.nz S) ≫ vecsToPunct S = pairsToBundleN S ≫ nBundlePart S := rfl

lemma glued_w₇ : pairsInH S ≫ pairsToBundle S = pairsToLine S ≫ lineToBundlePart S := rfl

lemma glued_w₈ : hIncl S ≫ vecsToPunct S = 𝟙 _ ≫ hToPunct S := rfl

/-- *The glued spaces of the line and of the plane without the pole are A¹-equivalent.* -/
theorem isA1Equiv_gluedLine (H : NisnevichLocal S) :
    IsA1Equiv (dis.map (pushout.map lineBundleIncl (nLineBundle S) bundlePartIncl (nBundlePart S)
      (lineToBundlePart S) (hToPunct S) (lineToBundlePartN S) glued_w₁.symm glued_w₂.symm)) := by
  have h : IsA1Equiv (dis.map (pushout.map (pairsNz₀ S) (toVec (VCond.nz₀ S)) (pairsNz S)
    (toVec (VCond.nz S)) (pairsInH S) (hIncl S) (joinIncl S) pairsNz_w.symm joinIncl_w)) :=
    isA1Equiv_joinGlued H
  exact isA1Equiv_pushout_square pairsNz₀_injective pairsNz_injective lineBundleIncl_injective
    bundlePartIncl_injective pairsNz_w joinIncl_w.symm glued_w₁ glued_w₂ glued_w₃ glued_w₄ glued_w₅
    glued_w₆ glued_w₇ glued_w₈ isA1Equiv_pairsToLineN isA1Equiv_pairsToLine
    (isA1Equiv_of_isIso (dis.map (𝟙 _))) (isA1Equiv_pairsToBundleN H) (isA1Equiv_pairsToBundle H)
    isA1Equiv_vecsToPunct h

/-- *The octonionic line is A¹-equivalent to the complement of the pole.* -/
theorem isA1Equiv_lineToPole (H : NisnevichLocal S) : IsA1Equiv (dis.map (lineToPole S)) :=
  isA1Equiv_of_rows H (locSquare_pole S) (locSquare_bundlePart S) (n := nMap S)
    (n' := nBundlePart S) rfl (isA1Equiv_nMap H) (locSquare_line S)
    ((locSquare_bundle S).restrict (lineBundlePart S)) (n₀ := nMapLine S) (n₀' := nLineBundle S)
    rfl (isA1Equiv_nMapLine H)
    (a := Part.lift ((lineChartPart S).comap (chartIncl S)).ι ((chartPart S).comap (chartIncl S))
      fun _ x ↦ off_nonzero x.2.h₁)
    (b := Part.lift (lineChartPart S).ι (chartPart S) fun _ x ↦ off_nonzero x.2.h₁)
    (c := ((linePart S).comap (planeIncl S)).ι) (b' := lineToBundlePart S)
    (c' := lineToBundlePartN S) (m := hToPunct S) rfl rfl rfl rfl rfl rfl rfl rfl
    (isA1Equiv_gluedLine H)

end OP2.Symplectic

end AtlasOfSpheres

end
