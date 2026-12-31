import AtlasOfSpheres.Theory.Motivic.SplitCayleyPlaneModel

/-!
# The cofibre of `OP² ∖ A ⟶ OP²` is that of `𝔸¹⁶ ∖ 𝔸⁸ ⟶ 𝔸¹⁶`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Over a field `k`, `OP2.a1Iso_cofib`: in the A¹-homotopy category the reduced cone of
$`U = \mathbb{OP}^2 \setminus A \to \mathbb{OP}^2` is the cofibre of
$`\mathbb{A}^{16} \setminus \mathbb{A}^8 \to \mathbb{A}^{16}`, by two Zariski excisions: the plane
is covered by `U` and the chart `d 0 ≠ 0`, and `𝔸¹⁶` by the complement of `A = 𝔸⁸` and the same
chart. Homotopy purity is not used.

## Generality

Every field; the points of the plane and of `𝔸¹⁶` over every commutative ring.

## References

None was read for this file.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TauCeti
open AtlasOfSpheres.Steinberg (Fun pull away awayι awayLift awayLift_ι away_ext
  isUnit_pull_awayι interLift interLift_wu interLift_wv)

noncomputable section

namespace AtlasOfSpheres

variable {k : Type u} [Field k]

/-! ## Invertibility of functions at a point -/

/-- The functions on `X` that are not invertible at the point `x`. -/
def pointIdeal {X : Scheme.{u}} (x : X) : Ideal Γ(X, ⊤) :=
  (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).comap
    (X.presheaf.germ ⊤ x trivial).hom

lemma mem_basicOpen_iff_notMem {X : Scheme.{u}} (x : X) (f : Γ(X, ⊤)) :
    x ∈ X.basicOpen f ↔ f ∉ pointIdeal x := by
  rw [X.mem_basicOpen f x trivial, pointIdeal, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, not_not]

lemma one_notMem_pointIdeal {X : Scheme.{u}} (x : X) : (1 : Γ(X, ⊤)) ∉ pointIdeal x :=
  (mem_basicOpen_iff_notMem x 1).1 (by
    rw [Scheme.basicOpen_of_isUnit X isUnit_one]
    trivial)

lemma exists_mem_basicOpen_iff {X : Scheme.{u}} (x : X) {ι : Type*} (a : ι → Γ(X, ⊤)) :
    (∃ i, x ∈ X.basicOpen (a i)) ↔ ¬ Set.range a ⊆ pointIdeal x := by
  simp only [mem_basicOpen_iff_notMem, Set.range_subset_iff, not_forall]
  rfl

/-! ## The square of an open given by functions and a basic open -/

/-- The distinguished square of the open where one of the `a i` is invertible and the open where
`f` is invertible, when these cover. -/
def opensSquare {ι : Type*} (X : SmFtSite (specBase k)) (a : ι → Fun X) (f : Fun X)
    (h : ∀ x : X.scheme, f ∉ pointIdeal x ∨ ¬ Set.range a ⊆ pointIdeal x) :
    SmFtSite.DistSquare (specBase k) :=
  let Q := TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.ofZariski
    (⨆ i, X.scheme.basicOpen (a i) : X.scheme.Opens) (X.scheme.basicOpen f) (by
      refine top_le_iff.1 fun x _ ↦ ?_
      rcases h x with hf | ha
      · exact TopologicalSpace.Opens.mem_sup.2 (.inr ((mem_basicOpen_iff_notMem x f).2 hf))
      · exact TopologicalSpace.Opens.mem_sup.2 (.inl (TopologicalSpace.Opens.mem_iSup.2
          ((exists_mem_basicOpen_iff x a).2 ha))))
  haveI : CompactSpace Q.U := inferInstanceAs (CompactSpace (openSite X a).scheme)
  haveI : CompactSpace Q.V := inferInstanceAs (CompactSpace (away X f).scheme)
  haveI : Q.V.IsSeparated := inferInstanceAs ((away X f).scheme.IsSeparated)
  haveI : Q.U.IsSeparated := inferInstanceAs ((openSite X a).scheme.IsSeparated)
  haveI : QuasiCompact Q.j := quasiCompact_of_compactSpace _
  haveI : CompactSpace (Limits.pullback (C := Scheme.{u}) Q.j Q.p) :=
    QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.snd (C := Scheme.{u}) Q.j Q.p)
  { X := X, Q := Q }

instance {ι : Type*} (X : SmFtSite (specBase k)) (a : ι → Fun X) (f : Fun X)
    (h : ∀ x : X.scheme, f ∉ pointIdeal x ∨ ¬ Set.range a ⊆ pointIdeal x) :
    IsOpenImmersion (opensSquare X a f h).p.hom.left :=
  inferInstanceAs (IsOpenImmersion (X.scheme.basicOpen f).ι)

/-- The function on `specSite k R` of an element of `R`. -/
def fn {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] (r : R) :
    Fun (specSite k R) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r

lemma pull_fn {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]
    {V : SmFtSite (specBase k)} (g : V ⟶ specSite k R) (r : R) :
    pull g (fn r) = (homSpecSite V g).1 r := rfl

namespace OP2

/-! ## The points of the plane and of `𝔸¹⁶` -/

section Points

variable {k : Type u} [CommRing k]

variable (k) in
/-- The plane, as an object of the site. -/
abbrev plane : SmFtSite (specBase k) := specSite k (Coord k)

variable (k) in
/-- `𝔸¹⁶`, as an object of the site. -/
abbrev space16 : SmFtSite (specBase k) := specSite k (ChartPoly k)

variable {V W : SmFtSite (specBase k)}

/-- The point of the Albert algebra of a map to the plane. -/
def planePt (h : V ⟶ plane k) : AlbertAlgebra (Fun V) :=
  OP2.map (homSpecSite V h).1 (generic k)

lemma isRankOne_planePt (h : V ⟶ plane k) : IsRankOne (planePt h) := (isRankOne_generic k).map _

lemma planePt_comp (g : W ⟶ V) (h : V ⟶ plane k) :
    planePt (g ≫ h) = OP2.map (pull g) (planePt h) :=
  AlbertAlgebra.ext rfl (funext fun _ ↦ rfl)

/-- The map to the plane of a point. -/
def planeLift (A : AlbertAlgebra (Fun V)) (hA : IsRankOne A) : V ⟶ plane k :=
  letI := (structureMap V).toAlgebra
  let φ := (homCoord (k := k) (R := Fun V)).symm ⟨A, hA⟩
  (homSpecSite V).symm ⟨φ.toRingHom, RingHom.ext fun r ↦ φ.commutes r⟩

lemma planePt_planeLift (A : AlbertAlgebra (Fun V)) (hA : IsRankOne A) :
    planePt (planeLift (k := k) A hA) = A := by
  letI := (structureMap (k := k) V).toAlgebra
  rw [planePt, planeLift, Equiv.apply_symm_apply]
  exact congrArg Subtype.val ((homCoord (k := k) (R := Fun V)).apply_symm_apply ⟨A, hA⟩)

lemma planePt_injective {h h' : V ⟶ plane k} (e : planePt h = planePt h') : h = h' := by
  letI := (structureMap (k := k) V).toAlgebra
  let φ (g : V ⟶ plane k) : Coord k →ₐ[k] Fun V :=
    { (homSpecSite V g).1 with
      commutes' := fun r ↦ RingHom.congr_fun (homSpecSite V g).2 r }
  have : φ h = φ h' := (homCoord (k := k) (R := Fun V)).injective (Subtype.ext e)
  exact (homSpecSite V).injective (Subtype.ext (congrArg AlgHom.toRingHom this))

/-- The coordinates of a map to `𝔸¹⁶`. -/
def spacePt (h : V ⟶ space16 k) : Fin 2 × Fin 8 → Fun V := fun p ↦ (homSpecSite V h).1 (MvPolynomial.X p)

lemma spacePt_comp (g : W ⟶ V) (h : V ⟶ space16 k) : spacePt (g ≫ h) = pull g ∘ spacePt h := rfl

/-- The map to `𝔸¹⁶` with the given coordinates. -/
def spaceLift (v : Fin 2 × Fin 8 → Fun V) : V ⟶ space16 k :=
  letI := (structureMap (k := k) V).toAlgebra
  let φ : ChartPoly k →ₐ[k] Fun V := MvPolynomial.aeval v
  (homSpecSite V).symm ⟨φ.toRingHom, RingHom.ext fun r ↦ φ.commutes r⟩

lemma spacePt_spaceLift (v : Fin 2 × Fin 8 → Fun V) : spacePt (spaceLift (k := k) v) = v := by
  letI := (structureMap (k := k) V).toAlgebra
  funext p
  rw [spacePt, spaceLift, Equiv.apply_symm_apply]
  exact MvPolynomial.aeval_X _ _

lemma spacePt_injective {h h' : V ⟶ space16 k} (e : spacePt h = spacePt h') : h = h' := by
  refine (homSpecSite V).injective (Subtype.ext (MvPolynomial.ringHom_ext (fun r ↦ ?_)
    fun p ↦ congrFun e p))
  exact (RingHom.congr_fun (homSpecSite V h).2 r).trans
    (RingHom.congr_fun (homSpecSite V h').2 r).symm

end Points

variable {V W : SmFtSite (specBase k)}

/-- The two octonions of a point of `𝔸¹⁶`. -/
def octs {R : Type*} [CommRing R] (v : Fin 2 × Fin 8 → R) (i : Fin 2) : Octonion R :=
  octOf fun j ↦ v (i, j)

lemma pull_chartFun (h : V ⟶ space16 k) :
    pull h (fn (chartFun k)) =
      1 + Octonion.norm (octs (spacePt h) 0) + Octonion.norm (octs (spacePt h) 1) := by
  have e (i : Fin 2) : Octonion.map (homSpecSite V h).1 (chartY k i) = octs (spacePt h) i := by
    rw [chartY, map_octOf]
    rfl
  rw [pull_fn, chartFun, map_add, map_add, map_one, ← norm_map, ← norm_map, e, e]

/-! ## The two squares -/

/-- The nine functions that cut out `A`. -/
def gen9 {R : Type*} [CommRing R] (A : AlbertAlgebra R) : Fin 9 → R :=
  ![A.diag 0 - 1, (A.offDiag 1).b, (A.offDiag 1).w 0, (A.offDiag 1).w 1, (A.offDiag 1).w 2,
    (A.offDiag 2).b, (A.offDiag 2).w 0, (A.offDiag 2).w 1, (A.offDiag 2).w 2]

/-- The eight coordinates of `𝔸¹⁶` that cut out `A` in the chart. -/
def lin8 {R : Type*} [CommRing R] (y : Fin 2 → Octonion R) : Fin 8 → R :=
  ![(y 0).b, (y 0).w 0, (y 0).w 1, (y 0).w 2, (y 1).b, (y 1).w 0, (y 1).w 1, (y 1).w 2]

lemma range_gen9 {R : Type*} [CommRing R] (A : AlbertAlgebra R) :
    Set.range (gen9 A) = aGenerators A := by
  simp only [gen9, aGenerators, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union]

lemma gen9_map {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (A : AlbertAlgebra R) :
    gen9 (OP2.map f A) = f ∘ gen9 A := by
  funext i
  fin_cases i
  · exact (f.map_sub _ _).trans (congrArg _ f.map_one) |>.symm
  all_goals rfl

lemma lin8_map {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) (y : Fin 2 → Octonion R) :
    lin8 (fun i ↦ Octonion.map f (y i)) = f ∘ lin8 y := by
  funext i
  fin_cases i <;> rfl

lemma gen9_chart {R : Type*} [CommRing R] (y : Fin 2 → Octonion R) (t : R) :
    gen9 (chart (y 0) (y 1) t) = Fin.cons (t - 1) fun i ↦ t * lin8 y i := by
  funext i
  fin_cases i <;> rfl

lemma norm_mem_of_lin8 {R : Type*} [CommRing R] {I : Ideal R} {y : Fin 2 → Octonion R}
    (h : Set.range (lin8 y) ⊆ I) :
    Octonion.norm (y 0) ∈ I ∧ Octonion.norm (y 1) ∈ I := by
  have m (i : Fin 8) : lin8 y i ∈ I := h ⟨i, rfl⟩
  have key (x : Octonion R) (hb : x.b ∈ I) (hw : ∀ j, x.w j ∈ I) : Octonion.norm x ∈ I := by
    rw [Octonion.norm_def]
    exact sub_mem (I.mul_mem_left _ hb) (I.sum_mem fun j _ ↦ I.mul_mem_left _ (hw j))
  refine ⟨key _ (m 0) fun j ↦ ?_, key _ (m 4) fun j ↦ ?_⟩ <;> fin_cases j
  exacts [m 1, m 2, m 3, m 5, m 6, m 7]

/-- On the chart, the functions of `A` vanish at a point if and only if the eight coordinates do. -/
lemma gen9_chart_subset_iff {R : Type*} [CommRing R] (I : Ideal R) (y : Fin 2 → Octonion R)
    (t : R) (ht : t * (1 + Octonion.norm (y 0) + Octonion.norm (y 1)) = 1) :
    Set.range (gen9 (chart (y 0) (y 1) t)) ⊆ I ↔ Set.range (lin8 y) ⊆ I := by
  rw [gen9_chart, Fin.range_cons]
  constructor
  · rintro h _ ⟨i, rfl⟩
    have hi : t * lin8 y i ∈ I := h (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have e : lin8 y i = (1 + Octonion.norm (y 0) + Octonion.norm (y 1)) * (t * lin8 y i) := by
      linear_combination (-lin8 y i) * ht
    rw [e]
    exact I.mul_mem_left _ hi
  · intro h
    have hN := norm_mem_of_lin8 h
    refine Set.insert_subset ?_ ?_
    · have e : t - 1 = -t * (Octonion.norm (y 0) + Octonion.norm (y 1)) := by
        linear_combination ht
      rw [e]
      exact I.mul_mem_left _ (add_mem hN.1 hN.2)
    · rintro _ ⟨i, rfl⟩
      exact I.mul_mem_left _ (h ⟨i, rfl⟩)

variable (k)

/-- The functions of `A` on the plane. -/
def fnU : Fin 9 → Fun (plane k) := fun i ↦ fn (gen9 (generic k) i)

/-- The eight coordinates, as functions on `𝔸¹⁶`. -/
def fnU' : Fin 8 → Fun (space16 k) := fun i ↦ fn (lin8 (chartY k) i)

variable {k}

lemma pull_fnU (h : V ⟶ plane k) : pull h ∘ fnU k = gen9 (planePt h) :=
  (gen9_map (homSpecSite V h).1 (generic k)).symm

lemma pull_fnU' (h : V ⟶ space16 k) : pull h ∘ fnU' k = lin8 (octs (spacePt h)) := by
  have e : (fun i ↦ Octonion.map (homSpecSite V h).1 (chartY k i)) = octs (spacePt h) := by
    funext i
    rw [chartY, map_octOf]
    rfl
  rw [← e, lin8_map]
  rfl

variable (k)

/-- The square of `U` and the chart `d 0 ≠ 0`, which cover the plane. -/
def square₁ : SmFtSite.DistSquare (specBase k) :=
  opensSquare (plane k) (fnU k) (fn ((generic k).diag 0)) fun x ↦ by
    by_contra h
    rw [not_or, not_not, not_not] at h
    refine one_notMem_pointIdeal x ?_
    have h₁ : fnU k 0 ∈ pointIdeal x := h.2 ⟨0, rfl⟩
    have e : (1 : Fun (plane k)) = fn ((generic k).diag 0) - fnU k 0 := by
      change (1 : Fun (plane k)) = (Scheme.ΓSpecIso (CommRingCat.of (Coord k))).inv.hom _ -
        (Scheme.ΓSpecIso (CommRingCat.of (Coord k))).inv.hom ((generic k).diag 0 - 1)
      rw [map_sub, map_one, sub_sub_cancel]
      rfl
    rw [e]
    exact sub_mem h.1 h₁

/-- The square of the complement of `A` and the chart, which cover `𝔸¹⁶`. -/
def square₂ : SmFtSite.DistSquare (specBase k) :=
  opensSquare (space16 k) (fnU' k) (fn (chartFun k)) fun x ↦ by
    by_contra h
    rw [not_or, not_not, not_not] at h
    refine one_notMem_pointIdeal x ?_
    let y : Fin 2 → Octonion (Fun (space16 k)) := fun i ↦
      Octonion.map (Scheme.ΓSpecIso (CommRingCat.of (ChartPoly k))).inv.hom (chartY k i)
    have hy : Set.range (lin8 y) ⊆ pointIdeal x := by
      rw [show lin8 y = fnU' k from lin8_map _ _]
      exact h.2
    have hN := norm_mem_of_lin8 hy
    have e : fn (chartFun k) = 1 + Octonion.norm (y 0) + Octonion.norm (y 1) := by
      change (Scheme.ΓSpecIso (CommRingCat.of (ChartPoly k))).inv.hom (chartFun k) = _
      rw [chartFun, map_add, map_add, map_one, ← norm_map, ← norm_map]
      rfl
    have e₁ : (1 : Fun (space16 k)) =
        fn (chartFun k) - (Octonion.norm (y 0) + Octonion.norm (y 1)) := by
      rw [e]
      ring
    rw [e₁]
    exact sub_mem h.1 (add_mem hN.1 hN.2)

variable {k}

/-! ## The two charts are the same scheme -/

variable (k) in
/-- The chart in `𝔸¹⁶`. -/
abbrev chart' : SmFtSite (specBase k) := away (space16 k) (fn (chartFun k))

variable (k) in
/-- The chart `d 0 ≠ 0` of the plane. -/
abbrev chartP : SmFtSite (specBase k) := away (plane k) (fn ((generic k).diag 0))

variable (k) in
/-- The inclusion of the chart into `𝔸¹⁶`. -/
abbrev ι' : chart' k ⟶ space16 k := awayι _ _

variable (k) in
/-- The inclusion of the chart into the plane. -/
abbrev ιP : chartP k ⟶ plane k := awayι _ _

/-- The data of the chart on `chart' k`: the point of `𝔸¹⁶`, and the inverse of
`1 + N y₁ + N y₂`. -/
lemma exists_toChart :
    ∃ (g : chart' k ⟶ chartP k) (t : Fun (chart' k)),
      t * (1 + Octonion.norm (octs (spacePt (ι' k)) 0) +
        Octonion.norm (octs (spacePt (ι' k)) 1)) = 1 ∧
      planePt (g ≫ ιP k) = chart (octs (spacePt (ι' k)) 0) (octs (spacePt (ι' k)) 1) t := by
  have hu : IsUnit (1 + Octonion.norm (octs (spacePt (ι' k)) 0) +
      Octonion.norm (octs (spacePt (ι' k)) 1)) := by
    rw [← pull_chartFun]
    exact isUnit_pull_awayι _ _
  obtain ⟨t, ht⟩ := hu.exists_left_inv
  let h : chart' k ⟶ plane k := planeLift _ (isRankOne_chart ht)
  have hh : planePt h = chart (octs (spacePt (ι' k)) 0) (octs (spacePt (ι' k)) 1) t :=
    planePt_planeLift _ _
  have hd : IsUnit (pull h (fn ((generic k).diag 0))) := by
    have e : pull h (fn ((generic k).diag 0)) = t := congrArg (fun A ↦ A.diag 0) hh
    rw [e]
    exact IsUnit.of_mul_eq_one _ ht
  exact ⟨awayLift h _ hd, t, ht, by rw [awayLift_ι]; exact hh⟩

/-- The data of the chart on `chartP k`. -/
lemma exists_ofChart :
    ∃ (g : chartP k ⟶ chart' k) (u : Fun (chartP k)), u * (planePt (ιP k)).diag 0 = 1 ∧
      ∀ i : Fin 2, octs (spacePt (g ≫ ι' k)) i = u • (planePt (ιP k)).offDiag i.succ := by
  have hd : IsUnit ((planePt (ιP k)).diag 0) := isUnit_pull_awayι _ _
  obtain ⟨u, hu⟩ := hd.exists_left_inv
  let h : chartP k ⟶ space16 k :=
    spaceLift fun p ↦ octCoords (u • (planePt (ιP k)).offDiag p.1.succ) p.2
  have hh (i : Fin 2) : octs (spacePt h) i = u • (planePt (ιP k)).offDiag i.succ := by
    rw [octs, spacePt_spaceLift]
    exact octOf_octCoords _
  have hf : IsUnit (pull h (fn (chartFun k))) := by
    rw [pull_chartFun, hh, hh]
    exact IsUnit.of_mul_eq_one_right _ (chart_surj (isRankOne_planePt _) u hu).2
  exact ⟨awayLift h _ hf, u, hu, fun i ↦ by rw [awayLift_ι]; exact hh i⟩

/-- *The chart of `𝔸¹⁶` is the chart `d 0 ≠ 0` of the plane.* -/
lemma exists_chartIso :
    ∃ e : chart' k ≅ chartP k, ∃ t : Fun (chart' k),
      t * (1 + Octonion.norm (octs (spacePt (ι' k)) 0) +
        Octonion.norm (octs (spacePt (ι' k)) 1)) = 1 ∧
      planePt (e.hom ≫ ιP k) =
        chart (octs (spacePt (ι' k)) 0) (octs (spacePt (ι' k)) 1) t := by
  obtain ⟨g, t, ht, hg⟩ := exists_toChart (k := k)
  obtain ⟨f, u, hu, hf⟩ := exists_ofChart (k := k)
  refine ⟨⟨g, f, away_ext ?_, away_ext ?_⟩, t, ht, hg⟩
  · rw [Category.id_comp, Category.assoc]
    refine spacePt_injective (funext fun p ↦ ?_)
    have hA : OP2.map (pull g) (planePt (ιP k)) =
        chart (octs (spacePt (ι' k)) 0) (octs (spacePt (ι' k)) 1) t :=
      (planePt_comp _ _).symm.trans hg
    have hgu : pull g u * t = 1 := by
      have := congrArg (pull g) hu
      rw [map_mul, map_one] at this
      exact (congrArg (pull g u * ·) (congrArg (fun A ↦ A.diag 0) hA).symm).trans this
    have key (i : Fin 2) : octs (spacePt (g ≫ f ≫ ι' k)) i = octs (spacePt (ι' k)) i := by
      have e : octs (spacePt (g ≫ f ≫ ι' k)) i =
          Octonion.map (pull g) (octs (spacePt (f ≫ ι' k)) i) := by
        rw [spacePt_comp, octs, octs, map_octOf]
        rfl
      rw [e, hf, Octonion.map_smul]
      have h₂ : Octonion.map (pull g) ((planePt (ιP k)).offDiag i.succ) =
          t • octs (spacePt (ι' k)) i := by
        refine (congrArg (fun A ↦ A.offDiag i.succ) hA).trans ?_
        fin_cases i <;> rfl
      rw [h₂, smul_smul, hgu, one_smul]
    simpa only [octs, octCoords_octOf] using congrArg (fun x ↦ octCoords x p.2) (key p.1)
  · rw [Category.id_comp, Category.assoc]
    refine planePt_injective ?_
    have e : planePt (f ≫ g ≫ ιP k) = OP2.map (pull f) (planePt (g ≫ ιP k)) := planePt_comp _ _
    rw [e, hg, map_chart]
    have hy (i : Fin 2) : Octonion.map (pull f) (octs (spacePt (ι' k)) i) =
        u • (planePt (ιP k)).offDiag i.succ := by
      refine Eq.trans ?_ (hf i)
      rw [spacePt_comp, octs, octs, map_octOf]
      rfl
    have hs := chart_surj (isRankOne_planePt (ιP k)) u hu
    have htu : pull f t = (planePt (ιP k)).diag 0 := by
      have h₁ := congrArg (pull f) ht
      rw [map_mul, map_add, map_add, map_one, ← norm_map, ← norm_map, hy, hy] at h₁
      exact left_inv_eq_right_inv (a := 1 + Octonion.norm (u • (planePt (ιP k)).offDiag 1) +
        Octonion.norm (u • (planePt (ιP k)).offDiag 2)) h₁
        (by rw [mul_comm]; exact hs.2)
    rw [hy, hy, htu]
    exact hs.1.symm

/-! ## The corners -/

/-- *The two squares have the same chart and the same corner.* -/
lemma exists_cornerIso :
    ∃ (e : (square₂ k).V ≅ (square₁ k).V) (w : (square₂ k).W ≅ (square₁ k).W),
      w.hom ≫ (square₁ k).wv = (square₂ k).wv ≫ e.hom := by
  obtain ⟨e, t, ht, he⟩ := exists_chartIso (k := k)
  -- `U` and its complement of `A` in `𝔸¹⁶` correspond on the chart
  have key {V : SmFtSite (specBase k)} (b : V ⟶ chart' k) :
      (∀ x : V.scheme, ∃ i, x ∈ V.scheme.basicOpen (pull ((b ≫ e.hom) ≫ ιP k) (fnU k i))) ↔
        ∀ x : V.scheme, ∃ i, x ∈ V.scheme.basicOpen (pull (b ≫ ι' k) (fnU' k i)) := by
    refine forall_congr' fun x ↦ ?_
    refine (exists_mem_basicOpen_iff x (pull ((b ≫ e.hom) ≫ ιP k) ∘ fnU k)).trans
      (Iff.trans ?_ (exists_mem_basicOpen_iff x (pull (b ≫ ι' k) ∘ fnU' k)).symm)
    refine not_congr ?_
    have h₁ : planePt ((b ≫ e.hom) ≫ ιP k) =
        chart (octs (spacePt (b ≫ ι' k)) 0) (octs (spacePt (b ≫ ι' k)) 1) (pull b t) := by
      have hy (i : Fin 2) : Octonion.map (pull b) (octs (spacePt (ι' k)) i) =
          octs (spacePt (b ≫ ι' k)) i := by
        rw [spacePt_comp, octs, octs, map_octOf]
        rfl
      rw [Category.assoc, planePt_comp, he, map_chart, hy, hy]
    have h₂ : pull b t * (1 + Octonion.norm (octs (spacePt (b ≫ ι' k)) 0) +
        Octonion.norm (octs (spacePt (b ≫ ι' k)) 1)) = 1 := by
      have := congrArg (pull b) ht
      rw [map_mul, map_add, map_add, map_one, ← norm_map, ← norm_map] at this
      have hy (i : Fin 2) : Octonion.map (pull b) (octs (spacePt (ι' k)) i) =
          octs (spacePt (b ≫ ι' k)) i := by
        rw [spacePt_comp, octs, octs, map_octOf]
        rfl
      rwa [hy, hy] at this
    rw [pull_fnU, pull_fnU', h₁]
    exact gen9_chart_subset_iff _ _ _ h₂
  -- the maps between the corners
  have mono₁ : Mono (square₁ k).wv := by
    refine ⟨fun a b h ↦ SmFtSite.hom_ext ?_⟩
    have : Mono (square₁ k).wv.hom.left := by
      have : IsOpenImmersion (square₁ k).Q.j := inferInstance
      exact inferInstanceAs (Mono (pullback.snd (square₁ k).Q.j (square₁ k).Q.p))
    exact (cancel_mono (square₁ k).wv.hom.left).1 (congrArg (fun f ↦ f.hom.left) h)
  have mono₂ : Mono (square₂ k).wv := by
    refine ⟨fun a b h ↦ SmFtSite.hom_ext ?_⟩
    have : Mono (square₂ k).wv.hom.left := by
      have : IsOpenImmersion (square₂ k).Q.j := inferInstance
      exact inferInstanceAs (Mono (pullback.snd (square₂ k).Q.j (square₂ k).Q.p))
    exact (cancel_mono (square₂ k).wv.hom.left).1 (congrArg (fun f ↦ f.hom.left) h)
  obtain ⟨w, hw⟩ : ∃ w : (square₂ k).W ⟶ (square₁ k).W,
      w ≫ (square₁ k).wv = (square₂ k).wv ≫ e.hom := by
    let b : (square₂ k).W ⟶ chart' k := (square₂ k).wv
    have c : ∀ x : (square₂ k).W.scheme, ∃ i,
        x ∈ (square₂ k).W.scheme.basicOpen (pull (b ≫ ι' k) (fnU' k i)) := by
      have hc : b ≫ ι' k = (square₂ k).wu ≫ openSiteι (space16 k) (fnU' k) :=
        (square₂ k).comm.symm
      rw [hc]
      exact ((homOpenSite _ _ (fnU' k)) (square₂ k).wu).2
    let a := (homOpenSite (square₂ k).W (plane k) (fnU k)).symm
      ⟨(b ≫ e.hom) ≫ ιP k, (key b).2 c⟩
    have ha : a ≫ openSiteι (plane k) (fnU k) = (b ≫ e.hom) ≫ ιP k :=
      congrArg Subtype.val ((homOpenSite (square₂ k).W (plane k) (fnU k)).apply_symm_apply _)
    exact ⟨interLift (square₁ k) a (b ≫ e.hom) ha, interLift_wv _ _ _ _⟩
  obtain ⟨w', hw'⟩ : ∃ w' : (square₁ k).W ⟶ (square₂ k).W,
      w' ≫ (square₂ k).wv = (square₁ k).wv ≫ e.inv := by
    let b : (square₁ k).W ⟶ chart' k := (square₁ k).wv ≫ e.inv
    have hb : (b ≫ e.hom) ≫ ιP k = (square₁ k).wu ≫ openSiteι (plane k) (fnU k) := by
      refine Eq.trans ?_ (square₁ k).comm.symm
      exact congrArg (· ≫ ιP k) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) e.inv_hom_id).trans (Category.comp_id _)))
    have c : ∀ x : (square₁ k).W.scheme, ∃ i,
        x ∈ (square₁ k).W.scheme.basicOpen (pull ((b ≫ e.hom) ≫ ιP k) (fnU k i)) := by
      rw [hb]
      exact ((homOpenSite _ _ (fnU k)) (square₁ k).wu).2
    let a := (homOpenSite (square₁ k).W (space16 k) (fnU' k)).symm ⟨b ≫ ι' k, (key b).1 c⟩
    have ha : a ≫ openSiteι (space16 k) (fnU' k) = b ≫ ι' k :=
      congrArg Subtype.val ((homOpenSite (square₁ k).W (space16 k) (fnU' k)).apply_symm_apply _)
    exact ⟨interLift (square₂ k) a b ha, interLift_wv _ _ _ _⟩
  refine ⟨e, ⟨w, w', (cancel_mono (square₂ k).wv).1 ?_, (cancel_mono (square₁ k).wv).1 ?_⟩, hw⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) hw').trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.inv) hw).trans ?_)
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e.hom_inv_id).trans
      (Category.comp_id _))).trans (Category.id_comp _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (w' ≫ ·) hw).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom) hw').trans ?_)
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e.inv_hom_id).trans
      (Category.comp_id _))).trans (Category.id_comp _).symm

end OP2

end AtlasOfSpheres

end
