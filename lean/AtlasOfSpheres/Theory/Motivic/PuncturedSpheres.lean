import AtlasOfSpheres.Theory.Motivic.JoinCover
import AtlasOfSpheres.Theory.Motivic.HomotopyExcision
import AtlasOfSpheres.Theory.Motivic.NisnevichSieves
import AtlasOfSpheres.Theory.Motivic.PuncturedPlane

/-!
# `𝔸ⁿ ∖ 0` is the motivic sphere `S^{2n-1,n}`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Main result: `ptA1Iso_punctured`. Over every scheme `S`, the pointed space `𝔸ⁿ⁺¹ ∖ 0` is joined to
`S^{2n+1,n+1} = S^n ∧ 𝔾ₘ^{∧(n+1)}` by a zigzag of pointed A¹-equivalences.

The space `𝔸ⁿ⁺² ∖ 0` is covered by the part where the first `n + 1` coordinates have no common zero,
which contracts to `𝔸ⁿ⁺¹ ∖ 0`, and the part where the last one is invertible, which contracts to
`𝔾ₘ`. They meet in the product. So it is `S¹ ∧ (𝔸ⁿ⁺¹ ∖ 0) ∧ 𝔾ₘ` (`JoinCover.lean`), and the
statement follows by induction. No source was read for this file; the statement is classical (Morel
and Voevodsky).
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial TauCeti
open AlgebraicGeometry SSet

noncomputable section

namespace AtlasOfSpheres

open SPsh MotSpaceFtOn Join JoinCover Steinberg

variable {S : Scheme.{u}}

/-- Two parts that cover a presheaf of sets give a square that is locally a pushout. -/
theorem Part.locSquare_ι {F : Pts S} {P Q : Part F}
    (h : ∀ (V : SmFtSite S) (x : F.obj (op V)), ∃ T : Sieve V, NisCover T ∧
      ∀ ⦃W⦄ (g : W ⟶ V), T g → P.mem _ (F.map g.op x) ∨ Q.mem _ (F.map g.op x)) :
    LocSquare (incl fun _ _ h ↦ h.1 : (P.inter Q).pts ⟶ P.pts) (incl fun _ _ h ↦ h.2) P.ι Q.ι where
  w := rfl
  inj_i _ _ _ h := Subtype.ext (congrArg (fun t ↦ t.1) h)
  inj_j _ _ _ h := Subtype.ext h
  pull V b c h := ⟨⟨b.1, b.2, by rw [show b.1 = c.1 from h]; exact c.2⟩, rfl⟩
  cover V y := by
    obtain ⟨T, hT, k⟩ := h V y
    refine ⟨T, hT, fun W g hg ↦ ?_⟩
    rcases k g hg with k | k
    · exact .inr ⟨⟨_, k⟩, rfl⟩
    · exact .inl ⟨⟨_, k⟩, rfl⟩
  glue V b b' h := ⟨⊤, nisCover_top V, fun W g _ ↦ .inl (by rw [show b = b' from Subtype.ext h])⟩

namespace Punctured

variable (S)

/-- The points of `𝔸ⁿ⁺¹ ∖ 0`, pointed at the first basis vector. -/
abbrev nz (n : ℕ) : (SmFtSite S)ᵒᵖ ⥤ Pointed.{u} :=
  (SmFtSite.toSm S ⋙ SmSite.toScheme S).op ⋙ puncturedPointed (0 : Fin (n + 1))

/-- `𝔾ₘ`, pointed at `1`. -/
abbrev gmP : (SmFtSite S)ᵒᵖ ⥤ Pointed.{u} := PuncturedPlane.A S

variable {S} {n : ℕ}

/-- A family of functions without common zero. -/
abbrev Nz {n : ℕ} {V : SmFtSite S} (f : Fin (n + 1) → Fun V) : Prop :=
  ⨆ i, V.scheme.basicOpen (f i) = ⊤

/-- A point of `𝔸ⁿ⁺¹ ∖ 0`. -/
abbrev nzPt {V : (SmFtSite S)ᵒᵖ} (f : Fin (n + 1) → Fun V.unop) (h : Nz f) : ((nz S n).obj V).X :=
  ⟨f, h⟩

lemma nz_map {V W : SmFtSite S} (g : W ⟶ V) {f : Fin (n + 1) → Fun V} (h : Nz f) :
    Nz fun i ↦ pull g (f i) :=
  (((nz S n).map g.op).toFun ⟨f, h⟩).2

lemma nz_iff {V : SmFtSite S} {f : Fin (n + 1) → Fun V} :
    Nz f ↔ ∀ x : V.scheme, ∃ i, x ∈ V.scheme.basicOpen (f i) := by
  rw [Nz, ← top_le_iff]
  exact ⟨fun h x ↦ TopologicalSpace.Opens.mem_iSup.1 (h trivial),
    fun h x _ ↦ TopologicalSpace.Opens.mem_iSup.2 (h x)⟩

lemma nz_of_isUnit {V : SmFtSite S} {f : Fin (n + 1) → Fun V} (i : Fin (n + 1))
    (h : IsUnit (f i)) : Nz f :=
  nz_iff.2 fun x ↦ ⟨i, by rw [Scheme.basicOpen_of_isUnit _ h]; trivial⟩

/-- The family of the coordinates of a point. -/
abbrev crd {V : (SmFtSite S)ᵒᵖ} (x : ((nz S n).obj V).X) : Fin (n + 1) → Fun V.unop := x.1

/-- Add a last function to a family. -/
abbrev sn {V : SmFtSite S} (f : Fin (n + 1) → Fun V) (t : Fun V) : Fin (n + 2) → Fun V :=
  Fin.snoc f t

/-- The first `n + 1` functions of a family. -/
abbrev ini {V : SmFtSite S} (f : Fin (n + 2) → Fun V) : Fin (n + 1) → Fun V := Fin.init f

lemma ini_sn {V : SmFtSite S} (f : Fin (n + 1) → Fun V) (t : Fun V) : ini (sn f t) = f :=
  Fin.init_snoc _ _

lemma sn_ini {V : SmFtSite S} (f : Fin (n + 2) → Fun V) : sn (ini f) (f (Fin.last _)) = f :=
  Fin.snoc_init_self f

lemma sn_last {V : SmFtSite S} (f : Fin (n + 1) → Fun V) (t : Fun V) :
    sn f t (Fin.last _) = t := Fin.snoc_last _ _

lemma pull_sn {V W : SmFtSite S} (g : W ⟶ V) (f : Fin (n + 1) → Fun V) (t : Fun V) :
    (fun i ↦ pull g (sn f t i)) = sn (fun i ↦ pull g (f i)) (pull g t) := by
  funext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp

lemma nz_sn {V : SmFtSite S} {f : Fin (n + 1) → Fun V} (h : Nz f) (t : Fun V) : Nz (sn f t) :=
  nz_iff.2 fun x ↦ by
    obtain ⟨i, hi⟩ := nz_iff.1 h x
    exact ⟨i.castSucc, by rwa [sn, Fin.snoc_castSucc]⟩

variable (S n)

/-- The part where the first `n + 1` coordinates have no common zero. -/
def initPart : Part (nz S (n + 1) ⋙ CategoryTheory.forget Pointed.{u}) where
  mem _ x := Nz (ini (crd x))
  map g _ h := nz_map g.unop h

/-- The part where the last coordinate is invertible. -/
def lastPart : Part (nz S (n + 1) ⋙ CategoryTheory.forget Pointed.{u}) where
  mem _ x := IsUnit (crd x (Fin.last (n + 1)))
  map g _ h := h.map (pull g.unop)

/-- The first `n + 1` coordinates. -/
def initMap : (initPart S n).pts ⟶ nz S n ⋙ CategoryTheory.forget Pointed.{u} where
  app _ := TypeCat.ofHom fun x ↦ ⟨ini (crd x.1), x.2⟩
  naturality _ _ _ := rfl

variable {S} in
lemma ofUnit_map {V W : (SmFtSite S)ᵒᵖ} (f : V ⟶ W) (v : (Fun V.unop)ˣ) :
    PuncturedPlane.ofUnit W (unitsMap f.unop.hom.left v) =
      ((gmP S).map f).toFun (PuncturedPlane.ofUnit V v) := by
  refine (gmPointsEquiv W.unop).symm_apply_eq.2 ?_
  have h := (gmVertexIso S).naturality f (PuncturedPlane.ofUnit V v)
  exact (congrArg (unitsMap f.unop.hom.left)
    ((gmPointsEquiv V.unop).apply_symm_apply v)).symm.trans h.symm

/-- The last coordinate. -/
def lastMap : (lastPart S n).pts ⟶ gmP S ⋙ CategoryTheory.forget Pointed.{u} where
  app V := TypeCat.ofHom fun x ↦ PuncturedPlane.ofUnit V x.2.unit
  naturality V W g := typ_ext fun x ↦ by
    refine Eq.trans ?_ (ofUnit_map g x.2.unit)
    exact congrArg (PuncturedPlane.ofUnit W) (Units.ext rfl)

lemma isA1Equiv_initMap : IsA1Equiv (dis.map (initMap S n)) := by
  have hs {V : SmFtSite S} {f : Fin (n + 1) → Fun V} (h : Nz f) (t : Fun V) :
      Nz (ini (sn f t)) := by rwa [ini_sn]
  let s : nz S n ⋙ CategoryTheory.forget Pointed.{u} ⟶ (initPart S n).pts :=
    { app := fun V ↦ TypeCat.ofHom fun f ↦ ⟨⟨sn (crd f) 0, nz_sn f.2 0⟩, hs f.2 0⟩
      naturality := fun V W g ↦ typ_ext fun f ↦ Subtype.ext (Subtype.ext
        ((pull_sn g.unop (crd f) 0).trans (congrArg (sn _) (map_zero (pull g.unop)))).symm) }
  let K : timesLine (initPart S n).pts ⟶ (initPart S n).pts :=
    { app := fun V ↦ TypeCat.ofHom fun z ↦
        ⟨⟨sn (ini (crd z.1.1)) (z.2 * crd z.1.1 (Fin.last _)), nz_sn z.1.2 _⟩, hs z.1.2 _⟩
      naturality := fun V W g ↦ typ_ext fun z ↦ Subtype.ext (Subtype.ext
        ((pull_sn g.unop (ini (crd z.1.1)) _).trans
          (congrArg (sn _) (map_mul (pull g.unop) _ _))).symm) }
  refine (isA1Equiv_of_lineRetract s (initMap S n) ?_ K ?_ ?_).2
  · exact NatTrans.ext (funext fun V ↦ typ_ext fun f ↦ Subtype.ext (ini_sn (crd f) 0))
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun f ↦ Subtype.ext (Subtype.ext ?_))
    change sn (ini (crd f.1)) (((0 : ℤ) : Fun V.unop) * crd f.1 (Fin.last _)) =
      sn (ini (crd f.1)) 0
    rw [Int.cast_zero, zero_mul]
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun f ↦ Subtype.ext (Subtype.ext ?_))
    change sn (ini (crd f.1)) (((1 : ℤ) : Fun V.unop) * crd f.1 (Fin.last _)) = crd f.1
    rw [Int.cast_one, one_mul, sn_ini]

lemma isA1Equiv_lastMap : IsA1Equiv (dis.map (lastMap S n)) := by
  have hu {V : SmFtSite S} (f : Fin (n + 1) → Fun V) {t : Fun V} (h : IsUnit t) :
      IsUnit (sn f t (Fin.last _)) := by rwa [sn_last]
  let s : gmP S ⋙ CategoryTheory.forget Pointed.{u} ⟶ (lastPart S n).pts :=
    { app := fun V ↦ TypeCat.ofHom fun g ↦
        ⟨⟨sn 0 (PuncturedPlane.val V g).1, nz_of_isUnit _ (hu _ (Units.isUnit _))⟩,
          hu _ (Units.isUnit _)⟩
      naturality := fun V W g ↦ typ_ext fun f ↦ Subtype.ext (Subtype.ext (by
        refine Eq.symm ((pull_sn g.unop 0 _).trans ?_)
        have e := congrArg Units.val ((gmVertexIso S).naturality g f)
        exact congrArg₂ sn (funext fun i ↦ map_zero (pull g.unop)) e.symm)) }
  let K : timesLine (lastPart S n).pts ⟶ (lastPart S n).pts :=
    { app := fun V ↦ TypeCat.ofHom fun z ↦
        ⟨⟨sn (fun i ↦ z.2 * ini (crd z.1.1) i) (crd z.1.1 (Fin.last _)),
          nz_of_isUnit _ (hu _ z.1.2)⟩, hu (V := V.unop) (fun i ↦ z.2 * ini (crd z.1.1) i) z.1.2⟩
      naturality := fun V W g ↦ typ_ext fun z ↦ Subtype.ext (Subtype.ext
        ((pull_sn g.unop (fun i ↦ z.2 * ini (crd z.1.1) i) _).trans (congrArg₂ sn
          (funext fun _ ↦ map_mul (pull g.unop) _ _) rfl)).symm) }
  refine (isA1Equiv_of_lineRetract s (lastMap S n) ?_ K ?_ ?_).2
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun f ↦ ?_)
    refine (gmPointsEquiv V.unop).symm_apply_eq.2 (Units.ext ?_)
    exact sn_last (V := V.unop) (n := n) 0 _
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun f ↦ Subtype.ext (Subtype.ext ?_))
    have h : crd f.1 (Fin.last _) = (PuncturedPlane.val V (PuncturedPlane.ofUnit V f.2.unit)).1 :=
      (congrArg Units.val ((gmPointsEquiv V.unop).apply_symm_apply f.2.unit)).symm
    change sn (fun i ↦ ((0 : ℤ) : Fun V.unop) * ini (crd f.1) i) (crd f.1 (Fin.last _)) = sn 0 _
    refine congrArg₂ sn (funext fun i ↦ ?_) h
    rw [Int.cast_zero, zero_mul]
    rfl
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun f ↦ Subtype.ext (Subtype.ext ?_))
    change sn (fun i ↦ ((1 : ℤ) : Fun V.unop) * ini (crd f.1) i) (crd f.1 (Fin.last _)) = crd f.1
    simp only [Int.cast_one, one_mul]
    exact sn_ini (crd f.1)

/-- The two parts cover `𝔸ⁿ⁺² ∖ 0`. -/
lemma cover_parts (V : SmFtSite S)
    (x : (nz S (n + 1) ⋙ CategoryTheory.forget Pointed.{u}).obj (op V)) :
    ∃ T : Sieve V, NisCover T ∧ ∀ ⦃W⦄ (g : W ⟶ V), T g →
      (initPart S n).mem _ ((nz S (n + 1) ⋙ CategoryTheory.forget Pointed.{u}).map g.op x) ∨
        (lastPart S n).mem _ ((nz S (n + 1) ⋙ CategoryTheory.forget Pointed.{u}).map g.op x) := by
  let T : Sieve V :=
    { arrows := fun W g ↦ ∃ i, IsUnit (pull g (x.1 i))
      downward_closed := fun ⟨i, hi⟩ g ↦ ⟨i, by rw [pull_comp]; exact hi.map _⟩ }
  refine ⟨T, nisCover_of_isUnit x.1 (nz_iff.1 x.2) T fun W g i h ↦ ⟨i, h⟩, fun W g ⟨i, hi⟩ ↦ ?_⟩
  revert hi
  refine Fin.lastCases (fun h ↦ .inr h) (fun i h ↦ .inl ?_) i
  exact nz_of_isUnit (f := Fin.init fun i ↦ pull g (x.1 i)) i h

/-- *`𝔸ⁿ⁺² ∖ 0` is `S¹ ∧ (𝔸ⁿ⁺¹ ∖ 0) ∧ 𝔾ₘ`.* -/
theorem ptA1Iso_step : PtA1Iso (ptSpace (nz S (n + 1))) (suspSmash (nz S n) (gmP S)) := by
  refine ptA1Iso_join (nisnevichLocal S) (Part.locSquare_ι (cover_parts S n))
    (isA1Equiv_initMap S n) (isA1Equiv_lastMap S n) (fun V ↦ ⟨fun x y h ↦ ?_, fun z ↦ ?_⟩)
    (fun V ↦ ⟨((nz S (n + 1)).obj V).point, nz_of_isUnit 0 ?_⟩) (fun g ↦ ?_) fun V ↦ rfl
  · refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
    have h₁ : Fin.init x.1.1 = Fin.init y.1.1 := congrArg (fun t ↦ t.1.1) h
    have h₂ : x.2.2.unit = y.2.2.unit := (gmPointsEquiv V.unop).symm.injective (congrArg Prod.snd h)
    exact Fin.lastCases (congrArg Units.val h₂) (fun i ↦ congrFun h₁ i) i
  · have hu : IsUnit ((Fin.snoc z.1.1 (PuncturedPlane.val V z.2).1 : Fin (n + 2) → Fun V.unop)
        (Fin.last _)) := by
      rw [Fin.snoc_last]
      exact Units.isUnit _
    refine ⟨⟨⟨Fin.snoc z.1.1 (PuncturedPlane.val V z.2).1, nz_of_isUnit _ hu⟩, ?_, hu⟩, ?_⟩
    · change Nz (Fin.init (Fin.snoc _ _ : Fin (n + 2) → Fun V.unop))
      rw [Fin.init_snoc]
      exact z.1.2
    · refine Prod.ext (Subtype.ext (Fin.init_snoc (α := fun _ ↦ Fun V.unop) _ _)) ?_
      refine (gmPointsEquiv V.unop).symm_apply_eq.2 (Units.ext ?_)
      exact Fin.snoc_last (α := fun _ ↦ Fun V.unop) _ _
  · change IsUnit ((Pi.single 0 1 : Fin (n + 2) → Fun V.unop) (Fin.castSucc 0))
    simp
  · exact Subtype.ext ((nz S (n + 1)).map g).map_point

/-! ### The induction -/

variable {S} in
/-- The coordinate of a point of `𝔸¹ ∖ 0` is invertible. -/
lemma isUnit_crd {V : (SmFtSite S)ᵒᵖ} (x : ((nz S 0).obj V).X) : IsUnit (crd x 0) := by
  have h := (isUnit_pull_iff (𝟙 V.unop) (crd x 0)).2 fun z _ ↦ by
    obtain ⟨i, hi⟩ := nz_iff.1 x.2 z
    rwa [Subsingleton.elim (0 : Fin 1) i]
  rwa [pull_id] at h

variable {S} in
/-- The coordinate of a point of `𝔸¹ ∖ 0`, as a point of `𝔾ₘ`. -/
def nzToGm (V : (SmFtSite S)ᵒᵖ) (x : ((nz S 0).obj V).X) : ((gmP S).obj V).X :=
  PuncturedPlane.ofUnit V (isUnit_crd x).unit

variable {S} in
lemma nzToGm_map {V W : (SmFtSite S)ᵒᵖ} (g : V ⟶ W) (x : ((nz S 0).obj V).X) :
    nzToGm W (((nz S 0).map g).toFun x) = ((gmP S).map g).toFun (nzToGm V x) := by
  refine Eq.trans ?_ (ofUnit_map g (isUnit_crd x).unit)
  exact congrArg (PuncturedPlane.ofUnit W) (Units.ext rfl)

/-- `𝔸¹ ∖ 0` is `𝔾ₘ`, on the points. -/
def nzZeroPt : nz S 0 ≅ gmP S :=
  NatIso.ofComponents (fun V ↦ Pointed.Iso.mk
    { toFun := nzToGm V
      invFun := fun g ↦ ⟨fun _ ↦ (PuncturedPlane.val V g).1, nz_of_isUnit 0 (Units.isUnit _)⟩
      left_inv := fun x ↦ Subtype.ext (funext fun i ↦ by
        obtain rfl := Subsingleton.elim (0 : Fin 1) i
        exact congrArg Units.val ((gmPointsEquiv V.unop).apply_symm_apply (isUnit_crd x).unit))
      right_inv := fun g ↦ (gmPointsEquiv V.unop).symm_apply_eq.2 (Units.ext rfl) }
    ((gmPointsEquiv V.unop).symm_apply_eq.2
      ((Units.ext (Pi.single_eq_same (M := fun _ ↦ Fun V.unop) (0 : Fin 1) 1)).trans
        ((gmVertexIso S).point V).symm)))
    fun {V W} g ↦ Pointed.Hom.ext (funext fun x ↦ nzToGm_map g x)

/-- `𝔸¹ ∖ 0` is `𝔾ₘ`. -/
def nzZeroIso : ptSpace (nz S 0) ≅ MotSpaceFtOn.gm S :=
  Functor.isoWhiskerRight (nzZeroPt S) discretePointedSSet

/-- The smash product of the circle with `S^{d+q,q}` is `S^{d+1+q,q}`. -/
lemma isIso_sphereCircleMap (d q : ℕ) : IsIso (sphereCircleMap S d q) := by
  have (V : (SmFtSite S)ᵒᵖ) : IsIso ((sphereCircleMap S d q).app V) :=
    inferInstanceAs (IsIso (α_ PtSSet.circle (PtSSet.sphere d)
      ((gmSmashPow S q).obj ((SmFtSite.toSm S).op.obj V))).inv)
  exact NatIso.isIso_of_isIso_app _

/-- The smash product of `S^{d+q,q}` with `𝔾ₘ` is `S^{d+q+1,q+1}`. -/
lemma isIso_sphereGmMap (d q : ℕ) : IsIso (sphereGmMap S d q) := by
  have (V : (SmFtSite S)ᵒᵖ) : IsIso ((sphereGmMap S d q).app V) :=
    inferInstanceAs (IsIso (α_ (PtSSet.sphere d) ((gmSmashPow S q).obj
      ((SmFtSite.toSm S).op.obj V)) ((gmSpace S).obj ((SmFtSite.toSm S).op.obj V))).hom)
  exact NatIso.isIso_of_isIso_app _

/-- `𝔾ₘ` is `S^{1,1}`. -/
def gmIsoSphere : MotSpaceFtOn.gm S ≅ motSphereFt S 0 1 :=
  (λ_ (MotSpaceFtOn.gm S)).symm ≪≫ (λ_ (𝟙_ (MotSpaceFtOn S) ⊗ MotSpaceFtOn.gm S)).symm

/-- *`𝔸ⁿ⁺¹ ∖ 0` is the motivic sphere `S^{2n+1,n+1}`*, over every base scheme. -/
theorem ptA1Iso_punctured (n : ℕ) :
    PtA1Iso (puncturedSpace S (0 : Fin (n + 1))) (motSphereFt S n (n + 1)) := by
  induction n with
  | zero => exact PtA1Iso.of_iso (nzZeroIso S ≪≫ gmIsoSphere S)
  | succ n ih =>
    refine (ptA1Iso_step S n).trans ?_
    refine (PtA1Iso.smash_const PtSSet.circle ih.smash_gm).trans ?_
    have := isIso_sphereGmMap S n (n + 1)
    have h := isIso_sphereCircleMap S n (n + 1 + 1)
    refine (PtA1Iso.smash_const PtSSet.circle
      (PtA1Iso.of_iso (asIso (sphereGmMap S n (n + 1))))).trans ?_
    exact PtA1Iso.of_iso (@asIso _ _ _ _ (sphereCircleMap S n (n + 1 + 1)) h)

end Punctured

end AtlasOfSpheres

end
