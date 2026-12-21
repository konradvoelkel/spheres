import AtlasOfSpheres.Theory.MilnorWitt.MilnorComparison
import AtlasOfSpheres.Theory.Motivic.MotivicGm
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# The motivic homotopy sheaves of `𝔾ₘ`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Over a field `k`, the motivic homotopy sheaves of the sphere `S^{1,1} = 𝔾ₘ` in the sense of the
atlas (`UnstablePiSet`, `UnstablePiGrp`):

* `nonempty_motivicPiSet_gm_zero`: `π_{0,0}(𝔾ₘ) = 𝔾ₘ`;
* `nonempty_motivicPiSet_gm_one`: `π_{1,1}(𝔾ₘ) = ℤ`, by the powers of the coordinate of `𝔾ₘ`;
* `nonempty_motivicPiSet_gm_add_two`: `π_{b,b}(𝔾ₘ)` is a point for `b ≥ 2`;
* `nonempty_motivicPiGrp_gm`: `π_{s+b,b}(𝔾ₘ) = 0` for `s ≥ 1` and `b ≥ 0`.

The three statements about `π_{b,b}` are isomorphisms of Nisnevich sheaves of sets, the last is one
of sheaves of groups. They follow from the computation of the presheaves in `MotivicGm.lean` and
of the invertible functions on `𝔾ₘ × V` in `GmLaurent.lean`; `k` need not be perfect.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti
open TauCeti.AlgebraicGeometry.Scheme

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-! ### Recognizing a sheafification -/

/-- The sheaf of a presheaf `P` is `G` if some presheaf `Q` on the affine smooth schemes maps to
both by maps that become isomorphisms after sheafification. -/
theorem nonempty_setSheafify_iso {P : (SmFtSite S)ᵒᵖ ⥤ Type u}
    {G : Sheaf (smNisnevichTopology S) (Type u)} {Q : (AffSmSite S)ᵒᵖ ⥤ Type u}
    (φ : Q ⟶ (AffSmSite.toSmFt S).op ⋙ P) (ψ : Q ⟶ (AffSmSite.toSm S).op ⋙ G.obj)
    (hφ : (AffSmSite.nisnevichTopology S).W φ) (hψ : (AffSmSite.nisnevichTopology S).W ψ) :
    Nonempty (setSheafify P ≅ G) := by
  let J := AffSmSite.nisnevichTopology S
  let E := (AffSmSite.toSm S).sheafPushforwardContinuous (Type u) J (smNisnevichTopology S)
  have h₁ : IsIso ((presheafToSheaf J (Type u)).map φ) := (J.W_iff φ).1 hφ
  have h₂ : IsIso ((presheafToSheaf J (Type u)).map ψ) := (J.W_iff ψ).1 hψ
  let i₁ := (asIso ((presheafToSheaf J (Type u)).map φ)).symm ≪≫
    asIso ((presheafToSheaf J (Type u)).map ψ)
  let i₂ : (presheafToSheaf J (Type u)).obj ((AffSmSite.toSm S).op ⋙ G.obj) ≅ E.obj G :=
    (sheafificationIso (E.obj G)).symm
  exact ⟨E.inv.mapIso (i₁ ≪≫ i₂) ≪≫ (E.asEquivalence.unitIso.app G).symm⟩

/-- The sheaf of a presheaf that is `G` on the affine smooth schemes is `G`. -/
theorem nonempty_setSheafify_iso_of_iso {P : (SmFtSite S)ᵒᵖ ⥤ Type u}
    {G : Sheaf (smNisnevichTopology S) (Type u)}
    (e : (AffSmSite.toSmFt S).op ⋙ P ≅ (AffSmSite.toSm S).op ⋙ G.obj) :
    Nonempty (setSheafify P ≅ G) :=
  nonempty_setSheafify_iso (𝟙 _) e.hom (MorphismProperty.id_mem _ _)
    ((AffSmSite.nisnevichTopology S).W.of_isIso e.hom)

/-! ### Degree zero -/

variable (k : Type u) [Field k]

/-- The spectrum of a field is reduced. -/
instance : AlgebraicGeometry.IsReduced (Spec (CommRingCat.of k)) := inferInstance

/-- **`π_{0,0}(𝔾ₘ) = 𝔾ₘ`.** -/
theorem nonempty_motivicPiSet_gm_zero : SetSheaf.Iso
    (motivicPiSet (motSphereFt (Spec (CommRingCat.of k)) 0 1) 0 0) (AbSheaf.toSet (GmSheaf k)) :=
  nonempty_setSheafify_iso_of_iso (Functor.isoWhiskerLeft (AffSmSite.toSmFt _).op
    (motivicPiSetPresheafSphereIso 0) ≪≫ NatIso.ofComponents (fun V ↦ Iso.refl _) (by
      intro V W f
      rfl))

/-! ### Weight at least two -/

/-- A presheaf of groups is trivial on affine schemes. -/
def IsTrivialOnAffine (P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) : Prop :=
  ∀ V : SmFtSite S, IsAffine V.scheme → Subsingleton (P.obj (op V))

/-- The `𝔾ₘ`-loops of a presheaf that is trivial on affine schemes are trivial on affine schemes,
because `𝔾ₘ × V` is affine if `V` is. -/
lemma IsTrivialOnAffine.gmLoops {P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}} (h : IsTrivialOnAffine P) :
    IsTrivialOnAffine (gmLoops P) := fun V hV ↦ by
  have h₁ : IsAffineHom (pullback.snd (gmScheme S).hom V.str) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback (gmScheme S).hom V.str) (isAffineHom_Gm S)
  have : IsAffine V.gmProdObj.scheme :=
    @isAffine_of_isAffineHom _ _ (pullback.snd (gmScheme S).hom V.str) h₁ hV
  exact ⟨fun x y ↦ Subtype.ext ((h _ this).elim x.val y.val)⟩

/-- The iterated `𝔾ₘ`-loops of a presheaf that is trivial on affine schemes are trivial on affine
schemes. -/
lemma IsTrivialOnAffine.gmLoops_iterate (w : ℕ) : ∀ {P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}},
    IsTrivialOnAffine P → IsTrivialOnAffine (AtlasOfSpheres.gmLoopsIter w P) := by
  induction w with
  | zero => exact fun h ↦ h
  | succ w ih => exact fun h ↦ ih h.gmLoops

/-- **The second contraction of `𝔾ₘ` is trivial.** -/
theorem isTrivialOnAffine_unitsFt [AlgebraicGeometry.IsReduced S] :
    IsTrivialOnAffine (gmLoops (gmLoops (unitsFt S))) := fun V hV ↦ by
  let f : Spec Γ(V.scheme, ⊤) ⟶ S := V.scheme.isoSpec.inv ≫ V.str
  let V' : SmFtSite S := SmFtSite.mk' f
  let e : V ≅ V' := SmFtSite.isoMk V.scheme.isoSpec (Iso.hom_inv_id_assoc _ _)
  have : _root_.IsReduced Γ(V.scheme, ⊤) := inferInstance
  have h : Subsingleton ((gmLoops (gmLoops (unitsFt S))).obj (op V')) := by
    have h₁ (x : (gmLoops (gmLoops (unitsFt S))).obj (op V')) : x = 1 :=
      Subtype.ext (Subtype.ext (eq_one_of_unitsMap_gmSec Γ(V.scheme, ⊤) f x.val.val
        (MonoidHom.mem_ker.1 x.val.property)
        (congrArg Subtype.val (MonoidHom.mem_ker.1 x.property))))
    exact ⟨fun x y ↦ (h₁ x).trans (h₁ y).symm⟩
  have : Subsingleton ((gmLoops (gmLoops (unitsFt S)) ⋙ forget GrpCat.{u}).obj (op V')) := h
  exact (((gmLoops (gmLoops (unitsFt S))) ⋙ forget GrpCat.{u}).mapIso
    e.op).toEquiv.symm.subsingleton

/-- The zero sheaf has one section over every smooth scheme. -/
instance subsingleton_zeroSheaf (V : (SmSite (Spec (CommRingCat.of k)))ᵒᵖ) :
    Subsingleton ((ZeroSheaf k).obj.obj V) := by
  have h : IsZero ((ZeroSheaf k).obj.obj V) :=
    Functor.map_isZero (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj V) (isZero_zero _)
  exact AddCommGrpCat.subsingleton_of_isZero h

/-- **`π_{b,b}(𝔾ₘ)` is a point for `b ≥ 2`.** -/
theorem nonempty_motivicPiSet_gm_add_two (w : ℕ) : SetSheaf.Iso
    (motivicPiSet (motSphereFt (Spec (CommRingCat.of k)) 0 1) 0 (w + 2))
    (AbSheaf.toSet (ZeroSheaf k)) := by
  have h (V : (AffSmSite (Spec (CommRingCat.of k)))ᵒᵖ) :
      Subsingleton ((gmLoopsIter (w + 2) (unitsFt _)).obj ((AffSmSite.toSmFt _).op.obj V)) :=
    isTrivialOnAffine_unitsFt.gmLoops_iterate w _
      (inferInstanceAs (IsAffine (Spec V.unop.left.unop)))
  refine nonempty_setSheafify_iso_of_iso (Functor.isoWhiskerLeft (AffSmSite.toSmFt _).op
    (motivicPiSetPresheafSphereIso (w + 2)) ≪≫ NatIso.ofComponents (fun V ↦
      { hom := TypeCat.ofHom fun _ ↦ (0 : (ZeroSheaf k).obj.obj _)
        inv := TypeCat.ofHom fun _ ↦ (1 : (gmLoopsIter (w + 2) (unitsFt _)).obj _)
        hom_inv_id := ?_
        inv_hom_id := ?_ }) ?_)
  · ext x
    exact (h V).elim _ _
  · ext x
    exact (subsingleton_zeroSheaf k _).elim _ _
  · intro V W g
    ext x
    exact (subsingleton_zeroSheaf k _).elim _ _

/-! ### Weight one -/

/-- The localization `D(a)` of an affine smooth scheme. -/
def AffSmSite.away (V : AffSmSite S) (a : V.left.unop) : AffSmSite S :=
  Scheme.affineOverMk (R := CommRingCat.of (Localization.Away a))
    (Spec.map (CommRingCat.ofHom (algebraMap V.left.unop (Localization.Away a))) ≫ V.hom)
    (by
      have : Smooth V.hom := V.prop
      have : IsOpenImmersion (Spec.map (CommRingCat.ofHom
        (algebraMap V.left.unop (Localization.Away a)))) := inferInstance
      exact inferInstanceAs (Smooth (_ ≫ V.hom)))

/-- The inclusion `D(a) ⟶ V`, on `Sm/S`. -/
def AffSmSite.awayι (V : AffSmSite S) (a : V.left.unop) :
    (toSm S).obj (V.away a) ⟶ (toSm S).obj V :=
  MorphismProperty.Over.homMk
    (Spec.map (CommRingCat.ofHom (algebraMap V.left.unop (Localization.Away a)))) rfl

/-- The inclusions `D(aᵢ) ⟶ V` cover `V` if the `aᵢ` have no common zero. -/
lemma AffSmSite.ofArrows_away_mem (V : AffSmSite S) {ι : Type*} (a : ι → V.left.unop)
    (h : ∀ p : Ideal V.left.unop, p.IsPrime → ∃ i, a i ∉ p) {T : Sieve V}
    (hT : ∀ i, T ((toSm S).preimage (V.awayι (a i)))) :
    T ∈ AffSmSite.nisnevichTopology S V := by
  rw [← Functor.IsDenseSubsite.functorPushforward_mem_iff (K := smNisnevichTopology S)
    (G := toSm S)]
  refine (smNisnevichTopology S).superset_covering ?_
    (ofArrows_mem_smNisnevichTopology (fun i ↦ V.awayι (a i)) ?_)
  · rintro W _ ⟨_, g, _, ⟨i⟩, rfl⟩
    exact ⟨_, (toSm S).preimage (V.awayι (a i)), g, hT i, by rw [Functor.map_preimage]⟩
  · apply isNisnevichCovering_of_zariski
    rw [Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨fun x ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨i, hi⟩ := h x.asIdeal x.isPrime
      refine ⟨i, ?_⟩
      have := PrimeSpectrum.localization_away_comap_range (Localization.Away (a i)) (a i)
      exact this.symm ▸ hi
    · exact inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom
        (algebraMap V.left.unop (Localization.Away (a i))))))

/-- The constant presheaf `ℤ`. -/
abbrev constZ (S : Scheme.{u}) : (SmSite S)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ))

/-- The powers of the coordinate of `𝔾ₘ`, as a map from the constant presheaf `ℤ` to the `𝔾ₘ`-loops
of the invertible functions. -/
def zpowGm (S : Scheme.{u}) : (AffSmSite.toSm S).op ⋙ constZ S ⋙ forget AddCommGrpCat.{u} ⟶
    (AffSmSite.toSmFt S).op ⋙ gmLoops (unitsFt S) ⋙ forget GrpCat.{u} where
  app V := TypeCat.ofHom fun n : ULift.{u} ℤ ↦
    (⟨gmTautUnit ((AffSmSite.toSmFt S).obj V.unop).str ^ n.down, MonoidHom.mem_ker.2
      ((map_zpow _ _ _).trans ((congrArg (· ^ n.down) (unitsMap_gmSec_gmTautUnit _)).trans
        (one_zpow _)))⟩ :
      ((unitsFt S).map ((SmFtSite.gmUnit S).app ((AffSmSite.toSmFt S).obj V.unop)).op).hom.ker)
  naturality V W f := by
    ext n
    refine Subtype.ext ((congrArg (· ^ n.down) (unitsMap_gmMap_gmTautUnit _ _
      ((AffSmSite.toSmFt S).map f.unop).hom.left
      (MorphismProperty.Over.w ((AffSmSite.toSmFt S).map f.unop).hom))).symm.trans
        (map_zpow _ _ _).symm)

/-- `gmMap` depends only on the morphism, not on the proof that it lies over the base. -/
lemma unitsMap_gmMap_congr {X Y : Scheme.{u}} (f : X ⟶ S) (f' : Y ⟶ S) {g g' : X ⟶ Y}
    (h : g = g') (w : g ≫ f' = f) (w' : g' ≫ f' = f) (u : Γ(pullback (gmScheme S).hom f', ⊤)ˣ) :
    unitsMap (gmMap f f' g w) u = unitsMap (gmMap f f' g' w') u := by
  subst h
  rfl

/-- Different powers of the coordinate are different, where the scheme is not empty. -/
lemma isLocallyInjective_zpowGm (S : Scheme.{u}) :
    Presheaf.IsLocallyInjective (AffSmSite.nisnevichTopology S) (zpowGm S) where
  equalizerSieve_mem {V} n m h := by
    let A := V.unop.left.unop
    have h' : gmTautUnit V.unop.hom ^ ULift.down n = gmTautUnit V.unop.hom ^ ULift.down m :=
      congrArg Subtype.val h
    rcases subsingleton_or_nontrivial A with hA | hA
    · refine AffSmSite.ofArrows_away_mem V.unop (ι := Empty) (fun i ↦ i.elim)
        (fun p hp ↦ (hp.ne_top (Subsingleton.elim _ _)).elim) (fun i ↦ i.elim)
    · have e : n = m := ULift.ext (gmTautUnit_zpow_injective _ _ h')
      rw [e, Presheaf.equalizerSieve_self_eq_top]
      exact GrothendieckTopology.top_mem _ _

/-- **Every section of the `𝔾ₘ`-loops of the invertible functions is locally a power of the
coordinate**, over a reduced scheme. -/
lemma isLocallySurjective_zpowGm [AlgebraicGeometry.IsReduced S] :
    Presheaf.IsLocallySurjective (AffSmSite.nisnevichTopology S) (zpowGm S) where
  imageSieve_mem {V} x := by
    have hr : _root_.IsReduced V.left.unop := by
      have : AlgebraicGeometry.IsReduced (Spec V.left.unop) :=
        inferInstanceAs (AlgebraicGeometry.IsReduced ((AffSmSite.toSmFt S).obj V).scheme)
      exact (affine_isReduced_iff _).1 this
    let x' : (gmLoops (unitsFt S)).obj (op ((AffSmSite.toSmFt S).obj V)) := x
    obtain ⟨a, ha, hx⟩ := exists_unitsMap_gmMap_eq_zpow V.left.unop V.hom x'.val
      (MonoidHom.mem_ker.1 x'.property)
    refine AffSmSite.ofArrows_away_mem V a ha fun n ↦ ?_
    have e : ((AffSmSite.toSmFt S).map ((AffSmSite.toSm S).preimage (V.awayι (a n)))).hom.left =
        Spec.map (CommRingCat.ofHom (algebraMap V.left.unop (Localization.Away (a n)))) :=
      congrArg (fun t ↦ t.left) ((AffSmSite.toSm S).map_preimage (V.awayι (a n)))
    have hu : IsUnit (algebraMap V.left.unop (Localization.Away (a n)) (a n)) :=
      IsLocalization.Away.algebraMap_isUnit (a n)
    refine ⟨ULift.up n, Subtype.ext ((hx n (CommRingCat.of (Localization.Away (a n)))
      (CommRingCat.ofHom (algebraMap V.left.unop (Localization.Away (a n))))
      (V.away (a n)).hom rfl hu).symm.trans ?_)⟩
    exact unitsMap_gmMap_congr _ _ e.symm _ (MorphismProperty.Over.w
      ((AffSmSite.toSmFt S).map ((AffSmSite.toSm S).preimage (V.awayι (a n)))).hom) x'.val

/-- The sheafification on `Sm/S`, restricted to the affine smooth schemes, is a sheafification
there: a covering of an affine smooth scheme is refined by one by affine smooth schemes. -/
lemma W_whiskerLeft_toSheafify (F : (SmSite S)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (AffSmSite.nisnevichTopology S).W (Functor.whiskerLeft (AffSmSite.toSm S).op
      (Functor.whiskerRight (toSheafify (smNisnevichTopology S) F)
        (forget AddCommGrpCat.{u}))) := by
  let J := AffSmSite.nisnevichTopology S
  let K := smNisnevichTopology S
  let ψ := Functor.whiskerRight (toSheafify K F) (forget AddCommGrpCat.{u})
  have h₁ : Presheaf.IsLocallyInjective K ψ :=
    (Presheaf.isLocallyInjective_forget_iff K (toSheafify K F)).2 inferInstance
  have h₂ : Presheaf.IsLocallySurjective K ψ :=
    (Presheaf.isLocallySurjective_iff_whisker_forget K (toSheafify K F)).1 inferInstance
  have : Presheaf.IsLocallyInjective J (Functor.whiskerLeft (AffSmSite.toSm S).op ψ) :=
    ⟨fun {V} x y h ↦ (AffSmSite.toSm S).cover_lift J K
      (h₁.equalizerSieve_mem (X := (AffSmSite.toSm S).op.obj V) x y h)⟩
  have : Presheaf.IsLocallySurjective J (Functor.whiskerLeft (AffSmSite.toSm S).op ψ) :=
    ⟨fun {V} x ↦ (AffSmSite.toSm S).cover_lift J K
      (h₂.imageSieve_mem (U := (AffSmSite.toSm S).obj V) x)⟩
  exact J.W_of_isLocallyBijective _

/-- **`π_{1,1}(𝔾ₘ) = ℤ`.** -/
theorem nonempty_motivicPiSet_gm_one : SetSheaf.Iso
    (motivicPiSet (motSphereFt (Spec (CommRingCat.of k)) 0 1) 0 1) (AbSheaf.toSet (ZSheaf k)) := by
  have h₁ := isLocallyInjective_zpowGm (Spec (CommRingCat.of k))
  have h₂ := isLocallySurjective_zpowGm (S := Spec (CommRingCat.of k))
  have h : (AffSmSite.nisnevichTopology _).W (zpowGm (Spec (CommRingCat.of k))) :=
    GrothendieckTopology.W_of_isLocallyBijective _ _
  let i := Functor.isoWhiskerLeft (AffSmSite.toSmFt (Spec (CommRingCat.of k))).op
    (motivicPiSetPresheafSphereIso 1).symm
  exact nonempty_setSheafify_iso (zpowGm _ ≫ i.hom) _
    (MorphismProperty.comp_mem _ _ _ h (GrothendieckTopology.W _ |>.of_isIso i.hom))
    (W_whiskerLeft_toSheafify (constZ _))

/-! ### Positive simplicial degree -/

/-- A presheaf of trivial groups has the zero sheaf of groups. -/
theorem nonempty_grpSheafify_iso_zero {P : (SmFtSite (Spec (CommRingCat.of k)))ᵒᵖ ⥤ GrpCat.{u}}
    (h : ∀ V, Subsingleton (P.obj V)) :
    GrpSheaf.Iso (grpSheafify P) (AbSheaf.toGrp (ZeroSheaf k)) := by
  let J := AffSmSite.nisnevichTopology (Spec (CommRingCat.of k))
  let E := (AffSmSite.toSm (Spec (CommRingCat.of k))).sheafPushforwardContinuous AddGrpCat.{u}
    J (smNisnevichTopology _)
  let G := AbSheaf.toGrp (ZeroSheaf k)
  have hG (V : (AffSmSite (Spec (CommRingCat.of k)))ᵒᵖ) : Subsingleton ((E.obj G).obj.obj V) :=
    subsingleton_zeroSheaf k ((AffSmSite.toSm _).op.obj V)
  have hP (V : (AffSmSite (Spec (CommRingCat.of k)))ᵒᵖ) :
      Subsingleton (((AffSmSite.toSmFt _).op ⋙ P ⋙ GrpCat.toAddGrp).obj V) :=
    h ((AffSmSite.toSmFt _).op.obj V)
  let i : (AffSmSite.toSmFt _).op ⋙ P ⋙ GrpCat.toAddGrp ≅ (E.obj G).obj :=
    NatIso.ofComponents (fun V ↦
      { hom := AddGrpCat.ofHom 0
        inv := AddGrpCat.ofHom 0
        hom_inv_id := by ext x; exact (hP V).elim _ _
        inv_hom_id := by ext x; exact (hG V).elim _ _ }) fun {V W} f ↦ by
          ext x
          exact (hG W).elim _ _
  exact ⟨E.inv.mapIso ((presheafToSheaf J _).mapIso i ≪≫ (sheafificationIso (E.obj G)).symm) ≪≫
    (E.asEquivalence.unitIso.app G).symm⟩

/-- **`𝔾ₘ` is discrete**: `π_{n+1+w, w}(𝔾ₘ) = 0`. -/
theorem nonempty_motivicPiGrp_gm (n w : ℕ) : GrpSheaf.Iso
    (motivicPiGrp (motSphereFt (Spec (CommRingCat.of k)) 0 1) n w)
    (AbSheaf.toGrp (ZeroSheaf k)) :=
  nonempty_grpSheafify_iso_zero k (MotSpaceFtOn.subsingleton_motivicPiPresheaf _ n w)

end AtlasOfSpheres
