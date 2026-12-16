import AtlasOfSpheres.SmoothNisnevich
import Mathlib.AlgebraicGeometry.Sites.Proetale

/-!
# The sheaf `𝔾ₘ` on smooth schemes

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

* **The forgetful functor `Sm/S ⥤ Sch/S` is continuous** for the Nisnevich topologies (an instance):
  a Nisnevich sheaf on all `S`-schemes restricts to a Nisnevich sheaf on the smooth ones. `Sm/S` does
  not have all pullbacks, but those along the members of a covering, which are étale
  (`exists_isPullback_of_smooth`), are enough.
* `GmOn S`: the sheaf of units `𝔾ₘ` on `Sm/S`, for every scheme `S`: TauCeti's fpqc sheaf
  `Scheme.Gm S`, restricted. Its sections over `U` are `Γ(U, 𝒪_U)ˣ` by definition (`GmOn_obj`).
* `GmSheaf k`: the case `S = Spec k`, the atlas's `𝔾ₘ`; `GmSheaf.sectionsEquiv`: its sections over
  `Spec k` are `kˣ`.
* `GmSheafified k`: the definition of `GmSheaf k` until 2026-12-16, the sheafification of the same
  presheaf. `gmSheafIsoSheafified`: **the two are isomorphic**, by the sheafification map
  (`toSheafify_gmSheafIsoSheafified`). So the atlas statements about `𝔾ₘ` mean the same as before
  (`gmSheafifiedSectionsEquiv`, `setSheafIso_gmSheaf_iff`).
-/

universe u

open CategoryTheory Limits Precoverage GrothendieckTopology Opposite MorphismProperty
open AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme TauCeti

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-- A cospan in `Sm/S` with one smooth leg has a pullback, which is the fibre product of schemes. -/
theorem exists_isPullback_of_smooth {A B X : SmSite S} (f : A ⟶ X) (g : B ⟶ X) [Smooth f.left] :
    ∃ (P : SmSite S) (p : P ⟶ A) (q : P ⟶ B), IsPullback p q f g ∧
      IsPullback p.left q.left f.left g.left := by
  have hB : Smooth B.hom := B.prop
  let P : SmSite S := MorphismProperty.Over.mk ⊤ (pullback.snd f.left g.left ≫ B.hom)
    (inferInstanceAs (Smooth (pullback.snd f.left g.left ≫ B.hom)))
  have w : pullback.fst f.left g.left ≫ A.hom = pullback.snd f.left g.left ≫ B.hom := by
    rw [← MorphismProperty.Over.w f, ← MorphismProperty.Over.w g, pullback.condition_assoc]
  let fst : P ⟶ A := MorphismProperty.Over.homMk (pullback.fst f.left g.left) w
  let snd : P ⟶ B := MorphismProperty.Over.homMk (pullback.snd f.left g.left)
  exact ⟨P, fst, snd, IsPullback.of_map (MorphismProperty.Over.forget @Smooth ⊤ S ⋙ CategoryTheory.Over.forget S)
      (by ext; exact pullback.condition) (IsPullback.of_hasPullback f.left g.left),
      IsPullback.of_hasPullback f.left g.left⟩

/-- A pullback square in `Sm/S` along a smooth morphism is a pullback square of schemes. -/
theorem isPullback_left {P A B X : SmSite S} {p : P ⟶ A} {q : P ⟶ B} {f : A ⟶ X} {g : B ⟶ X}
    [Smooth f.left] (h : IsPullback p q f g) : IsPullback p.left q.left f.left g.left := by
  obtain ⟨Q, p', q', h', h''⟩ := exists_isPullback_of_smooth f g
  let F := MorphismProperty.Over.forget @Smooth ⊤ S ⋙ CategoryTheory.Over.forget S
  exact IsPullback.of_iso h'' (F.mapIso (h'.isoIsPullback _ _ h)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (congrArg F.map (h'.isoIsPullback_hom_fst _ _ h)).symm)
    ((Category.comp_id _).trans (congrArg F.map (h'.isoIsPullback_hom_snd _ _ h)).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- **The inclusion `Sm/S ⥤ Sch/S` is continuous**: a Nisnevich sheaf on all `S`-schemes restricts to one. -/
instance : (MorphismProperty.Over.forget @Smooth ⊤ S).IsContinuous (smNisnevichTopology S)
    (nisnevichTopology.over S) where
  op_comp_isSheaf_of_types G := by
    let L := MorphismProperty.Over.forget @Smooth ⊤ S
    let K := nisnevichPrecoverage.{u}.comap (L ⋙ CategoryTheory.Over.forget S)
    have e : smNisnevichTopology S = K.toGrothendieck :=
      (toGrothendieck_comap_forget_eq_restrictedTopology _ nisnevichPrecoverage_le_smooth).symm
    have hsm : ∀ {X : SmSite S} {R : Presieve X}, R ∈ K X → ∀ {Y} (f : Y ⟶ X), R f →
        Smooth f.left := fun {X R} hR Y f hf ↦
      nisnevichPrecoverage_le_smooth _ hR (Presieve.map_map hf)
    have h1 : K.HasPullbacks := ⟨fun {X Y R} f hR ↦ ⟨fun {Z} g hg ↦
      have := hsm hR g hg
      hasPullback_of_smooth g f⟩⟩
    have h2 : K.IsStableUnderBaseChange := ⟨fun {ι X U} f hR Y g P p₁ p₂ h ↦ by
      have hR' : Presieve.map _ _ ∈ nisnevichPrecoverage _ := hR
      rw [Presieve.map_ofArrows] at hR'
      change Presieve.map _ _ ∈ nisnevichPrecoverage _
      rw [Presieve.map_ofArrows]
      refine Precoverage.mem_coverings_of_isPullback _ hR' g.left _ (fun i ↦ (p₂ i).left) fun i ↦ ?_
      have := hsm hR (f i) ⟨i⟩
      exact (isPullback_left (h i).flip).flip⟩
    rw [e, Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
    intro X R hR
    obtain ⟨ι, U, f, rfl⟩ := R.exists_eq_ofArrows
    have hG : (Presieve.ofArrows _ fun i ↦ L.map (f i)).IsSheafFor G.obj := by
      refine ((isSheaf_iff_isSheaf_of_type _ _).1 G.property).isSheafFor _ ?_
      rw [nisnevichTopology, over_toGrothendieck_eq_toGrothendieck_comap_forget]
      refine Precoverage.generate_mem_toGrothendieck
        (R := Presieve.ofArrows (fun i ↦ L.obj (U i)) fun i ↦ L.map (f i)) ?_
      have hR' : Presieve.map _ _ ∈ nisnevichPrecoverage _ := hR
      change Presieve.map _ _ ∈ nisnevichPrecoverage _
      rw [Presieve.map_ofArrows] at hR' ⊢
      exact hR'
    rw [Presieve.isSheafFor_arrows_iff] at hG ⊢
    intro x hx
    refine hG x fun i j Z gi gj w ↦ ?_
    have := hsm hR (f i) ⟨i⟩
    obtain ⟨Q, p, q, h, h'⟩ := exists_isPullback_of_smooth (f i) (f j)
    let l : Z ⟶ L.obj Q := CategoryTheory.Over.homMk
      (h'.lift gi.left gj.left (congrArg CommaMorphism.left w)) (by
        have := MorphismProperty.Over.w p
        change _ ≫ Q.hom = _
        rw [← this]
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (U i).hom) (h'.lift_fst _ _ _)).trans (CategoryTheory.Over.w gi)))
    have e1 : gi = l ≫ L.map p := by ext; exact (h'.lift_fst _ _ _).symm
    have e2 : gj = l ≫ L.map q := by ext; exact (h'.lift_snd _ _ _).symm
    have := congrArg (G.obj.map l.op) (hx i j Q p q h.w)
    rw [e1, e2, op_comp, op_comp, G.obj.map_comp, G.obj.map_comp]
    exact this

/-- The sheaf of units `𝔾ₘ : U ↦ Γ(U, 𝒪_U)ˣ` on the smooth `S`-schemes: TauCeti's fpqc sheaf `𝔾ₘ` on
all `S`-schemes, restricted. -/
def GmOn (S : Scheme.{u}) : AbSheafOn S :=
  ((MorphismProperty.Over.forget @Smooth ⊤ S).sheafPushforwardContinuous AddCommGrpCat.{u}
    (smNisnevichTopology S) (nisnevichTopology.over S)).obj
    ⟨(Scheme.Gm S).obj, (Scheme.Gm S).property.of_le fun _ _ h ↦ by
      rw [GrothendieckTopology.mem_over_iff] at h ⊢
      exact proetaleTopology_le_fpqcTopology _ (etaleTopology_le_proetaleTopology _
        (nisnevichTopology_le_etaleTopology _ h))⟩

/-- The sections of `𝔾ₘ` over `U` are the units of the global functions. -/
theorem GmOn_obj (S : Scheme.{u}) (U : SmSite S) :
    (GmOn S).obj.obj (op U) = AddCommGrpCat.of (Additive Γ(U.left, ⊤)ˣ) := rfl

variable (k : Type u) [CommRing k]

/-- The sheaf of units `𝔾ₘ : U ↦ Γ(U, 𝒪_U)ˣ` on the smooth `k`-schemes. -/
def GmSheaf : AbSheaf k := GmOn (Spec (CommRingCat.of k))

/-- The sections of `𝔾ₘ` over `Spec k` are the units of `k`. -/
def GmSheaf.sectionsEquiv : (GmSheaf k).sections ≃+ Additive kˣ :=
  (Units.mapEquiv (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toMulEquiv).toAdditive

/-! ### The sheafified presheaf -/

/-- The presheaf of units on `Sm/k`, sheafified: the definition of `GmSheaf k` until 2026-12-16. -/
def GmSheafified : AbSheaf k :=
  (presheafToSheaf _ _).obj
    ((MorphismProperty.Over.forget @Smooth ⊤ _).op ⋙ (Scheme.Gm (Spec (CommRingCat.of k))).obj)

/-- **`𝔾ₘ` is its sheafification**: the presheaf of units is a sheaf already. -/
def gmSheafIsoSheafified : GmSheaf k ≅ GmSheafified k :=
  sheafificationIso (GmSheaf k)

/-- The isomorphism with the former definition is the sheafification map. -/
theorem toSheafify_gmSheafIsoSheafified :
    (gmSheafIsoSheafified k).hom.hom = toSheafify _ (GmSheaf k).obj := rfl

/-- The sections over `Spec k` of the two definitions agree. -/
def gmSheafifiedSectionsEquiv : (GmSheaf k).sections ≃+ (GmSheafified k).sections :=
  (((sheafToPresheaf _ _).mapIso (gmSheafIsoSheafified k)).app _).addCommGroupIsoToAddEquiv

variable {k} in
/-- A sheaf of sets is isomorphic to one exactly if it is isomorphic to the other: the atlas statement
on `π_{0,0}` of `𝔾ₘ` does not depend on the definition. -/
theorem setSheafIso_gmSheaf_iff (F : SetSheaf k) :
    SetSheaf.Iso F (GmSheaf k).toSet ↔ SetSheaf.Iso F (GmSheafified k).toSet := by
  have i : (GmSheaf k).toSet ≅ (GmSheafified k).toSet :=
    (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (Functor.isoWhiskerRight ((sheafToPresheaf _ _).mapIso (gmSheafIsoSheafified k))
        (forget AddCommGrpCat))
  exact ⟨fun ⟨e⟩ ↦ ⟨e ≪≫ i⟩, fun ⟨e⟩ ↦ ⟨e ≪≫ i.symm⟩⟩

end AtlasOfSpheres

end
