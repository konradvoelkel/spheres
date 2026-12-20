import AtlasOfSpheres.Theory.Motivic.GmSmashCompare
import AtlasOfSpheres.Theory.Motivic.MotivicHomotopy

/-!
# `𝔾ₘ^{∧q}` and `Q_q` have the same Nisnevich sheaf

The comparison map `𝔾ₘ^{∧q} → Q_q` on vertices (`gmSmashToModelNat`, `GmSmashCompare.lean`) is
locally bijective for the Nisnevich topology on the affine smooth `k`-schemes, where the sheaves of
the atlas are made (`nisSheafify`). So it becomes an isomorphism of Nisnevich sheaves of sets
(`isIso_nisSheafify_map_gmSmashToModelNat`): `Q_q` is the sheaf of `𝔾ₘ^{∧q}` on vertices.

The covers are finite families of clopen parts, refined by affine opens
(`AffSmSite.mem_nisnevichTopology_of_cover`):

* locally surjective: a section of `Q_q` with live part `L` is the image of the class of its entries
  on `L`, and the base point off `L`;
* locally injective: two classes with the same image agree on the live part, where their entries
  agree, and both are the base point where an entry is locally `1`.

## Not here

The `𝔸¹`-invariance of `Q_q`; the comparison of homotopy sheaves along the map.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite TauCeti Simplicial MorphismProperty

noncomputable section

namespace AtlasOfSpheres

/-! ### Covers by open parts -/

namespace AffSmSite

variable {S : Scheme.{u}}

/-- **A sieve on an affine smooth scheme that contains every map landing in one of the parts of
an open cover is a Nisnevich cover.** The parts are refined by affine opens. -/
theorem mem_nisnevichTopology_of_cover {U : AffSmSite S} {ι : Type*}
    (L : ι → ((toSm S).obj U).left.Opens) (hcov : ∀ x, ∃ i, x ∈ L i) (T : Sieve U)
    (hT : ∀ ⦃W : AffSmSite S⦄ (f : W ⟶ U), (∃ i, Set.range ((toSm S).map f).left ⊆ L i) → T f) :
    T ∈ nisnevichTopology S U := by
  have hU : Smooth ((toSm S).obj U).hom := ((toSm S).obj U).prop
  let 𝒰 (i : ι) := (L i : Scheme.{u}).affineOpenCover
  let g (p : Σ i, (𝒰 i).I₀) : Spec ((𝒰 p.1).X p.2) ⟶ ((toSm S).obj U).left :=
    (𝒰 p.1).f p.2 ≫ (L p.1).ι
  have hg (p : Σ i, (𝒰 i).I₀) : Smooth (g p ≫ ((toSm S).obj U).hom) :=
    inferInstanceAs (Smooth (((𝒰 p.1).f p.2 ≫ (L p.1).ι) ≫ ((toSm S).obj U).hom))
  let V (p : Σ i, (𝒰 i).I₀) : AffSmSite S :=
    Scheme.affineOverMk (g p ≫ ((toSm S).obj U).hom) (hg p)
  let a (p : Σ i, (𝒰 i).I₀) : (toSm S).obj (V p) ⟶ (toSm S).obj U :=
    MorphismProperty.Over.homMk (g p)
  have hsub : Sieve.ofArrows _ a ≤ T.functorPushforward (toSm S) := by
    rintro _ _ ⟨_, b, c, ⟨p⟩, rfl⟩
    refine ⟨V p, (toSm S).preimage (a p), b, hT _ ⟨p.1, ?_⟩, by simp⟩
    rw [Functor.map_preimage]
    rintro _ ⟨y, rfl⟩
    exact (Scheme.Opens.range_ι (L p.1)).subset ⟨_, rfl⟩
  have hcov' : TauCeti.AlgebraicGeometry.Scheme.IsNisnevichCovering fun p ↦ (a p).left := by
    refine TauCeti.AlgebraicGeometry.Scheme.isNisnevichCovering_of_zariski
      ((Scheme.ofArrows_mem_precoverage_iff _).2 ⟨fun x ↦ ?_, fun p ↦ ?_⟩)
    · obtain ⟨i, hi⟩ := hcov x
      obtain ⟨y, rfl⟩ : x ∈ Set.range (L i).ι := (Scheme.Opens.range_ι (L i)).symm ▸ hi
      obtain ⟨j, z, hz⟩ := (𝒰 i).openCover.exists_eq y
      exact ⟨⟨i, j⟩, z, by rw [← hz]; rfl⟩
    · exact inferInstanceAs (IsOpenImmersion (g p))
  rw [nisnevichTopology, Functor.mem_inducedTopology_iff_of_isCoverDense]
  exact GrothendieckTopology.superset_covering _ hsub
    (ofArrows_mem_smNisnevichTopology a hcov')

end AffSmSite

/-! ### Units pulled back into a part -/

section Units

variable {X Y : Scheme.{u}}

/-- **A unit that is locally `1` everywhere is `1`.** -/
lemma eq_one_of_unitLocus_eq_univ {a : Γ(X, ⊤)ˣ} (h : unitLocus a = Set.univ) : a = 1 :=
  Units.ext (TopCat.Presheaf.section_ext X.sheaf _ _ _ fun x _ ↦ by
    have hx : x ∈ unitLocus a := h ▸ Set.mem_univ x
    rw [Units.val_one, map_one]
    exact hx)

/-- A unit pulled back along a map into the locus where it is locally `1` is `1`. -/
lemma unitsMap_eq_one_of_range_subset (f : Y ⟶ X) {a : Γ(X, ⊤)ˣ}
    (h : Set.range f ⊆ unitLocus a) : unitsMap f a = 1 :=
  eq_one_of_unitLocus_eq_univ
    (Set.eq_univ_of_forall fun y ↦ preimage_unitLocus_subset f a (h ⟨y, rfl⟩))

/-- Two units that agree near the range of a map agree after pulling back along it. -/
lemma unitsMap_eq_of_range_subset (f : Y ⟶ X) {a b : Γ(X, ⊤)ˣ}
    (h : Set.range f ⊆ unitLocus (a * b⁻¹)) : unitsMap f a = unitsMap f b := by
  have := unitsMap_eq_one_of_range_subset f h
  rw [map_mul, map_inv] at this
  exact mul_inv_eq_one.1 this

end Units

/-! ### Pulling vertices back into a part -/

variable {k : Type u} [Field k] {q : ℕ}

local notation "𝒮" => Spec (CommRingCat.of k)

variable (k q) in
/-- The presheaf of sets of the vertices of `𝔾ₘ^{∧q}` on `SmFt/k`. -/
abbrev gmSmashVertexPresheaf : (SmFtSite 𝒮)ᵒᵖ ⥤ Type u :=
  gmSmashFt 𝒮 q ⋙ Under.forget _ ⋙ (evaluation _ _).obj (op ⦋0⦌)

/-- A class pulled back into the locus of one of its units is the base point. -/
lemma gmSmashVertex_pull_eq_point {V W : SmFtSite 𝒮} (f : W ⟶ V)
    (t : Fin q → ((SmFtSite.toSm 𝒮).obj V ⟶ gmSm 𝒮)) (i : Fin q)
    (h : Set.range f.hom.left ⊆ unitLocus (gmPointsEquiv V (t i))) :
    (gmSmashVertexPresheaf k q).map f.op (gmSmashVertex 𝒮 q t) =
      basepoint 𝒮 (gmSmashPow 𝒮 q) (op ((SmFtSite.toSm 𝒮).obj W)) := by
  refine (gmSmashVertex_naturality _ t).trans ((gmSmashVertex_eq_point_iff _).2 ⟨i, ?_⟩)
  refine (gmPointsEquiv_eq_one_iff ((SmFtSite.toSm 𝒮).map f ≫ t i)).1 ?_
  rw [gmPointsEquiv_naturality]
  exact unitsMap_eq_one_of_range_subset _ h

/-- The base point pulls back to the base point. -/
lemma gmSmashVertexPresheaf_map_point {V W : SmFtSite 𝒮} (f : W ⟶ V) :
    (gmSmashVertexPresheaf k q).map f.op
        (basepoint 𝒮 (gmSmashPow 𝒮 q) (op ((SmFtSite.toSm 𝒮).obj V))) =
      basepoint 𝒮 (gmSmashPow 𝒮 q) (op ((SmFtSite.toSm 𝒮).obj W)) :=
  PointedSSet.app_point _ _

/-- Two classes whose units agree near the range of a map agree after pulling back along it. -/
lemma gmSmashVertex_pull_eq {V W : SmFtSite 𝒮} (f : W ⟶ V)
    (t t' : Fin q → ((SmFtSite.toSm 𝒮).obj V ⟶ gmSm 𝒮))
    (h : ∀ i, Set.range f.hom.left ⊆
      unitLocus (gmPointsEquiv V (t i) * (gmPointsEquiv V (t' i))⁻¹)) :
    (gmSmashVertexPresheaf k q).map f.op (gmSmashVertex 𝒮 q t) =
      (gmSmashVertexPresheaf k q).map f.op (gmSmashVertex 𝒮 q t') := by
  refine (gmSmashVertex_naturality _ t).trans (Eq.trans ?_ (gmSmashVertex_naturality _ t').symm)
  refine congrArg _ (funext fun i ↦ (gmPointsEquiv W).injective ?_)
  change gmPointsEquiv W ((SmFtSite.toSm 𝒮).map f ≫ t i) =
    gmPointsEquiv W ((SmFtSite.toSm 𝒮).map f ≫ t' i)
  rw [gmPointsEquiv_naturality, gmPointsEquiv_naturality]
  exact unitsMap_eq_of_range_subset _ (h i)

/-! ### Local bijectivity on the affine site -/

variable (k q) in
/-- The comparison map on the affine smooth `k`-schemes. -/
abbrev gmSmashToModelAff :
    (AffSmSite.toSmFt 𝒮).op ⋙ gmSmashVertexPresheaf k q ⟶
      (AffSmSite.toSmFt 𝒮).op ⋙ gmSmashModel k q :=
  Functor.whiskerLeft (AffSmSite.toSmFt 𝒮).op (gmSmashToModelNat k q)

/-- An open part of an affine smooth scheme, from an open set of its scheme. -/
abbrev affOpens {U : AffSmSite 𝒮} (s : Set ((AffSmSite.toSmFt 𝒮).obj U).scheme) (hs : IsOpen s) :
    ((AffSmSite.toSm 𝒮).obj U).left.Opens := ⟨s, hs⟩

/-- **The comparison map is locally injective.** -/
instance : Presheaf.IsLocallyInjective (AffSmSite.nisnevichTopology 𝒮) (gmSmashToModelAff k q) where
  equalizerSieve_mem {X} x y h := by
    let V := (AffSmSite.toSmFt 𝒮).obj X.unop
    change gmSmashToModel (k := k) (V := V) x = gmSmashToModel y at h
    -- a class with the base point as image is the base point near each locus of its units
    have hpt (t : Fin q → ((SmFtSite.toSm 𝒮).obj V ⟶ gmSm 𝒮))
        (h : gmSmashToModel (k := k) (gmSmashVertex 𝒮 q t) = gmSmashModel.point (op V)) :
        Presheaf.equalizerSieve (F := (AffSmSite.toSmFt 𝒮).op ⋙ gmSmashVertexPresheaf k q)
          (X := X) (gmSmashVertex 𝒮 q t) (basepoint 𝒮 (gmSmashPow 𝒮 q) _) ∈
          AffSmSite.nisnevichTopology 𝒮 X.unop := by
      rw [gmSmashToModel_vertex] at h
      obtain ⟨hl, -⟩ := Quotient.exact h
      refine AffSmSite.mem_nisnevichTopology_of_cover
        (fun i ↦ affOpens (U := X.unop) (unitLocus (gmPointsEquiv V (t i))) (isOpen_oneLocus _))
        (fun z ↦ ?_) _ fun W f ⟨i, hi⟩ ↦ ?_
      · have hz : z ∈ ⋃ i, unitLocus (gmPointsEquiv V (t i)) := by
          by_contra hz
          have hz' : z ∈ (GmSmashRep.point (k := k) (q := q) V).live := by
            rw [← hl]
            exact hz
          exact hz'
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
        exact ⟨i, hi⟩
      · exact (gmSmashVertex_pull_eq_point ((AffSmSite.toSmFt 𝒮).map f) t i hi).trans
          (gmSmashVertexPresheaf_map_point _).symm
    rcases gmSmashVertex_normal x with rfl | ⟨t, -, rfl⟩ <;>
      rcases gmSmashVertex_normal y with rfl | ⟨t', -, rfl⟩
    · exact AffSmSite.mem_nisnevichTopology_of_cover (fun _ : Unit ↦ ⊤) (fun _ ↦ ⟨(), trivial⟩) _
        fun _ _ _ ↦ rfl
    · have h' : gmSmashToModel (k := k) (gmSmashVertex 𝒮 q t') = gmSmashModel.point (op V) :=
        h.symm.trans (gmSmashToModel_point V)
      have := hpt t' h'
      exact GrothendieckTopology.superset_covering _ (fun _ _ hf ↦ Eq.symm hf) this
    · exact hpt t (h.trans (gmSmashToModel_point V))
    · rw [gmSmashToModel_vertex, gmSmashToModel_vertex] at h
      obtain ⟨hl, he⟩ := Quotient.exact h
      let u i := gmPointsEquiv V (t i)
      let u' i := gmPointsEquiv V (t' i)
      have hlive : IsOpen (⋃ i, unitLocus (u i))ᶜ :=
        (isClopen_iUnion_of_finite fun i ↦ isClopen_unitLocus k V (u i)).compl.isOpen
      refine AffSmSite.mem_nisnevichTopology_of_cover
        (fun o : Option (Fin q × Fin q) ↦ match o with
          | none => affOpens (U := X.unop) _ hlive
          | some (i, j) => affOpens (U := X.unop) (unitLocus (u i) ∩ unitLocus (u' j))
              ((isOpen_oneLocus _).inter (isOpen_oneLocus _)))
        (fun z ↦ ?_) _ fun W f ⟨o, ho⟩ ↦ ?_
      · by_cases hz : z ∈ (⋃ i, unitLocus (u i))ᶜ
        · exact ⟨none, hz⟩
        · have hz' : z ∉ (⋃ i, unitLocus (u' i))ᶜ := fun h' ↦ hz (by rw [show
              (⋃ i, unitLocus (u i))ᶜ = (⋃ i, unitLocus (u' i))ᶜ from hl]; exact h')
          obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (not_not.1 hz)
          obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (not_not.1 hz')
          exact ⟨some (i, j), hi, hj⟩
      · rcases o with _ | ⟨i, j⟩
        · exact gmSmashVertex_pull_eq ((AffSmSite.toSmFt 𝒮).map f) t t'
            fun i ↦ ho.trans (he i)
        · exact (gmSmashVertex_pull_eq_point ((AffSmSite.toSmFt 𝒮).map f) t i
            (ho.trans Set.inter_subset_left)).trans
            (gmSmashVertex_pull_eq_point ((AffSmSite.toSmFt 𝒮).map f) t' j
              (ho.trans Set.inter_subset_right)).symm

/-- **The comparison map is locally surjective.** -/
instance : Presheaf.IsLocallySurjective (AffSmSite.nisnevichTopology 𝒮)
    (gmSmashToModelAff k q) where
  imageSieve_mem {U} s := by
    let V := (AffSmSite.toSmFt 𝒮).obj U
    induction s using Quotient.inductionOn with | h r => ?_
    refine AffSmSite.mem_nisnevichTopology_of_cover
      (fun b : Bool ↦ match b with
        | true => affOpens (U := U) r.live r.isClopen_live.isOpen
        | false => affOpens (U := U) r.liveᶜ r.isClopen_live.compl.isOpen)
      (fun z ↦ ?_) _ fun W f ⟨b, hb⟩ ↦ ?_
    · by_cases hz : z ∈ r.live
      exacts [⟨true, hz⟩, ⟨false, hz⟩]
    · let g := ((AffSmSite.toSmFt 𝒮).map f)
      rcases b with _ | _
      · refine ⟨basepoint 𝒮 (gmSmashPow 𝒮 q) _, (gmSmashToModel_point _).trans ?_⟩
        refine Quotient.sound ⟨?_, fun i x hx ↦ absurd hx (Set.notMem_empty x)⟩
        refine (Set.eq_empty_of_forall_notMem fun x hx ↦ ?_).symm
        exact hb ⟨x, rfl⟩ hx.1
      · refine ⟨gmSmashVertex 𝒮 q fun i ↦ (gmPointsEquiv _).symm
          (unitsMap g.hom.left (r.entry i)), ?_⟩
        refine (gmSmashToModel_vertex _).trans (Quotient.sound ⟨?_, fun i x _ ↦ ?_⟩)
        · ext x
          simp only [Equiv.apply_symm_apply, GmSmashRep.pull, Set.mem_compl_iff, Set.mem_iUnion,
            not_exists, Set.mem_sdiff, Set.mem_preimage]
          exact ⟨fun h ↦ ⟨hb ⟨x, rfl⟩, h⟩, fun h ↦ h.2⟩
        · change x ∈ unitLocus (gmPointsEquiv _ ((gmPointsEquiv _).symm
            (unitsMap g.hom.left (r.entry i))) * (unitsMap g.hom.left (r.entry i))⁻¹)
          rw [Equiv.apply_symm_apply, mul_inv_cancel, unitLocus_one]
          trivial

/-- On the essentially small site of affine smooth schemes, a map of presheaves of sets becomes
an isomorphism of sheaves exactly when it is locally bijective. -/
instance : (AffSmSite.nisnevichTopology 𝒮).WEqualsLocallyBijective (Type u) :=
  .ofEssentiallySmall _

/-- The comparison map becomes an isomorphism of Nisnevich sheaves on the affine smooth schemes. -/
theorem W_gmSmashToModelAff :
    (AffSmSite.nisnevichTopology 𝒮).W (gmSmashToModelAff k q) :=
  GrothendieckTopology.W_of_isLocallyBijective _ _

/-- **`𝔾ₘ^{∧q}` and `Q_q` have the same Nisnevich sheaf of sets**: the comparison map on vertices
becomes an isomorphism after sheafification. -/
instance isIso_nisSheafify_map_gmSmashToModelNat :
    IsIso ((nisSheafify 𝒮 (Type u)).map (gmSmashToModelNat k q)) := by
  have : IsIso ((presheafToSheaf (AffSmSite.nisnevichTopology 𝒮) (Type u)).map
      (gmSmashToModelAff k q)) :=
    (GrothendieckTopology.W_iff _ _).1 W_gmSmashToModelAff
  rw [nisSheafify, Functor.comp_map, Functor.comp_map]
  exact Functor.map_isIso _
    ((presheafToSheaf (AffSmSite.nisnevichTopology 𝒮) (Type u)).map (gmSmashToModelAff k q))

end AtlasOfSpheres

end
