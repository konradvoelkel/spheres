import AtlasOfSpheres.Theory.Motivic.GmSmashSheaf
import AtlasOfSpheres.Theory.Motivic.MotivicGm

/-!
# `Q_q` is `𝔸¹`-invariant

The local model `Q_q` of `𝔾ₘ^{∧q}` (`gmSmashModel`) takes the projection `V × 𝔸¹ ⟶ V` to a
bijection, for every smooth `k`-scheme `V` of finite type (`isIso_gmSmashModel_map_affineLineπ`).
A section of `Q_q` is a clopen live part and a tuple of units, and both come from `V`:

* units: an invertible function on `𝔸¹ × X` with value `1` on the zero section is `1`, for reduced
  `X` (`eq_one_of_unitsMap_zero`, `GmLaurent.lean`), so `u = π^* z^* u`;
* clopen parts: an idempotent polynomial over a reduced ring is constant
  (`mvPolynomial_eq_C_of_isIdempotentElem`), so an idempotent function `e` on `𝔸¹ × X` is
  `π^* z^* e` (`eq_pull_zero_of_isIdempotentElem`), and a clopen part `Z` of `𝔸¹ × X` is the preimage of `z⁻¹ Z`
  (`preimage_zero_clopen`), through the function that is `1` on `Z` and `0` off it.

## Not here

The homotopy of `Q_q` (`MotivicDiscreteLoops.lean` once `Q_q` is a space), and the comparison of
homotopy sheaves along `𝔾ₘ^{∧q} → Q_q`.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace AtlasOfSpheres

/-! ### Idempotent polynomials -/

/-- **An idempotent polynomial over a reduced ring is constant**: modulo every prime ideal it is `0`
or `1`, so its other coefficients lie in every prime ideal, and are nilpotent. -/
theorem mvPolynomial_eq_C_of_isIdempotentElem {n A : Type*} [CommRing A] [IsReduced A]
    {f : MvPolynomial n A} (hf : IsIdempotentElem f) :
    f = MvPolynomial.C (MvPolynomial.constantCoeff f) := by
  classical
  ext m
  rw [MvPolynomial.coeff_C]
  split_ifs with hm
  · rw [hm, MvPolynomial.constantCoeff_eq]
  · refine IsReduced.eq_zero _ ?_
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro p (hp : p.IsPrime)
    have hf' := hf.map (MvPolynomial.map (σ := n) (Ideal.Quotient.mk p))
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 hf' with h | h
    · have := congrArg (fun g ↦ g.coeff m) h
      rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero] at this
      exact Ideal.Quotient.eq_zero_iff_mem.1 this
    · have := congrArg (fun g ↦ g.coeff m) h
      simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_one, hm, ↓reduceIte] at this
      exact Ideal.Quotient.eq_zero_iff_mem.1 this

/-! ### Idempotent functions on the affine line -/

section Idempotent

variable {X : Scheme.{u}} {A : CommRingCat.{u}}

/-- Pulling a function back along a composite. -/
lemma appTop_comp_apply {Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (s : Γ(Z, ⊤)) :
    (f ≫ g).appTop s = f.appTop (g.appTop s) := by
  rw [Scheme.Hom.comp_appTop]
  rfl

/-- An idempotent function on `𝔸ⁿ × Spec A` with value `0` on the zero section is `0`, for a reduced
ring `A`. -/
lemma eq_zero_of_isIdempotentElem_spec [IsReduced A] (n : Type u) (e : Γ(𝔸(n; Spec A), ⊤))
    (he : IsIdempotentElem e)
    (h : (AffineSpace.homOfVector (𝟙 (Spec A)) (0 : n → Γ(Spec A, ⊤))).appTop e = 0) :
    e = 0 := by
  let ι := AffineSpace.SpecIso n A
  let e' := ι.inv.appTop e
  let F : MvPolynomial n A := (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial n A))).hom e'
  let ε : CommRingCat.of (MvPolynomial n A) ⟶ A :=
    CommRingCat.ofHom (MvPolynomial.eval (0 : n → A))
  have hε : Spec.map ε ≫ ι.inv =
      AffineSpace.homOfVector (𝟙 (Spec A)) (0 : n → Γ(Spec A, ⊤)) := by
    refine AffineSpace.hom_ext ?_ fun i ↦ ?_
    · rw [Category.assoc, AffineSpace.SpecIso_inv_over, AffineSpace.homOfVector_over,
        ← Spec.map_comp, ← Spec.map_id]
      congr 1
      ext a
      exact MvPolynomial.eval_C a
    · rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop]
      refine (congrArg (Spec.map ε).appTop (AffineSpace.SpecIso_inv_appTop_coord A i)).trans ?_
      refine (congrArg (fun ψ : _ ⟶ Γ(Spec A, ⊤) ↦ ψ.hom (MvPolynomial.X i))
        (toRing_specMap ε)).trans ?_
      exact (congrArg (Scheme.ΓSpecIso A).inv (MvPolynomial.eval_X i)).trans (map_zero _)
  have h₁ : (Spec.map ε).appTop e' = 0 := by
    rw [← appTop_comp_apply, hε]
    exact h
  have h₂ : ε F = 0 := by
    have := congrArg (fun φ ↦ φ.hom e') (Scheme.ΓSpecIso_naturality ε)
    simp only [CommRingCat.comp_apply] at this
    rw [h₁, map_zero] at this
    exact this.symm
  have hF : IsIdempotentElem F := (he.map ι.inv.appTop.hom).map _
  have h₃ : F = 0 := by
    rw [mvPolynomial_eq_C_of_isIdempotentElem hF, ← MvPolynomial.eval_zero]
    exact (congrArg MvPolynomial.C h₂).trans (map_zero _)
  have h₄ : e' = 0 := by
    rw [← Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial n A))) e']
    exact (congrArg _ h₃).trans (map_zero _)
  have h₅ : e = ι.hom.appTop e' := by
    rw [← appTop_comp_apply, ι.hom_inv_id, Scheme.Hom.id_appTop]
    rfl
  rw [h₅, h₄, map_zero]

/-- **An idempotent function on `𝔸ⁿ × X` with value `0` on the zero section is `0`**, for a reduced
scheme `X`. -/
theorem eq_zero_of_isIdempotentElem [IsReduced X] (n : Type u) (e : Γ(𝔸(n; X), ⊤))
    (he : IsIdempotentElem e)
    (h : (AffineSpace.homOfVector (𝟙 X) (0 : n → Γ(X, ⊤))).appTop e = 0) : e = 0 := by
  let 𝒰 := X.affineOpenCover
  let 𝒱 := 𝒰.openCover.pullback₁ (𝔸(n; X) ↘ X)
  refine Scheme.OpenCover.ext_elem _ _ 𝒱 fun i ↦ ?_
  let g : Spec (𝒰.X i) ⟶ X := 𝒰.f i
  have hr : _root_.IsReduced (𝒰.X i) := by
    have : IsOpenImmersion g := 𝒰.map_prop i
    have := isReduced_of_isOpenImmersion g
    exact (affine_isReduced_iff _).1 this
  have hcomm : AffineSpace.homOfVector (𝟙 (Spec (𝒰.X i))) (0 : n → Γ(Spec (𝒰.X i), ⊤)) ≫
      AffineSpace.map n g = g ≫ AffineSpace.homOfVector (𝟙 X) (0 : n → Γ(X, ⊤)) := by
    refine AffineSpace.hom_ext (by simp) fun j ↦ ?_
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    refine (congrArg (Scheme.Hom.appTop _) (AffineSpace.map_appTop_coord g j)).trans ?_
    refine (AffineSpace.homOfVector_appTop_coord _ _ j).trans ?_
    exact ((congrArg g.appTop (AffineSpace.homOfVector_appTop_coord (𝟙 X) (0 : n → Γ(X, ⊤))
      j)).trans (map_zero g.appTop.hom)).symm
  have e₁ : (AffineSpace.map n g).appTop e = 0 := by
    refine eq_zero_of_isIdempotentElem_spec n _ (he.map _) ?_
    rw [← appTop_comp_apply, hcomm, appTop_comp_apply, h, map_zero]
  let q : 𝒱.X i ≅ 𝔸(n; Spec (𝒰.X i)) :=
    (IsPullback.of_hasPullback (𝔸(n; X) ↘ X) g).isoIsPullback _ _ (AffineSpace.isPullback_map g)
  have hq : q.hom ≫ AffineSpace.map n g = 𝒱.f i := IsPullback.isoIsPullback_hom_fst _ _ _ _
  change (𝒱.f i).appTop e = (𝒱.f i).appTop 0
  rw [← hq, appTop_comp_apply, e₁, map_zero, map_zero]

/-- **An idempotent function on `𝔸ⁿ × X` is pulled back from `X`**, for a reduced scheme `X`: it
is `π^* z^* e`, with `z` the zero section. -/
theorem eq_pull_zero_of_isIdempotentElem [IsReduced X] (n : Type u) (e : Γ(𝔸(n; X), ⊤))
    (he : IsIdempotentElem e) :
    e = (𝔸(n; X) ↘ X).appTop
      ((AffineSpace.homOfVector (𝟙 X) (0 : n → Γ(X, ⊤))).appTop e) := by
  set z := AffineSpace.homOfVector (𝟙 X) (0 : n → Γ(X, ⊤))
  set e' := (𝔸(n; X) ↘ X).appTop (z.appTop e)
  have hz : z.appTop e' = z.appTop e := by
    rw [← appTop_comp_apply, AffineSpace.homOfVector_over, Scheme.Hom.id_appTop]
    rfl
  have he' : IsIdempotentElem e' := (he.map _).map _
  have hze : IsIdempotentElem (z.appTop e) := he.map _
  have key {a b : Γ(𝔸(n; X), ⊤)} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
      (hab : z.appTop a = z.appTop b) : a * (1 - b) = 0 := by
    refine eq_zero_of_isIdempotentElem n _ (ha.mul hb.one_sub) ?_
    rw [map_mul, map_sub, map_one, hab, mul_sub, mul_one, (hb.map _).eq, sub_self]
  have h₁ := key he he' hz.symm
  have h₂ := key he' he hz
  rw [mul_sub, mul_one, sub_eq_zero] at h₁ h₂
  rw [h₁, mul_comm, ← h₂]

/-! ### Clopen parts and units of the affine line -/

/-- **A clopen part of `𝔸ⁿ × X` is pulled back from `X`**, for a reduced scheme `X`: it is the
preimage of its intersection with the zero section. The function that is `1` on `Z` and `0` off it
is idempotent, so it is pulled back from `X`. -/
theorem preimage_zero_clopen [IsReduced X] (n : Type u) {Z : Set 𝔸(n; X)} (hZ : IsClopen Z) :
    ((𝔸(n; X) ↘ X) ≫ AffineSpace.homOfVector (𝟙 X) (0 : n → Γ(X, ⊤))) ⁻¹' Z = Z := by
  set g := (𝔸(n; X) ↘ X) ≫ AffineSpace.homOfVector (𝟙 X) (0 : n → Γ(X, ⊤))
  obtain ⟨e, he⟩ := exists_piecewise Z hZ 1 0
  have hidem : IsIdempotentElem e := TopCat.Presheaf.section_ext (𝔸(n; X)).sheaf _ _ _
    fun x _ ↦ by
      change 𝔸(n; X).presheaf.germ ⊤ x trivial (e * e) = 𝔸(n; X).presheaf.germ ⊤ x trivial e
      rw [map_mul, he x]
      split_ifs <;> simp
  have hg : g.appTop e = e := by
    rw [appTop_comp_apply]
    exact (eq_pull_zero_of_isIdempotentElem n e hidem).symm
  have hg' : g.appTop (1 - e) = 1 - e := by rw [map_sub, map_one, hg]
  have hloc (x : 𝔸(n; X)) : x ∈ Z ↔ x ∈ oneLocus e := by
    rw [mem_oneLocus, he x]
    split_ifs with hx
    · exact ⟨fun _ ↦ map_one _, fun _ ↦ hx⟩
    · rw [map_zero]
      exact ⟨fun h ↦ absurd h hx, fun h ↦ absurd h zero_ne_one⟩
  have hloc' (x : 𝔸(n; X)) : x ∉ Z ↔ x ∈ oneLocus (1 - e) := by
    rw [mem_oneLocus, map_sub, map_one, he x]
    split_ifs with hx
    · rw [map_one, sub_self]
      exact ⟨fun h ↦ absurd hx h, fun h ↦ absurd h.symm one_ne_zero⟩
    · rw [map_zero, sub_zero]
      exact ⟨fun _ ↦ rfl, fun _ ↦ hx⟩
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have := preimage_oneLocus_subset g e ((hloc _).1 hx)
    rw [hg] at this
    exact (hloc x).2 this
  · by_contra hx'
    have := preimage_oneLocus_subset g (1 - e) ((hloc' (g x)).1 hx')
    rw [hg'] at this
    exact (hloc' x).2 this hx

/-- **An invertible function on `𝔸ⁿ × X` is pulled back from `X`**, for a reduced scheme `X`. -/
theorem unitsMap_pull_zero [IsReduced X] (n : Type u) (v : Γ(𝔸(n; X), ⊤)ˣ) :
    unitsMap ((𝔸(n; X) ↘ X) ≫ AffineSpace.homOfVector (𝟙 X) (0 : n → Γ(X, ⊤))) v = v := by
  set z := AffineSpace.homOfVector (𝟙 X) (0 : n → Γ(X, ⊤))
  refine (div_eq_one.1 (eq_one_of_unitsMap_zero n _ ?_)).symm
  rw [map_div, ← unitsMap_comp, ← Category.assoc, AffineSpace.homOfVector_over, Category.id_comp,
    div_self']

end Idempotent

/-! ### `Q_q` on the affine line -/

variable {k : Type u} [Field k] {q : ℕ}

local notation "𝒮" => Spec (CommRingCat.of k)

/-- **`Q_q` is `𝔸¹`-invariant**: the projection `V × 𝔸¹ ⟶ V` gives a bijection of sections. Pulling
back along the zero section is the inverse: a section over `V × 𝔸¹` is the pull-back of its
restriction to the zero section, as its live part and its units are. -/
theorem isIso_gmSmashModel_map_affineLineπ (U : SmFtSite 𝒮) :
    IsIso ((gmSmashModel k q).map U.affineLineπ.op) := by
  have hg : (U.affineLineπ ≫ U.affineLineZero).hom.left =
      (𝔸(PUnit.{u + 1}; U.obj.left) ↘ U.obj.left) ≫
        AffineSpace.homOfVector (𝟙 U.obj.left) (0 : PUnit.{u + 1} → Γ(U.obj.left, ⊤)) := rfl
  rw [isIso_iff_bijective]
  refine ⟨fun x y h ↦ ?_, fun s ↦ ?_⟩
  · have := congrArg ((gmSmashModel k q).map U.affineLineZero.op) h
    simpa only [← Functor.map_comp_apply, ← op_comp, U.affineLineZero_π, op_id,
      Functor.map_id_apply] using this
  · induction s using Quotient.inductionOn with | h r => ?_
    refine ⟨(gmSmashModel k q).map U.affineLineZero.op ⟦r⟧, ?_⟩
    change ⟦GmSmashRep.pull U.affineLineπ (GmSmashRep.pull U.affineLineZero r)⟧ = ⟦r⟧
    rw [← GmSmashRep.pull_comp]
    have he (i : Fin q) : unitsMap (U.affineLineπ ≫ U.affineLineZero).hom.left (r.entry i) =
        r.entry i := by
      rw [hg]
      exact unitsMap_pull_zero _ _
    congr 1
    refine GmSmashRep.ext ?_ (funext he)
    ext x
    simp only [GmSmashRep.pull, Set.mem_sdiff, Set.mem_preimage, Set.mem_iUnion, not_exists, he]
    have hl : (U.affineLineπ ≫ U.affineLineZero).hom.left ⁻¹' r.live = r.live := by
      rw [hg]
      exact preimage_zero_clopen _ r.isClopen_live
    rw [← Set.mem_preimage, hl]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i hi ↦ Set.disjoint_left.1 (r.disjoint i) h hi⟩⟩

end AtlasOfSpheres

end
