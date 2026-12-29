import AtlasOfSpheres.Theory.MilnorWitt.MilnorWittFundamentalIdeal

/-!
# `𝐈¹ = 𝐊ᴹᵂ₁/h` as sheaves

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `k` be a perfect field in which `2` is invertible. The sheaf `𝐈¹` of the atlas is the image of
$`\eta^2 \colon \mathbf{K}^{MW}_1 \to \mathbf{W}` (`FundamentalIdealPow k 1`). The file proves

* *the sequence $`\mathbf{K}^{MW}_1 \xrightarrow{h} \mathbf{K}^{MW}_1 \xrightarrow{\eta^2}
  \mathbf{W}` is exact* (`KMWSm.exact_mulHyp`), already on the sections over every smooth scheme
  (`KMWSm.exists_mulHyp_eq`);
* hence $`\mathbf{K}^{MW}_1/h \cong \mathbf{I}^1` (`kmwModHypIsoFundamentalIdeal`).

## The argument

A section is a family of classes at the generic points, unramified at the points of codimension
one. If $`\eta^2` kills it, each class is a symbol $`[b^2]` by the statement for fields
(`MilnorWittK.toWitt_eq_zero_iff_exists_sq`). The residue of $`[b^2]` has rank `2 v(b)`, so `b` is
a unit at every point of codimension one, the family `[b]` is unramified, and $`h[b] = [b^2]`.

## Generality

Every perfect field in which `2` is invertible. For characteristic `2` the statement for fields is
missing here.

## References

As `MilnorWittFundamentalIdeal.lean`. The passage to sheaves is our own.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti
open scoped WithZero

noncomputable section

namespace AtlasOfSpheres

open MilnorWittK

/-! ## The residue of a square -/

namespace MilnorWittK

/-- The `ε`-integer `n_ε` has rank `n`. -/
theorem rank_qInt {R : Type*} [CommRing R] (n : ℤ) : rank (qInt R n) = n := by
  rw [qInt_eq, map_add, map_mul, map_add, map_one, rank_form, map_intCast, map_intCast]
  simp only [Int.cast_id]
  omega

/-- *If $`[b^2]` has no residue at `v`, then `b` is a unit at `v`*: the residue has rank `2 v(b)`. -/
theorem ord_eq_zero_of_milnorWittResidue_sym_sq {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰)
    (t : Fˣ) (ht : v.ord (t : F) = 1) (b : Fˣ)
    (h : milnorWittResidue v t ht (sym (b * b)) = 0) : v.ord (b : F) = 0 := by
  rw [milnorWittResidue_sym] at h
  have h' := congrArg rank h
  rw [map_mul, rank_qInt, rank_form, mul_one, map_zero, Units.val_mul,
    v.ord_mul (v.ne_zero_iff.2 b.ne_zero) (v.ne_zero_iff.2 b.ne_zero)] at h'
  omega

end MilnorWittK

/-! ## Multiplication by `h` -/

/-- `h = 1 + ⟨-1⟩` as a constant of degree zero. -/
def oneHyp : degree ℤ 0 := ⟨hyp ℤ, add_mem one_mem_degree (form_mem_degree (-1))⟩

variable (k : Type u) [Field k] [PerfectField k]

/-- The multiplication by `h` on the sheaf $`\mathbf{K}^{MW}_n`. -/
def KMWSm.mulHyp (n : ℤ) : KMWSm k n ⟶ KMWSm k n :=
  KMWSm.mulConst k oneHyp n ≫ eqToHom (congrArg (KMWSm k) (zero_add n))

/-- *The sheaf `𝐊ᴹᵂₙ/h`*: the cokernel of the multiplication by `h`. -/
def KMWModHyp (n : ℤ) : AbSheaf k := cokernel (KMWSm.mulHyp k n)

/-- The constant `h` in the Milnor–Witt K-theory of a field. -/
theorem const_oneHyp (F : Type*) [CommRing F] : const oneHyp F = hyp F := by
  change MilnorWittK.map _ (1 + form (-1 : ℤˣ)) = 1 + form (-1)
  have hu : Units.map ((Int.castRingHom F : ℤ →+* F) : ℤ →* F) (-1) = -1 := by ext; simp
  rw [map_add, map_one, map_form, hu]

section Sections

variable {k} (X : SmSite (Spec (CommRingCat.of k)))

/-- The classes of a section of $`\mathbf{K}^{MW}_n` at the generic points. -/
abbrev KMWSm.value {n : ℤ} (α : (KMWSm k n).obj.obj (op X)) (ζ : MinimalPoint X.left) :
    degree (X.left.residueField ζ) n :=
  (show (milnorWittResidueTheory.unramifiedTheory n).sections X.left from α).1 ζ

/-- A section of $`\mathbf{K}^{MW}_n` is determined by its classes. -/
theorem KMWSm.value_injective {n : ℤ} {α β : (KMWSm k n).obj.obj (op X)}
    (h : ∀ ζ : MinimalPoint X.left, (KMWSm.value X α ζ : MilnorWittK (X.left.residueField ζ)) =
      KMWSm.value X β ζ) : α = β :=
  Subtype.ext (funext fun ζ ↦ Subtype.ext (h ζ))

/-- The classes of $`c \cdot \alpha`. -/
theorem KMWSm.value_mulConst {m n : ℤ} (c : degree ℤ m) (α : (KMWSm k n).obj.obj (op X))
    (ζ : MinimalPoint X.left) :
    (KMWSm.value X ((KMWSm.mulConst k c n).hom.app (op X) α) ζ :
      MilnorWittK (X.left.residueField ζ)) = const c _ *
        (KMWSm.value X α ζ : MilnorWittK (X.left.residueField ζ)) := rfl

/-- The classes do not see how the degree is written. -/
theorem KMWSm.value_eqToHom {m n : ℤ} (h : m = n) (α : (KMWSm k m).obj.obj (op X))
    (ζ : MinimalPoint X.left) :
    (KMWSm.value X ((eqToHom (congrArg (KMWSm k) h)).hom.app (op X) α) ζ :
      MilnorWittK (X.left.residueField ζ)) = KMWSm.value X α ζ := by
  subst h
  rfl

/-- The classes of $`h \cdot \alpha`. -/
theorem KMWSm.value_mulHyp {n : ℤ} (α : (KMWSm k n).obj.obj (op X)) (ζ : MinimalPoint X.left) :
    (KMWSm.value X ((KMWSm.mulHyp k n).hom.app (op X) α) ζ :
      MilnorWittK (X.left.residueField ζ)) = hyp _ *
        (KMWSm.value X α ζ : MilnorWittK (X.left.residueField ζ)) := by
  refine (KMWSm.value_eqToHom X (zero_add n) _ ζ).trans ?_
  exact (KMWSm.value_mulConst X oneHyp α ζ).trans (by rw [const_oneHyp])

/-- The classes of $`\eta^2 \alpha`. -/
theorem KMWSm.value_mulEta (α : (KMWSm k 1).obj.obj (op X)) (ζ : MinimalPoint X.left) :
    (KMWSm.value X ((KMWSm.mulConst k (etaPow 2) 1).hom.app (op X) α) ζ :
      MilnorWittK (X.left.residueField ζ)) = eta _ ^ 2 *
        (KMWSm.value X α ζ : MilnorWittK (X.left.residueField ζ)) := by
  refine (KMWSm.value_mulConst X (etaPow 2) α ζ).trans (congrArg (· * _) ?_)
  change MilnorWittK.map _ (eta ℤ ^ 2) = _
  rw [map_pow, map_eta]

variable (k) in
/-- `η² : 𝐊ᴹᵂ₁ ⟶ 𝐖` is the multiplication by the constant `η²`, with the degree rewritten. -/
theorem KMWSm.etaPowToWitt_one : KMWSm.etaPowToWitt k 1 =
    KMWSm.mulConst k (etaPow 2) 1 ≫ eqToHom (congrArg (KMWSm k) (by norm_num)) := rfl

/-- *The sections of $`\mathbf{K}^{MW}_1` that $`\eta^2` kills are the multiples of `h`.* -/
theorem KMWSm.exists_mulHyp_eq [Invertible (2 : k)] (α : (KMWSm k 1).obj.obj (op X))
    (hα : (KMWSm.mulConst k (etaPow 2) 1).hom.app (op X) α = 0) :
    ∃ β, (KMWSm.mulHyp k 1).hom.app (op X) β = α := by
  have key (ζ : MinimalPoint X.left) : ∃ b : (X.left.residueField ζ)ˣ,
      (KMWSm.value X α ζ : MilnorWittK (X.left.residueField ζ)) = sym (b * b) := by
    let φ : k →+* X.left.residueField ζ :=
      (Spec.preimage (X.left.fromSpecResidueField ζ ≫ X.hom)).hom
    have : Invertible (2 : X.left.residueField ζ) :=
      (Invertible.map φ 2).copy 2 (map_ofNat φ 2).symm
    refine (toWitt_eq_zero_iff_exists_sq (KMWSm.value X α ζ).2).1 ?_
    have h : eta _ ^ 2 * (KMWSm.value X α ζ : MilnorWittK (X.left.residueField ζ)) = 0 := by
      rw [← KMWSm.value_mulEta, hα]
      rfl
    have h' := congrArg toWitt h
    rwa [map_mul, map_pow, toWitt_eta, one_pow, one_mul, map_zero] at h'
  choose b hb using key
  have unramified (ζ : MinimalPoint X.left) (y : X.left) (hy : IsDVRPoint X.left y)
      (h : (ζ : X.left) ⤳ y) (hne : (ζ : X.left) ≠ y) :
      (⟨sym (b ζ), sym_mem_degree _⟩ : degree (X.left.residueField ζ) 1) ∈
        milnorWittUnramified (generizationValuation hy h hne) 1 := by
    intro t ht
    have hαu := (milnorWittResidueTheory_mem_unramified_iff _ _).1
      ((show (milnorWittResidueTheory.unramifiedTheory 1).sections X.left from α).2 ζ y hy h hne)
    have hv := ord_eq_zero_of_milnorWittResidue_sym_sq _ t ht (b ζ) (by
      rw [← hb]
      exact hαu t ht)
    rw [milnorWittResidue_sym, hv, MilnorWittK.qInt_zero, zero_mul]
  let β : (milnorWittResidueTheory.unramifiedTheory 1).sections X.left :=
    ⟨fun ζ ↦ (⟨sym (b ζ), sym_mem_degree _⟩ : degree (X.left.residueField ζ) 1),
      fun ζ y hy h hne ↦ (milnorWittResidueTheory_mem_unramified_iff _ _).2
        (unramified ζ y hy h hne)⟩
  refine ⟨β, KMWSm.value_injective X fun ζ ↦ ?_⟩
  refine (KMWSm.value_mulHyp X _ ζ).trans ?_
  rw [hb ζ, sym_mul_self_eq_hyp_mul]

end Sections

/-! ## The exact sequence -/

/-- A monomorphism of sheaves is injective on the sections over every object. -/
theorem AbSheaf.app_injective {k : Type u} [Field k] {F G : AbSheaf k} (f : F ⟶ G) [Mono f]
    (X : (SmSite (Spec (CommRingCat.of k)))ᵒᵖ) : Function.Injective (f.hom.app X) := by
  have h : Mono f.hom := inferInstanceAs (Mono ((sheafToPresheaf _ _).map f))
  exact (AddCommGrpCat.mono_iff_injective _).1 (inferInstanceAs (Mono (f.hom.app X)))

/-- $`\eta^2 h = 0` on $`\mathbf{K}^{MW}_1`. -/
theorem KMWSm.mulHyp_comp_etaPowToWitt : KMWSm.mulHyp k 1 ≫ KMWSm.etaPowToWitt k 1 = 0 := by
  have h : KMWSm.mulHyp k 1 ≫ KMWSm.mulConst k (etaPow 2) 1 = 0 := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X ↦
      AddCommGrpCat.hom_ext (AddMonoidHom.ext fun α ↦ ?_)))
    refine KMWSm.value_injective X.unop fun ζ ↦ ?_
    refine (KMWSm.value_mulEta X.unop ((KMWSm.mulHyp k 1).hom.app X α) ζ).trans ?_
    rw [KMWSm.value_mulHyp, ← mul_assoc, pow_two, mul_assoc (eta _), eta_mul_hyp, mul_zero,
      zero_mul]
    rfl
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans zero_comp)

variable [Invertible (2 : k)]

/-- *The sequence $`\mathbf{K}^{MW}_1 \xrightarrow{h} \mathbf{K}^{MW}_1 \xrightarrow{\eta^2}
\mathbf{W}` is exact.* -/
theorem KMWSm.exact_mulHyp :
    (ShortComplex.mk _ _ (KMWSm.mulHyp_comp_etaPowToWitt k)).Exact := by
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  set f := KMWSm.mulHyp k 1
  set g := KMWSm.etaPowToWitt k 1
  change Epi (kernel.lift g f _)
  have hsurj : Sheaf.IsLocallySurjective (kernel.lift g f
      (KMWSm.mulHyp_comp_etaPowToWitt k)) := by
    refine Presheaf.isLocallySurjective_of_surjective _ _ fun X y ↦ ?_
    have hz : g.hom.app X ((kernel.ι g).hom.app X y) = 0 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (fun t ↦ t.hom) (kernel.condition g)) X) y
    have hz' : (KMWSm.mulConst k (etaPow 2) 1).hom.app X ((kernel.ι g).hom.app X y) = 0 := by
      refine KMWSm.value_injective X.unop fun ζ ↦ ?_
      refine (KMWSm.value_eqToHom X.unop (m := -((2 : ℕ) : ℤ) + ((1 : ℕ) : ℤ)) (n := -1)
        (by norm_num) _ ζ).symm.trans ?_
      exact congrArg (fun w : (KMWSm k (-1)).obj.obj (op X.unop) ↦
        (KMWSm.value X.unop w ζ : MilnorWittK (X.unop.left.residueField ζ))) hz
    obtain ⟨β, hβ⟩ := KMWSm.exists_mulHyp_eq X.unop _ hz'
    refine ⟨β, ?_⟩
    refine AbSheaf.app_injective (kernel.ι g) X ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun t ↦ t.hom) (kernel.lift_ι g f _)) X) β).trans hβ
  exact (Sheaf.isLocallySurjective_iff_epi' _ _).1 hsurj

omit [Invertible (2 : k)] in
/-- `h` followed by the epimorphism onto the image of $`\eta^2` is zero. -/
theorem KMWSm.mulHyp_comp_factorThruImage :
    KMWSm.mulHyp k 1 ≫ (factorThruImage (KMWSm.etaPowToWitt k 1) :
      KMWSm k 1 ⟶ FundamentalIdealPow k 1) = 0 :=
  (cancel_mono (image.ι (KMWSm.etaPowToWitt k 1))).1 <|
    ((Category.assoc _ _ _).trans <|
      (congrArg (KMWSm.mulHyp k 1 ≫ ·) (image.fac (KMWSm.etaPowToWitt k 1))).trans <|
        KMWSm.mulHyp_comp_etaPowToWitt k).trans zero_comp.symm

/-- The map $`\mathbf{K}^{MW}_1/h \to \mathbf{I}^1` induced by $`\eta^2`. -/
def kmwModHypToFundamentalIdeal : KMWModHyp k 1 ⟶ FundamentalIdealPow k 1 :=
  cokernel.desc (KMWSm.mulHyp k 1) _ (KMWSm.mulHyp_comp_factorThruImage k)

omit [Invertible (2 : k)] in
/-- That map followed by the inclusion into `𝐖` is induced by $`\eta^2`. -/
theorem π_kmwModHypToFundamentalIdeal_ι :
    cokernel.π (KMWSm.mulHyp k 1) ≫ kmwModHypToFundamentalIdeal k ≫ FundamentalIdealPow.ι k 1 =
      KMWSm.etaPowToWitt k 1 :=
  (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ FundamentalIdealPow.ι k 1) (cokernel.π_desc _ _ _)).trans (image.fac _)

instance : IsIso (kmwModHypToFundamentalIdeal k) := by
  have : Mono (cokernel.desc _ _ (KMWSm.mulHyp_comp_etaPowToWitt k)) :=
    (KMWSm.exact_mulHyp k).mono_cokernelDesc
  have e : kmwModHypToFundamentalIdeal k ≫ FundamentalIdealPow.ι k 1 =
      cokernel.desc _ _ (KMWSm.mulHyp_comp_etaPowToWitt k) :=
    (cancel_epi (cokernel.π (KMWSm.mulHyp k 1))).1
      ((π_kmwModHypToFundamentalIdeal_ι k).trans (cokernel.π_desc _ _ _).symm)
  have : Mono (kmwModHypToFundamentalIdeal k) := by
    have : Mono (kmwModHypToFundamentalIdeal k ≫ FundamentalIdealPow.ι k 1) :=
      e.symm ▸ ‹Mono _›
    exact mono_of_mono _ (FundamentalIdealPow.ι k 1)
  have : Epi (kmwModHypToFundamentalIdeal k) := by
    have h : cokernel.π (KMWSm.mulHyp k 1) ≫ kmwModHypToFundamentalIdeal k =
        (factorThruImage (KMWSm.etaPowToWitt k 1) : KMWSm k 1 ⟶ FundamentalIdealPow k 1) :=
      cokernel.π_desc _ _ _
    have : Epi (factorThruImage (KMWSm.etaPowToWitt k 1) :
        KMWSm k 1 ⟶ FundamentalIdealPow k 1) :=
      inferInstanceAs (Epi (factorThruImage (KMWSm.etaPowToWitt k 1)))
    have : Epi (cokernel.π (KMWSm.mulHyp k 1) ≫ kmwModHypToFundamentalIdeal k) := h.symm ▸ this
    exact epi_of_epi (cokernel.π (KMWSm.mulHyp k 1)) _
  exact isIso_of_mono_of_epi _

/-- *`𝐊ᴹᵂ₁/h ≅ 𝐈¹`*, over every perfect field in which `2` is invertible. -/
def kmwModHypIsoFundamentalIdeal : KMWModHyp k 1 ≅ FundamentalIdealPow k 1 :=
  asIso (kmwModHypToFundamentalIdeal k)

end AtlasOfSpheres

end
