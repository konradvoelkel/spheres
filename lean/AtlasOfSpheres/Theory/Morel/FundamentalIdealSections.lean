import AtlasOfSpheres.Theory.Morel.SmKTheoryMaps
import AtlasOfSpheres.Theory.Motivic.BaseSections
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Basic

/-!
# The sections of `𝐈ⁿ` over the base field are the powers of the fundamental ideal

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`FundamentalIdealPow k n` is the image of `η^{n+1}` from `K^{MW}_n` to the Witt sheaf. Its sections
over `Spec k` are the `n`-th power `I(k)ⁿ` of the fundamental ideal of the Witt ring: the only
Nisnevich covering of the spectrum of a field is the trivial one, so the sections of an image are
the image on the sections, and `[a₁]⋯[aₙ]` goes to `±⟨⟨a₁, …, aₙ⟩⟩`.

## Main results

* `MilnorWittK.map_toWitt_degree`: the map `K^{MW}_n(F) → W(F)` has the image `I(F)ⁿ`.
* `AbSheaf.sections_image`: the sections of the image of a map of sheaves over `Spec k`.
* `WittSheafSm.sectionsEquiv`: the sections of `𝐖` over `Spec k` are the Witt ring.
* `KMWSm.sectionsEquiv_mulTwelveHyp`: the map whose cokernel is `K^{MW}_n/12h` multiplies the
  sections over `Spec k` by `12(1 + ⟨-1⟩)`.
* `FundamentalIdealPow.range_sections`: in the Witt ring the sections of `𝐈ⁿ` are `I(k)ⁿ`.

## Generality

`map_toWitt_degree` holds for every field in which `2` is invertible, the last two results for a
perfect one, `sections_image` for every field.

## References

The argument is standard; the presentation of `I(F)ⁿ` by Pfister forms is TauCeti's
`fundamentalIdeal_pow_eq_addClosure`.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti


noncomputable section

namespace AtlasOfSpheres

/-! ## Milnor–Witt K-theory and the powers of the fundamental ideal -/

namespace MilnorWittK

variable {F : Type u} [Field F] [Invertible (2 : F)]

/-- `[a]` goes to `-⟨⟨a⟩⟩ = ⟨a⟩ - 1` in the Witt ring. -/
theorem toWitt_sym (a : Fˣ) : toWitt (sym a) = -oneFoldPfisterClass a := by
  have h := toWitt_form a
  rw [form, map_add, map_one, map_mul, toWitt_eta, one_mul] at h
  have h' := toWitt_form (-a)
  have hs : toWitt (form a) + toWitt (form (-a)) = 0 := by
    rw [toWitt_form, toWitt_form, ← map_add, line_add_line_neg, wittClass_hyperbolicClass]
  have e : oneFoldPfisterClass a = 1 + toWitt (form (-a)) := by
    rw [oneFoldPfisterClass_eq, toWitt_form]
  rw [e, eq_neg_of_add_eq_zero_right hs, toWitt_form, ← h]
  abel

/-- The product of `r` symbols goes into `I(F)ʳ`. -/
theorem toWitt_prod_sym_mem (l : List Fˣ) :
    toWitt (l.map sym).prod ∈ fundamentalIdeal F ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, List.length_cons, pow_succ', toWitt_sym]
    exact Ideal.mul_mem_mul (neg_mem (oneFoldPfisterClass_mem_fundamentalIdeal a)) ih

/-- *The image of `K^{MW}_n(F)` in the Witt ring is `I(F)ⁿ`*, for `n ≥ 0`. -/
theorem map_toWitt_degree (n : ℕ) :
    (degree F n).map (toWitt (F := F)).toAddMonoidHom =
      (fundamentalIdeal F ^ n).toAddSubgroup := by
  refine le_antisymm ?_ ?_
  · rw [degree, AddMonoidHom.map_closure, AddSubgroup.closure_le]
    rintro _ ⟨_, ⟨m, l, h, rfl⟩, rfl⟩
    change toWitt (eta F ^ m * (l.map sym).prod) ∈ fundamentalIdeal F ^ n
    rw [map_mul, map_pow, toWitt_eta, one_pow, one_mul]
    exact Ideal.pow_le_pow_right (by omega) (toWitt_prod_sym_mem l)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · intro w _
      obtain ⟨z, rfl⟩ := WittRing.mk_surjective w
      refine ⟨gwToMW z, ?_, toWitt_gwToMW z⟩
      change gwToMW z ∈ degree F ((0 : ℕ) : ℤ)
      rw [Nat.cast_zero, ← range_gwToMW]
      exact ⟨z, rfl⟩
    · rw [fundamentalIdeal_pow_eq_addClosure hn, AddSubgroup.closure_le]
      rintro _ ⟨a, rfl⟩
      have h : toWitt ((List.ofFn a).map sym).prod = (-1) ^ n * pfisterClass a := by
        rw [map_list_prod, List.map_map, List.map_ofFn, List.prod_ofFn, pfisterClass_eq_prod]
        simp only [Function.comp_apply, toWitt_sym]
        rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      have hd : ((List.ofFn a).map sym).prod ∈ degree F (n : ℤ) := by
        simpa using eta_pow_mul_prod_mem_degree (R := F) (n := n) 0 (List.ofFn a) (by simp)
      have hp : (-1) ^ n * toWitt ((List.ofFn a).map sym).prod = pfisterClass a := by
        rw [h, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      rw [← hp]
      rcases neg_one_pow_eq_or (WittRing F) n with e | e
      · rw [e, one_mul]
        exact ⟨_, hd, rfl⟩
      · rw [e, neg_one_mul]
        exact neg_mem ⟨_, hd, rfl⟩

end MilnorWittK

/-! ## The sections of an image over the base field -/

namespace AbSheaf

variable {k : Type u} [Field k] {F G H : AbSheaf k}

/-- The map on the sections over `Spec k`. -/
def sectionsMap (f : F ⟶ G) : F.sections →+ G.sections :=
  (f.hom.app (op (smBase (Spec (CommRingCat.of k))))).hom

/-- The map on sections of a composite. -/
theorem sectionsMap_comp (f : F ⟶ G) (g : G ⟶ H) (x : F.sections) :
    sectionsMap (f ≫ g) x = sectionsMap g (sectionsMap f x) := rfl

/-- An epimorphism of sheaves is onto on the sections over a field. -/
theorem sectionsMap_surjective (f : F ⟶ G) [Epi f] : Function.Surjective (sectionsMap f) := by
  have h : Sheaf.IsLocallySurjective f := (Sheaf.isLocallySurjective_iff_epi' _ f).2 inferInstance
  intro y
  have hy := Presheaf.imageSieve_mem (smNisnevichTopology _) f.hom y
  have := eq_top_of_mem_smNisnevichTopology (R := CommRingCat.of k) hy
  obtain ⟨x, hx⟩ : Presheaf.imageSieve f.hom y (𝟙 _) := by
    rw [this]
    trivial
  exact ⟨x, hx.trans (ConcreteCategory.congr_hom (G.obj.map_id _) y)⟩

/-- A monomorphism of sheaves is injective on the sections. -/
theorem sectionsMap_injective (f : F ⟶ G) [Mono f] : Function.Injective (sectionsMap f) := by
  have h : Mono f.hom := inferInstanceAs (Mono ((sheafToPresheaf _ _).map f))
  exact (AddCommGrpCat.mono_iff_injective _).1
    (inferInstanceAs (Mono (f.hom.app (op (smBase (Spec (CommRingCat.of k)))))))

/-- *The sections of the image of a map of sheaves over `Spec k`* are the image on the sections. -/
theorem sections_image (f : F ⟶ G) :
    (sectionsMap (image.ι f)).range = (sectionsMap f).range := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := sectionsMap_surjective (factorThruImage f) x
    exact ⟨z, by rw [← sectionsMap_comp, image.fac]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨sectionsMap (factorThruImage f) z, by rw [← sectionsMap_comp, image.fac]⟩

end AbSheaf

/-! ## The sections of `𝐈ⁿ` -/

open MilnorWittK

variable (k : Type u) [Field k] [PerfectField k]

/-- The sections of `K^{MW}_n` over `Spec k`, on all morphisms of smooth schemes. -/
def KMWSm.sectionsEquiv (n : ℤ) : (KMWSm k n).sections ≃+ degree k n :=
  show (milnorWittResidueTheory.unramifiedTheory n).sections (Spec (CommRingCat.of k)) ≃+ _ from
    (milnorWittResidueTheory.unramifiedTheory n).sectionsSpecEquiv k

/-- The multiplication by a constant on the sections over `Spec k`. -/
theorem KMWSm.sectionsEquiv_mulConst {m : ℤ} (c : degree ℤ m) (n : ℤ) (x : (KMWSm k n).sections) :
    (KMWSm.sectionsEquiv k (m + n) (AbSheaf.sectionsMap (KMWSm.mulConst k c n) x) :
      MilnorWittK k) = const c k * KMWSm.sectionsEquiv k n x :=
  congrArg Subtype.val ((mulConstHom k c n).app_map _ _).symm

/-- The sections of `K^{MW}_n` do not see how the degree is written. -/
theorem KMWSm.sectionsEquiv_eqToHom {m n : ℤ} (h : m = n) (x : (KMWSm k m).sections) :
    (KMWSm.sectionsEquiv k n (AbSheaf.sectionsMap (eqToHom (congrArg (KMWSm k) h)) x) :
      MilnorWittK k) = KMWSm.sectionsEquiv k m x := by
  subst h
  rfl

/-- *On the sections over `Spec k` the map whose cokernel is `KMWMod12h k n` is the multiplication
by `12h = 12(1 + ⟨-1⟩)`*. -/
theorem KMWSm.sectionsEquiv_mulTwelveHyp (n : ℤ) (x : (KMWSm k n).sections) :
    (KMWSm.sectionsEquiv k n (AbSheaf.sectionsMap
        (KMWSm.mulConst k twelveHyp n ≫ eqToHom (congrArg (KMWSm k) (zero_add n))) x) :
      MilnorWittK k) = 12 * (1 + form (-1)) * (KMWSm.sectionsEquiv k n x : MilnorWittK k) := by
  have h : const twelveHyp k = 12 * (1 + form (-1)) := by
    change MilnorWittK.map _ (12 • (1 + form (-1 : ℤˣ))) = _
    have hu : Units.map ((Int.castRingHom k : ℤ →+* k) : ℤ →* k) (-1) = -1 := by ext; simp
    rw [map_nsmul, map_add, map_one, map_form, hu, nsmul_eq_mul, Nat.cast_ofNat]
  rw [AbSheaf.sectionsMap_comp, KMWSm.sectionsEquiv_eqToHom k (zero_add n),
    KMWSm.sectionsEquiv_mulConst, h]

variable [Invertible (2 : k)]

/-- *The sections of the Witt sheaf over `Spec k` are the Witt ring.* -/
def WittSheafSm.sectionsEquiv : (WittSheafSm k).sections ≃+ WittRing k :=
  (KMWSm.sectionsEquiv k (-1)).trans (wittEquivDegreeNeg k (-1) (by norm_num)).symm

/-- The class in the Witt ring is the image under `toWitt`. -/
theorem WittSheafSm.sectionsEquiv_apply (x : (WittSheafSm k).sections) :
    WittSheafSm.sectionsEquiv k x = toWitt (KMWSm.sectionsEquiv k (-1) x : MilnorWittK k) := by
  obtain ⟨w, rfl⟩ := (WittSheafSm.sectionsEquiv k).symm.surjective x
  rw [AddEquiv.apply_symm_apply]
  change w = toWitt (KMWSm.sectionsEquiv k (-1) ((KMWSm.sectionsEquiv k (-1)).symm
    (wittEquivDegreeNeg k (-1) (by norm_num) w)) : MilnorWittK k)
  rw [AddEquiv.apply_symm_apply, coe_wittEquivDegreeNeg, toWitt_wittToMW]

/-- On sections, `η^{n+1} : K^{MW}_n(k) → W(k)` is `toWitt`. -/
theorem KMWSm.sectionsEquiv_etaPowToWitt (n : ℕ) (x : (KMWSm k n).sections) :
    WittSheafSm.sectionsEquiv k (AbSheaf.sectionsMap (KMWSm.etaPowToWitt k n) x) =
      toWitt (KMWSm.sectionsEquiv k n x : MilnorWittK k) := by
  rw [WittSheafSm.sectionsEquiv_apply, KMWSm.etaPowToWitt, AbSheaf.sectionsMap_comp]
  refine (congrArg _ ((KMWSm.sectionsEquiv_eqToHom k (by push_cast; ring) _).trans
    (KMWSm.sectionsEquiv_mulConst k (etaPow (n + 1)) n x))).trans ?_
  have h : const (etaPow (n + 1)) k = eta k ^ (n + 1) := by
    change MilnorWittK.map _ (eta ℤ ^ (n + 1)) = _
    rw [map_pow, map_eta]
  rw [h, map_mul, map_pow, toWitt_eta, one_pow, one_mul]

/-- *The sections of `𝐈ⁿ` over `Spec k` are the `n`-th power of the fundamental ideal* of the Witt
ring of `k`. -/
theorem FundamentalIdealPow.range_sections (n : ℕ) :
    (AbSheaf.sectionsMap (FundamentalIdealPow.ι k n)).range.map
        (WittSheafSm.sectionsEquiv k).toAddMonoidHom =
      (fundamentalIdeal k ^ n).toAddSubgroup := by
  refine (congrArg (AddSubgroup.map _)
    (AbSheaf.sections_image (KMWSm.etaPowToWitt k n))).trans ?_
  rw [← map_toWitt_degree]
  ext w
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (KMWSm.sectionsEquiv k n x).property,
      (KMWSm.sectionsEquiv_etaPowToWitt k n x).symm⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨_, ⟨(KMWSm.sectionsEquiv k n).symm ⟨y, hy⟩, rfl⟩, ?_⟩
    refine (KMWSm.sectionsEquiv_etaPowToWitt k n _).trans ?_
    rw [AddEquiv.apply_symm_apply]
    rfl

omit [Invertible (2 : k)] in
/-- The inclusion of `𝐈ⁿ` into the Witt sheaf is injective on the sections over `Spec k`. -/
theorem FundamentalIdealPow.sectionsMap_ι_injective (n : ℕ) :
    Function.Injective (AbSheaf.sectionsMap (FundamentalIdealPow.ι k n)) :=
  AbSheaf.sectionsMap_injective (image.ι _)

end AtlasOfSpheres

end
