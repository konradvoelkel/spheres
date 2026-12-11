import AtlasOfSpheres.MilnorComparison
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Localization.Basic

/-!
# Improved Milnor K-theory (Gabber, Kerz) and its sheaf

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Kerz, *Milnor K-theory of local rings with finite residue fields* (J. Algebraic Geom. 19, 2010),
following Gabber: for a ring `A` let `A(t₁, …, t_m)` be the polynomial ring localized at the
polynomials whose coefficients generate the unit ideal (before his Lemma 8), and

  `K̂^M_n(A) := ker (K^M_n(A(t)) → K^M_n(A(t₁, t₂)))`, the difference of `t ↦ t₁` and `t ↦ t₂`

(the proof of his Theorem 7, there for a local ring and for the Zariski sheaf of symbols). It is
its own object, not the definition of `KM`, which is Morel's unramified sheaf (`MilnorKM.lean`).

* `unitContent σ A`, `RatRing σ A`: the submonoid and the ring `A(t_i, i ∈ σ)`, functorial in
  the ring (`RatRing.map`) and in injective maps of the variables (`RatRing.rename`), with the
  constants `RatRing.const`.
* `improvedMilnorK A n`, with TauCeti's Milnor K-theory of a commutative ring;
  `improvedMilnorKFunctor n`; `milnorKToImproved A n : K^M_n(A) → K̂^M_n(A)`, natural.
* `KMImproved k n : AbSheaf k`: the Nisnevich sheafification of `U ↦ K̂^M_n(Γ(U, 𝒪_U))` on the
  smooth `k`-schemes with all morphisms; `kmSymbolsToImproved k n : KMSymbols k n ⟶ KMImproved k n`.
* `ImprovedIsUnramified k n`: **the comparison with `KM` as a statement**, a `Prop` that is neither
  proved nor assumed.

Where the definition departs from the source, and what is not proved. Kerz takes the kernel for
local rings and sheafifies for the Zariski topology; here the kernel is taken for the ring of
functions of every smooth scheme and sheafified for the Nisnevich topology. That the two have the
same stalks is not formalized (it should follow from the construction commuting with filtered
colimits of rings; that argument is Claude's, not from the source). Not
proved: his Proposition 10 ((1) `K̂^M_1(A) = Aˣ`, (4) `K^M_n(F) = K̂^M_n(F)` for a field, (5) the
agreement with the symbols for large residue fields), his Theorem 13 (the symbols map onto
`K̂^M_n(A)` for a local ring), and the comparison; the map from `KMImproved` to `KM` is not
constructed, since already its definition needs (4).
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti
open TauCeti.AlgebraicGeometry.Scheme

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace AtlasOfSpheres

/-! ### The rings `A(t₁, …, t_m)` -/

section Rings

variable {σ τ : Type*} {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

theorem map_mk_eq_zero_iff (m : Ideal A) (p : MvPolynomial σ A) :
    MvPolynomial.map (Ideal.Quotient.mk m) p = 0 ↔
      Ideal.span (Set.range fun d ↦ p.coeff d) ≤ m := by
  constructor
  · intro h
    refine Ideal.span_le.2 ?_
    rintro _ ⟨d, rfl⟩
    have h' : (MvPolynomial.map (Ideal.Quotient.mk m) p).coeff d = 0 := by
      rw [h]
      simp
    rw [MvPolynomial.coeff_map] at h'
    exact Ideal.Quotient.eq_zero_iff_mem.1 h'
  · intro h
    ext d
    rw [MvPolynomial.coeff_map]
    refine (Ideal.Quotient.eq_zero_iff_mem.2 (h (Ideal.subset_span ⟨d, rfl⟩))).trans ?_
    simp

variable (σ A) in
/-- The polynomials whose coefficients generate the unit ideal. They form a submonoid: modulo a
maximal ideal such a polynomial is not zero, and the polynomials over a field have no zero
divisors. -/
def unitContent : Submonoid (MvPolynomial σ A) where
  carrier := {f | Ideal.span (Set.range fun d ↦ f.coeff d) = ⊤}
  one_mem' := Ideal.eq_top_of_isUnit_mem _
    (Ideal.subset_span ⟨0, by simp⟩) isUnit_one
  mul_mem' := by
    intro f g hf hg
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    have := hm.isPrime
    have h0 := (map_mk_eq_zero_iff m (f * g)).2 hle
    rw [map_mul, mul_eq_zero, map_mk_eq_zero_iff, map_mk_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact hm.ne_top (top_le_iff.1 (hf ▸ h0))
    · exact hm.ne_top (top_le_iff.1 (hg ▸ h0))

theorem mem_unitContent {f : MvPolynomial σ A} :
    f ∈ unitContent σ A ↔ Ideal.span (Set.range fun d ↦ f.coeff d) = ⊤ := Iff.rfl

theorem map_mem_unitContent (φ : A →+* B) {f : MvPolynomial σ A} (hf : f ∈ unitContent σ A) :
    MvPolynomial.map φ f ∈ unitContent σ B := by
  rw [mem_unitContent] at hf ⊢
  have h : (Set.range fun d ↦ (MvPolynomial.map φ f).coeff d) =
      φ '' Set.range fun d ↦ f.coeff d := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun d ↦ MvPolynomial.coeff_map φ f d)
  rw [h, ← Ideal.map_span, hf, Ideal.map_top]

theorem rename_mem_unitContent (e : σ → τ) (he : Function.Injective e) {f : MvPolynomial σ A}
    (hf : f ∈ unitContent σ A) : MvPolynomial.rename e f ∈ unitContent τ A := by
  rw [mem_unitContent] at hf ⊢
  refine top_le_iff.1 (hf ▸ Ideal.span_mono ?_)
  rintro _ ⟨d, rfl⟩
  exact ⟨d.mapDomain e, MvPolynomial.coeff_rename_mapDomain e he f d⟩

variable (σ A) in
/-- **The ring `A(t_i, i ∈ σ)`**: the polynomial ring localized at the polynomials whose
coefficients generate the unit ideal (Kerz 2010, before Lemma 8). -/
abbrev RatRing : Type _ := Localization (unitContent σ A)

namespace RatRing

/-- Functoriality in the ring. -/
def map (φ : A →+* B) : RatRing σ A →+* RatRing σ B :=
  IsLocalization.map (M := unitContent σ A) (T := unitContent σ B) _ (MvPolynomial.map φ)
    fun _ hf ↦ map_mem_unitContent φ hf

@[simp]
theorem map_algebraMap (φ : A →+* B) (p : MvPolynomial σ A) :
    map φ (algebraMap (MvPolynomial σ A) (RatRing σ A) p) =
      algebraMap (MvPolynomial σ B) (RatRing σ B) (MvPolynomial.map φ p) :=
  IsLocalization.map_eq _ p

theorem map_id : map (σ := σ) (RingHom.id A) = RingHom.id _ :=
  IsLocalization.ringHom_ext (unitContent σ A) (RingHom.ext fun p ↦ by
    rw [RingHom.comp_apply, map_algebraMap, MvPolynomial.map_id]
    rfl)

theorem map_comp (ψ : B →+* C) (φ : A →+* B) :
    map (σ := σ) (ψ.comp φ) = (map ψ).comp (map φ) :=
  IsLocalization.ringHom_ext (unitContent σ A) (RingHom.ext fun p ↦ by
    simp [MvPolynomial.map_map])

/-- Renaming the variables along an injective map. -/
def rename (e : σ → τ) (he : Function.Injective e) : RatRing σ A →+* RatRing τ A :=
  IsLocalization.map (M := unitContent σ A) (T := unitContent τ A) _
    (MvPolynomial.rename e : MvPolynomial σ A →ₐ[A] MvPolynomial τ A).toRingHom
    fun _ hf ↦ rename_mem_unitContent e he hf

@[simp]
theorem rename_algebraMap (e : σ → τ) (he : Function.Injective e) (p : MvPolynomial σ A) :
    rename e he (algebraMap (MvPolynomial σ A) (RatRing σ A) p) =
      algebraMap (MvPolynomial τ A) (RatRing τ A) (MvPolynomial.rename e p) :=
  IsLocalization.map_eq _ p

/-- Renaming is natural in the ring. -/
theorem rename_comp_map (e : σ → τ) (he : Function.Injective e) (φ : A →+* B) :
    (rename e he).comp (map φ) = (map φ).comp (rename e he) :=
  IsLocalization.ringHom_ext (unitContent σ A) (RingHom.ext fun p ↦ by
    simp [MvPolynomial.map_rename])

variable (σ A) in
/-- The constants. -/
def const : A →+* RatRing σ A :=
  (algebraMap (MvPolynomial σ A) (RatRing σ A)).comp MvPolynomial.C

theorem map_comp_const (φ : A →+* B) : (map (σ := σ) φ).comp (const σ A) = (const σ B).comp φ :=
  RingHom.ext fun a ↦ by simp [const]

theorem rename_comp_const (e : σ → τ) (he : Function.Injective e) :
    (rename e he).comp (const σ A) = const τ A :=
  RingHom.ext fun a ↦ by simp [const]

end RatRing

end Rings

/-! ### Improved Milnor K-theory -/

section Improved

variable (A : Type u) [CommRing A] {B C : Type u} [CommRing B] [CommRing C] (n : ℕ)

/-- The two inclusions `A(t) → A(t₁, t₂)`, `t ↦ t₁` and `t ↦ t₂`. -/
def ratIncl (i : Fin 2) : RatRing (Fin 1) A →+* RatRing (Fin 2) A :=
  RatRing.rename (fun _ ↦ i) (Function.injective_of_subsingleton _)

variable {A} in
theorem ratIncl_comp_map (i : Fin 2) (φ : A →+* B) :
    (ratIncl B i).comp (RatRing.map φ) = (RatRing.map φ).comp (ratIncl A i) :=
  RatRing.rename_comp_map _ _ φ

theorem ratIncl_comp_const (i : Fin 2) :
    (ratIncl A i).comp (RatRing.const (Fin 1) A) = RatRing.const (Fin 2) A :=
  RatRing.rename_comp_const _ _

/-- **Improved Milnor K-theory** `K̂^M_n(A)` of a commutative ring (Gabber; Kerz 2010): the classes
of `K^M_n(A(t))` with the same image in `K^M_n(A(t₁, t₂))` under `t ↦ t₁` and `t ↦ t₂`. -/
def improvedMilnorK : Submodule ℤ (MilnorK.degree (RatRing (Fin 1) A) n) :=
  LinearMap.ker (MilnorK.degreeMap (ratIncl A 0) n - MilnorK.degreeMap (ratIncl A 1) n)

variable {A n} in
theorem mem_improvedMilnorK {x : MilnorK.degree (RatRing (Fin 1) A) n} :
    x ∈ improvedMilnorK A n ↔
      MilnorK.degreeMap (ratIncl A 0) n x = MilnorK.degreeMap (ratIncl A 1) n x := by
  rw [improvedMilnorK, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]

variable {A} in
theorem degreeMap_map_mem_improvedMilnorK (φ : A →+* B)
    {x : MilnorK.degree (RatRing (Fin 1) A) n} (hx : x ∈ improvedMilnorK A n) :
    MilnorK.degreeMap (RatRing.map φ) n x ∈ improvedMilnorK B n := by
  rw [mem_improvedMilnorK] at hx ⊢
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← MilnorK.degreeMap_comp,
    ← MilnorK.degreeMap_comp, ratIncl_comp_map, ratIncl_comp_map, MilnorK.degreeMap_comp,
    MilnorK.degreeMap_comp, LinearMap.comp_apply, LinearMap.comp_apply, hx]

variable {A} in
/-- Functoriality of improved Milnor K-theory in the ring. -/
def improvedMilnorKMap (φ : A →+* B) : improvedMilnorK A n →ₗ[ℤ] improvedMilnorK B n :=
  (MilnorK.degreeMap (RatRing.map φ) n).restrict fun _ hx ↦
    degreeMap_map_mem_improvedMilnorK n φ hx

variable {A n} in
@[simp]
theorem coe_improvedMilnorKMap (φ : A →+* B) (x : improvedMilnorK A n) :
    (improvedMilnorKMap n φ x : MilnorK.degree (RatRing (Fin 1) B) n) =
      MilnorK.degreeMap (RatRing.map φ) n x := rfl

/-- The map from the symbols, `K^M_n(A) → K̂^M_n(A)`, induced by the constants `A → A(t)`. -/
def milnorKToImproved : MilnorK.degree A n →ₗ[ℤ] improvedMilnorK A n :=
  (MilnorK.degreeMap (RatRing.const (Fin 1) A) n).codRestrict (improvedMilnorK A n) fun x ↦ by
    rw [mem_improvedMilnorK, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← MilnorK.degreeMap_comp, ← MilnorK.degreeMap_comp, ratIncl_comp_const, ratIncl_comp_const]

variable {A n} in
@[simp]
theorem coe_milnorKToImproved (x : MilnorK.degree A n) :
    (milnorKToImproved A n x : MilnorK.degree (RatRing (Fin 1) A) n) =
      MilnorK.degreeMap (RatRing.const (Fin 1) A) n x := rfl

variable {A} in
theorem improvedMilnorKMap_id : improvedMilnorKMap n (RingHom.id A) = LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext (by
    rw [coe_improvedMilnorKMap, RatRing.map_id, MilnorK.degreeMap_id]
    rfl)

variable {A} in
theorem improvedMilnorKMap_comp (ψ : B →+* C) (φ : A →+* B) :
    improvedMilnorKMap n (ψ.comp φ) = (improvedMilnorKMap n ψ).comp (improvedMilnorKMap n φ) :=
  LinearMap.ext fun x ↦ Subtype.ext (by
    rw [coe_improvedMilnorKMap, RatRing.map_comp, MilnorK.degreeMap_comp]
    rfl)

variable {A} in
theorem improvedMilnorKMap_milnorKToImproved (φ : A →+* B) (x : MilnorK.degree A n) :
    improvedMilnorKMap n φ (milnorKToImproved A n x) =
      milnorKToImproved B n (MilnorK.degreeMap φ n x) :=
  Subtype.ext (by
    rw [coe_improvedMilnorKMap, coe_milnorKToImproved, coe_milnorKToImproved,
      ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← MilnorK.degreeMap_comp,
      ← MilnorK.degreeMap_comp, RatRing.map_comp_const])

/-- Improved Milnor K-theory in degree `n`, as a functor to abelian groups. -/
def improvedMilnorKFunctor : CommRingCat.{u} ⥤ AddCommGrpCat.{u} where
  obj R := AddCommGrpCat.of (improvedMilnorK R n)
  map f := AddCommGrpCat.ofHom (improvedMilnorKMap n f.hom).toAddMonoidHom
  map_id R := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦
    congr($(improvedMilnorKMap_id (A := R) n) x))
  map_comp f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦
    congr($(improvedMilnorKMap_comp n g.hom f.hom) x))

/-- The map from the symbols to improved Milnor K-theory is natural in the ring. -/
def milnorKToImprovedNatTrans : milnorKDegree n ⟶ improvedMilnorKFunctor n where
  app R := AddCommGrpCat.ofHom (milnorKToImproved R n).toAddMonoidHom
  naturality _ _ f := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦
    (improvedMilnorKMap_milnorKToImproved n f.hom x).symm)

end Improved

/-! ### The sheaf -/

/-- **The presheaf of improved Milnor K-theory** `U ↦ K̂^M_n(Γ(U, 𝒪_U))` on smooth `S`-schemes. -/
def improvedMilnorPresheaf (S : Scheme.{u}) (n : ℕ) : (SmSite S)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (SmSite.toScheme S).op ⋙ Scheme.Γ ⋙ improvedMilnorKFunctor n

/-- The Nisnevich sheafification of the presheaf of improved Milnor K-theory on smooth
`S`-schemes. -/
def KMImprovedOn (S : Scheme.{u}) (n : ℕ) : AbSheafOn S :=
  (presheafToSheaf _ _).obj (improvedMilnorPresheaf S n)

/-- **The sheaf of improved Milnor K-theory** on the smooth `k`-schemes with all morphisms. -/
def KMImproved (k : Type u) [CommRing k] (n : ℕ) : AbSheaf k :=
  KMImprovedOn (Spec (CommRingCat.of k)) n

/-- The map from the presheaf of symbols to the presheaf of improved Milnor K-theory. -/
def milnorSymbolsToImproved (S : Scheme.{u}) (n : ℕ) :
    milnorSymbolsPresheaf S n ⟶ improvedMilnorPresheaf S n :=
  Functor.whiskerLeft ((SmSite.toScheme S).op ⋙ Scheme.Γ) (milnorKToImprovedNatTrans n)

/-- **The map from the sheaf of symbols to the sheaf of improved Milnor K-theory.** -/
def kmSymbolsToImproved (k : Type u) [CommRing k] (n : ℕ) : KMSymbols k n ⟶ KMImproved k n :=
  (presheafToSheaf _ _).map (milnorSymbolsToImproved (Spec (CommRingCat.of k)) n)

/-- **The comparison of improved Milnor K-theory with `KM`, as a statement** (a `Prop`, not
proved and not assumed here): restricted to the flat morphisms, the sheaf of improved Milnor
K-theory is isomorphic to Morel's unramified sheaf `KM`, compatibly with the maps from the sheaf
of symbols.

The source is Kerz, *Milnor K-theory of local rings with finite residue fields* (J. Algebraic
Geom. 19, 2010), Proposition 10 (8): for a regular equicharacteristic local ring `A` with
fraction field `F` the Gersten complex `0 → K̂^M_n(A) → K^M_n(F) → ⨁ K^M_{n-1}(k(x)) → ⋯` is
exact; with (4), `K^M_n(F) = K̂^M_n(F)`, this identifies `K̂^M_n(A)` with the unramified classes.
The statement was read (the proofs of Proposition 10 are sketches there, and were not checked);
the passage from the local rings to this statement about sheaves is not written out. Unlike the
statement for the symbols (`SymbolsLocallyBijective`, Kerz 2009), the source has no condition on
the residue fields. -/
def ImprovedIsUnramified (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∃ e : (AbSheaf.restrictFlat k).obj (KMImproved k n) ≅ KM k n,
    (AbSheaf.restrictFlat k).map (kmSymbolsToImproved k n) ≫ e.hom = kmSymbolsToKM k n

end AtlasOfSpheres

end
