import AtlasOfSpheres.MilnorWittForms

/-!
# `GWtilde`: the value of `[ℙ¹, ℙ¹]_{𝔸¹,*}`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`GWtilde k` is the fibre product `GW(k) ×_{kˣ/kˣ²} kˣ` over the discriminant, with `GW(k)` read as
the atlas reads it, `K^{MW}_0(k)`, in every characteristic. It is the group that the atlas's
statements name; that it is `[ℙ¹, ℙ¹]_{𝔸¹,*}` is their content, not part of this definition.

Sources, all read for this file:

* Morel, *`𝔸¹`-algebraic topology over a field*, ms Theorem 6.36 (p. 226): a short exact sequence
  `0 → kˣ/(±1) → [ℙ¹, ℙ¹] → GW(k) → 0` of abelian groups.
* ms Remark 6.37 (p. 227), attributed to J. Lannes and stated without proof: as a ring,
  `[ℙ¹, ℙ¹]` is the fibre product of `GW(k)` and `ℤ ⊕ kˣ` over `ℤ ⊕ kˣ/2`, the map from `GW(k)`
  being the rank and the determinant. The `ℤ` is the rank on both sides.
* Cazanave, arXiv 0912.2227v2, Theorem 3.23 (p. 14), quoting Morel: a group isomorphism
  `[ℙ¹, ℙ¹] ≅ GW(k) ×_{kˣ/kˣ²} kˣ`; Theorem 3.24 (p. 14): it is the group completion of the
  monoid of pointed naive homotopy classes (Theorem 3.7 and Corollary 3.11, pp. 9–10).

Ours: the construction of the discriminant and the proofs below.

* `MilnorWittK.disc`: the additive map `K^{MW}_*(k) → kˣ/kˣ²` with `⟨a⟩ ↦ a`. It is read off a
  representation of `K^{MW}_*(k)` by endomorphisms of an abelian group, so it needs no presentation
  of the Grothendieck–Witt ring and no hypothesis on the characteristic. It is meant for degree `0`.
* `GWtilde k`, with `GWtilde.toDegreeZero` to `K^{MW}_0(k)` and `GWtilde.ofUnit` from `kˣ/(±1)`.
* `GWtilde.exact`: the short exact sequence of the shape of Morel's Theorem 6.36.
* `GWtilde.equivProdOfIsSquare`: `GWtilde k ≅ ℤ × kˣ` if every unit is a square.
-/

universe u

noncomputable section

namespace AtlasOfSpheres

namespace MilnorWittK

variable (k : Type u) [Field k]

/-- The group of square classes `kˣ/kˣ²`, written additively. -/
def SquareClasses : Type u := Additive kˣ ⧸ (nsmulAddMonoidHom (α := Additive kˣ) 2).range

instance : AddCommGroup (SquareClasses k) :=
  inferInstanceAs (AddCommGroup (Additive kˣ ⧸ (nsmulAddMonoidHom (α := Additive kˣ) 2).range))

/-- The square class of a unit. -/
def squareClass : Additive kˣ →+ SquareClasses k :=
  AddMonoidHom.mk' (M := Additive kˣ) (G := SquareClasses k)
    (fun u ↦ (QuotientAddGroup.mk u :
      Additive kˣ ⧸ (nsmulAddMonoidHom (α := Additive kˣ) 2).range)) fun _ _ ↦ rfl

variable {k}

theorem squareClass_surjective : Function.Surjective (squareClass k) := fun q ↦
  QuotientAddGroup.mk_surjective (s := (nsmulAddMonoidHom (α := Additive kˣ) 2).range) q

theorem squareClass_eq_zero_iff (u : Additive kˣ) :
    squareClass k u = 0 ↔ ∃ w : Additive kˣ, 2 • w = u :=
  QuotientAddGroup.eq_zero_iff (N := (nsmulAddMonoidHom (α := Additive kˣ) 2).range) u

theorem two_nsmul_squareClasses (q : SquareClasses k) : 2 • q = 0 := by
  obtain ⟨a, rfl⟩ := squareClass_surjective q
  rw [← map_nsmul]
  exact (squareClass_eq_zero_iff _).mpr ⟨a, rfl⟩

/-! ### The representation

The abelian group `ℤ × ℤ/2 × U × V`, where `U` stands for `kˣ` and `V`, of exponent `2`, for
`kˣ/kˣ²`, with the operator `discEta`, standing for `η`, and the operators `discSym a`, standing for
`[a]`. It is written for any such `s : U → V`. -/

section Representation

variable {U V : Type u} [AddCommGroup U] [AddCommGroup V] (s : U →+ V) (hV : ∀ v : V, 2 • v = 0)

/-- `c ↦ c · s u`, for `c` modulo `2`. -/
private def discScale (u : U) : ZMod 2 →+ V :=
  ZMod.lift 2 ⟨zmultiplesHom _ (s u), by
    rw [zmultiplesHom_apply, natCast_zsmul]
    exact hV _⟩

private theorem discScale_intCast (u : U) (n : ℤ) : discScale s hV u (n : ZMod 2) = n • s u := by
  rw [discScale, ZMod.lift_coe]
  rfl

private theorem discScale_add (u v : U) (c : ZMod 2) :
    discScale s hV (u + v) c = discScale s hV u c + discScale s hV v c := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective c
  simp only [discScale_intCast, map_add]
  exact zsmul_add (s u) (s v) n

private def discEta : AddMonoid.End (ℤ × ZMod 2 × U × V) :=
  AddMonoidHom.mk' (fun x ↦ (0, (x.1 : ZMod 2), 0, s x.2.2.1)) fun _ _ ↦
    Prod.ext (add_zero 0).symm <| Prod.ext (Int.cast_add _ _) <|
      Prod.ext (add_zero 0).symm (map_add s _ _)

private def discSym (u : U) : AddMonoid.End (ℤ × ZMod 2 × U × V) :=
  AddMonoidHom.mk' (fun x ↦ (0, 0, x.1 • u, discScale s hV u x.2.1)) fun _ _ ↦
    Prod.ext (add_zero 0).symm <| Prod.ext (add_zero 0).symm <|
      Prod.ext (add_zsmul _ _ _) (map_add (discScale s hV u) _ _)

private theorem discEta_apply (x : ℤ × ZMod 2 × U × V) :
    discEta s x = (0, (x.1 : ZMod 2), 0, s x.2.2.1) := rfl

private theorem discSym_apply (u : U) (x : ℤ × ZMod 2 × U × V) :
    discSym s hV u x = (0, 0, x.1 • u, discScale s hV u x.2.1) := rfl

private theorem discSym_mul_discSym (u v : U) : discSym s hV u * discSym s hV v = 0 := by
  refine AddMonoidHom.ext fun x ↦ ?_
  change discSym s hV u (discSym s hV v x) = 0
  simp [discSym_apply, Prod.ext_iff]

end Representation

/-! The representation and what it reads off are written for any additive map `u ↦ U` from the
units and any `s : U → V` as above; `disc` is the case `U = kˣ`, `V = kˣ/kˣ²`. -/

section Lift

variable {U V : Type u} [AddCommGroup U] [AddCommGroup V] (ι : kˣ → U)
  (hι : ∀ a b, ι (a * b) = ι a + ι b) (s : U →+ V) (hV : ∀ v : V, 2 • v = 0)

/-- The representation of `K^{MW}_*(k)`. -/
private def discRep : MilnorWittK k →+* AddMonoid.End (ℤ × ZMod 2 × U × V) :=
  lift (fun a ↦ discSym s hV (ι a)) (discEta s)
    (fun _ _ _ ↦ discSym_mul_discSym _ _ _ _)
    (fun a b ↦ by
      have h : discEta s * discSym s hV (ι a) * discSym s hV (ι b) = 0 := by
        rw [mul_assoc, discSym_mul_discSym, mul_zero]
      rw [h, add_zero]
      refine AddMonoidHom.ext fun x ↦ Prod.ext (add_zero 0).symm <|
        Prod.ext (add_zero 0).symm <| Prod.ext ?_ ?_
      · change x.1 • ι (a * b) = x.1 • ι a + x.1 • ι b
        rw [hι, zsmul_add]
      · change discScale s hV (ι (a * b)) x.2.1
          = discScale s hV (ι a) x.2.1 + discScale s hV (ι b) x.2.1
        rw [hι, discScale_add])
    (fun a ↦ by
      refine AddMonoidHom.ext fun x ↦ ?_
      change discSym s hV (ι a) (discEta s x) = discEta s (discSym s hV (ι a) x)
      simp [discSym_apply, discEta_apply, discScale_intCast])
    (by
      refine AddMonoidHom.ext fun x ↦ ?_
      have h : (2 : AddMonoid.End (ℤ × ZMod 2 × U × V)) x = x + x := by
        rw [AddMonoid.End.ofNat_apply, two_nsmul]
      change discEta s (discEta s (discSym s hV (ι (-1)) x)
        + (2 : AddMonoid.End (ℤ × ZMod 2 × U × V)) x) = 0
      rw [h]
      have h2 : ((x.1 : ZMod 2) + (x.1 : ZMod 2)) = 0 := CharTwo.add_self_eq_zero _
      have hq : s x.2.2.1 + s x.2.2.1 = 0 := by rw [← two_nsmul, hV]
      simp [discSym_apply, discEta_apply, Prod.ext_iff, h2, hq])

/-- The component in `V` of the representation at `(1, 0, 0, 0)`. -/
private def discValue : MilnorWittK k →+ V :=
  AddMonoidHom.mk' (M := MilnorWittK k) (G := V)
    (fun x ↦ (discRep ι hι s hV x (1, 0, 0, 0)).2.2.2) fun x y ↦ by
    rw [map_add]
    rfl

private theorem discValue_form (a : kˣ) : discValue ι hι s hV (form a) = s (ι a) := by
  have h : discRep ι hι s hV (form a) = 1 + discEta s * discSym s hV (ι a) := by
    change discRep ι hι s hV (1 + eta k * sym a) = _
    rw [map_add, map_one, map_mul]
    unfold discRep
    exact congrArg₂ (fun x y ↦ 1 + x * y) (lift_eta _ _ _ _ _ _) (lift_sym _ _ _ _ _ _ a)
  change (discRep ι hι s hV (form a) (1, 0, 0, 0)).2.2.2 = _
  rw [h]
  change (0 : V) + s ((1 : ℤ) • ι a) = _
  rw [zero_add, one_zsmul]

end Lift

variable (k) in
/-- **The discriminant** `K^{MW}_*(k) → kˣ/kˣ²`, an additive map with `⟨a⟩ ↦ a` (`disc_form`). On
`K^{MW}_0(k)`, which the forms `⟨a⟩` generate, it is the determinant of a form. -/
def disc : MilnorWittK k →+ SquareClasses k :=
  discValue Additive.ofMul (fun _ _ ↦ rfl) (squareClass k) two_nsmul_squareClasses

@[simp]
theorem disc_form (a : kˣ) : disc k (form a) = squareClass k (Additive.ofMul a) :=
  discValue_form _ _ _ _ a

end MilnorWittK

open MilnorWittK

/-! ### The group -/

variable (k : Type u) [Field k]

/-- The pairs of a class in `K^{MW}_0(k)` and a unit with the same square class. -/
def gwTildeSubgroup : AddSubgroup (degree k 0 × Additive kˣ) :=
  AddMonoidHom.eqLocus
    (((disc k).comp (degree k 0).subtype).comp (AddMonoidHom.fst _ _))
    ((squareClass k).comp (AddMonoidHom.snd _ _))

/-- **`GW~(k)`**: the fibre product `GW(k) ×_{kˣ/kˣ²} kˣ` of `GW(k) = K^{MW}_0(k)`, by the
discriminant, and `kˣ`, by the square class. The group that Morel's Theorem 6.36 and Remark 6.37
(Lannes) and Cazanave's Theorems 3.23 and 3.24 give for `[ℙ¹, ℙ¹]_{𝔸¹,*}`; see the module
documentation. A real definition. -/
abbrev GWtilde : Type u := gwTildeSubgroup k

namespace GWtilde

variable {k}

theorem mem_iff (p : degree k 0 × Additive kˣ) :
    p ∈ gwTildeSubgroup k ↔ disc k p.1 = squareClass k p.2 :=
  Iff.rfl

variable (k) in
/-- The projection to `GW(k) = K^{MW}_0(k)`. -/
def toDegreeZero : GWtilde k →+ degree k 0 :=
  (AddMonoidHom.fst _ _).comp (gwTildeSubgroup k).subtype

theorem toDegreeZero_surjective : Function.Surjective (toDegreeZero k) := fun x ↦ by
  obtain ⟨u, hu⟩ := squareClass_surjective (disc k x)
  exact ⟨⟨(x, u), hu.symm⟩, rfl⟩

variable (k) in
/-- `u ↦ (0, u²)`. -/
private def ofSquare : Additive kˣ →+ GWtilde k :=
  ((AddMonoidHom.inr (degree k 0) (Additive kˣ)).comp (nsmulAddMonoidHom 2)).codRestrict
    (gwTildeSubgroup k) fun u ↦ by
      rw [mem_iff]
      change disc k (0 : MilnorWittK k) = squareClass k (2 • u)
      rw [map_zero, map_nsmul, two_nsmul_squareClasses]

private theorem mem_zpowers_neg_one_iff (u : kˣ) :
    u ∈ Subgroup.zpowers (-1 : kˣ) ↔ u ^ 2 = 1 := by
  constructor
  · rintro ⟨n, rfl⟩
    change ((-1 : kˣ) ^ n) ^ 2 = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, neg_one_sq, one_zpow]
  · intro h
    have h' : (u : k) ^ 2 = 1 := by simpa using congrArg Units.val h
    rcases sq_eq_one_iff.mp h' with h1 | h1
    · rw [Units.val_eq_one.mp h1]
      exact one_mem _
    · have : u = -1 := Units.ext (by simpa using h1)
      rw [this]
      exact Subgroup.mem_zpowers _

private theorem ofSquare_eq_zero_iff (u : Additive kˣ) :
    ofSquare k u = 0 ↔ u ∈ AddSubgroup.zmultiples (Additive.ofMul (-1 : kˣ)) := by
  change _ ↔ u.toMul ∈ Subgroup.zpowers (-1 : kˣ)
  rw [mem_zpowers_neg_one_iff, Subtype.ext_iff, Prod.ext_iff]
  exact ⟨fun h ↦ congrArg Additive.toMul h.2, fun h ↦ ⟨rfl, congrArg Additive.ofMul h⟩⟩

variable (k) in
/-- The group `kˣ/(±1)`, written additively. -/
abbrev UnitsModSign : Type u := Additive kˣ ⧸ AddSubgroup.zmultiples (Additive.ofMul (-1 : kˣ))

variable (k) in
/-- The map `kˣ/(±1) → GW~(k)`, `u ↦ (0, u²)`. -/
def ofUnit : UnitsModSign k →+ GWtilde k :=
  QuotientAddGroup.lift _ (ofSquare k) fun u hu ↦
    AddMonoidHom.mem_ker.mpr ((ofSquare_eq_zero_iff u).mpr hu)

theorem ofUnit_injective : Function.Injective (ofUnit k) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact (QuotientAddGroup.eq_zero_iff u).mpr ((ofSquare_eq_zero_iff u).mp hq)

theorem range_ofUnit : (ofUnit k).range = (toDegreeZero k).ker := by
  refine le_antisymm ?_ fun p hp ↦ ?_
  · rintro _ ⟨q, rfl⟩
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective q
    rfl
  · obtain ⟨⟨x, v⟩, hxv⟩ := p
    obtain rfl : x = 0 := hp
    have hv : squareClass k v = 0 := by
      rw [← (mem_iff _).mp hxv]
      exact map_zero (disc k)
    obtain ⟨w, rfl⟩ := (squareClass_eq_zero_iff v).mp hv
    exact ⟨QuotientAddGroup.mk w, rfl⟩

variable (k) in
/-- **The short exact sequence** `0 → kˣ/(±1) → GW~(k) → GW(k) → 0`, of the shape of Morel's
Theorem 6.36. -/
theorem exact :
    Function.Injective (ofUnit k) ∧ Function.Surjective (toDegreeZero k) ∧
      (ofUnit k).range = (toDegreeZero k).ker :=
  ⟨ofUnit_injective, toDegreeZero_surjective, range_ofUnit⟩

/-! ### When every unit is a square -/

/-- If every unit is a square, `K^{MW}_0(k) ≅ ℤ` by the rank. -/
private def rankEquivOfIsSquare (h : ∀ a : kˣ, IsSquare a) : degree k 0 ≃+ ℤ :=
  have hgen : ∀ x ∈ degree k 0, x = (rank x : MilnorWittK k) := fun x hx ↦ by
    rw [degree_zero_eq_forms] at hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨c, rfl⟩ := h a
      have h1 : form (c * c) = (1 : MilnorWittK k) := by
        rw [← one_mul (c * c), form_mul_sq, form_one]
      rw [h1, map_one, Int.cast_one]
    | zero => rw [map_zero, Int.cast_zero]
    | add x y _ _ hx hy => rw [map_add, Int.cast_add, ← hx, ← hy]
    | neg x _ hx => rw [map_neg, Int.cast_neg, ← hx]
  { toFun := fun x ↦ rank (x : MilnorWittK k)
    invFun := fun n ↦ ⟨n, by
      rw [← zsmul_one]
      exact zsmul_mem one_mem_degree n⟩
    left_inv := fun x ↦ Subtype.ext (hgen x x.2).symm
    right_inv := fun n ↦ map_intCast rank n
    map_add' := fun x y ↦ map_add rank (x : MilnorWittK k) y }

/-- **If every unit of `k` is a square, `GW~(k) ≅ ℤ × kˣ`**, by rank and unit. -/
def equivProdOfIsSquare (h : ∀ a : kˣ, IsSquare a) : GWtilde k ≃+ ℤ × Additive kˣ :=
  have hzero : ∀ q : SquareClasses k, q = 0 := fun q ↦ by
    obtain ⟨a, rfl⟩ := squareClass_surjective q
    obtain ⟨c, hc⟩ := h a.toMul
    exact (squareClass_eq_zero_iff a).mpr
      ⟨Additive.ofMul c, congrArg Additive.ofMul ((sq c).trans hc.symm)⟩
  have htop : gwTildeSubgroup k = ⊤ :=
    eq_top_iff.mpr fun p _ ↦ (mem_iff p).mpr ((hzero _).trans (hzero _).symm)
  ((AddEquiv.addSubgroupCongr htop).trans AddSubgroup.topEquiv).trans
    ((rankEquivOfIsSquare h).prodCongr (AddEquiv.refl _))

end GWtilde

end AtlasOfSpheres

end
