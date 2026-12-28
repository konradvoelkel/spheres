import AtlasOfSpheres.Theory.Conditional.UnstableStems

/-!
# The hypotheses for the first unstable groups do not contradict each other

* `exists_model_inputs`: a family of groups with maps for which `Known` and all of `Inputs` hold.

The groups are those of Toda's table at $`2`, and the maps those that the hypotheses describe, so
the model says that the hypotheses fit together; it says nothing about spheres.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional.Unstable

/-- The groups of the model: `group k j` stands for $`\pi_{k+j+2}(S^{j+2})`. -/
def group : ℕ → ℕ → AddCommGrpCat.{0}
  | 3, 0 => .of (ZMod 2)
  | 1, 3 => .of (ZMod 2)
  | 2, 3 => .of (ZMod 2)
  | 1, 5 => .of (ZMod 2)
  | 1, 7 => .of (ZMod 2)
  | 0, 7 => .of ℤ
  | 0, 9 => .of ℤ
  | 5, 4 => .of ℤ
  | 4, 0 => .of (ZMod 4)
  | 3, 1 => .of (ZMod 4)
  | 4, 1 => .of (ZMod 2)
  | 4, 2 => .of (ZMod 2 × ZMod 2)
  | 3, 2 => .of (ZMod 4 × ℤ)
  | 3, 3 => .of (ZMod 8)
  | 4, 3 => .of (ZMod 2)
  | _, _ => .of PUnit

/-- Twice, from $`\mathbb{Z}/2` to $`\mathbb{Z}/4`. -/
def double₂ : ZMod 2 →+ ZMod 4 := AddMonoidHom.mk' (fun x ↦ 2 * (x.val : ZMod 4)) (by decide)

/-- Twice, from $`\mathbb{Z}/4` to $`\mathbb{Z}/8`. -/
def double₄ : ZMod 4 →+ ZMod 8 := AddMonoidHom.mk' (fun x ↦ 2 * (x.val : ZMod 8)) (by decide)

/-- The residue modulo $`2`. -/
def residue : ZMod 4 →+ ZMod 2 := AddMonoidHom.mk' (fun x ↦ (x.val : ZMod 2)) (by decide)

/-- The suspensions of the model. -/
def suspension : ∀ k j, group k j →+ group k (j + 1)
  | 3, 0 => double₂
  | 3, 1 => AddMonoidHom.inl (ZMod 4) ℤ
  | 3, 2 => double₄.coprod (Int.castAddHom (ZMod 8))
  | 4, 1 => AddMonoidHom.inl (ZMod 2) (ZMod 2)
  | 4, 2 => AddMonoidHom.snd (ZMod 2) (ZMod 2)
  | _, _ => 0

/-- A map on groups that a power of $`2` kills, seen on the 2-primary parts. -/
lemma exact_twoMap {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {n : ℕ}
    (hA : ∀ x : A, 2 ^ n • x = 0) {f : A →+ B} {g : B →+ C} (h : ∀ x, g x = 0 ↔ ∃ y, f y = x)
    (x : Two B) : twoMap g x = 0 ↔ x ∈ (twoMap f).range := by
  rw [← Subtype.coe_inj]
  refine (h x).trans ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y, mem_two.2 ⟨n, hA y⟩⟩, Subtype.ext hy⟩, ?_⟩
  rintro ⟨y, rfl⟩
  exact ⟨y, rfl⟩

lemma surjective_twoMap {A B : Type*} [AddCommGroup A] [AddCommGroup B] {n : ℕ}
    (hA : ∀ x : A, 2 ^ n • x = 0) {f : A →+ B} (h : Function.Surjective f) :
    Function.Surjective (twoMap f) := fun x ↦ by
  obtain ⟨y, hy⟩ := h x
  exact ⟨⟨y, mem_two.2 ⟨n, hA y⟩⟩, Subtype.ext hy⟩

lemma surjective_model :
    Function.Surjective (double₄.coprod (Int.castAddHom (ZMod 8))) := fun y ↦ ⟨(0, (y.val : ℤ)), by
  rw [AddMonoidHom.coprod_apply, map_zero, zero_add]
  exact (Int.cast_natCast _).trans (ZMod.natCast_zmod_val y)⟩

lemma span_model (y : ZMod 4 × ℤ) :
    ∃ x, ∃ m : ℤ, y = AddMonoidHom.inl (ZMod 4) ℤ x + m • ((0 : ZMod 4), (1 : ℤ)) :=
  ⟨y.1, y.2, by ext <;> simp⟩

lemma edge_model (y : ZMod 4 × ℤ) : double₄.coprod (Int.castAddHom (ZMod 8)) y = 0 ↔
    y ∈ AddSubgroup.zmultiples
      (2 • ((0 : ZMod 4), (1 : ℤ)) - AddMonoidHom.inl (ZMod 4) ℤ 1) := by
  obtain ⟨a, m⟩ := y
  rw [AddSubgroup.mem_zmultiples_iff, AddMonoidHom.coprod_apply]
  change double₄ a + (m : ZMod 8) = 0 ↔ _
  constructor
  · intro h
    obtain ⟨l, rfl⟩ : (2 : ℤ) ∣ m := by
      have h1 := congrArg (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)) h
      rw [map_add, map_zero, map_intCast,
        (by decide : ∀ a, ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (double₄ a) = 0),
        zero_add] at h1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd m 2).1 h1
    have h2 : ∀ (a : ZMod 4) (x : ZMod 8), double₄ a + 2 * x = 0 →
        -(ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) x) = a := by decide
    have h3 := h2 a l (by rw [← h]; push_cast; rfl)
    rw [map_intCast] at h3
    exact ⟨l, Prod.ext (by simpa using h3) (by simp [mul_comm])⟩
  · rintro ⟨l, hl⟩
    have h1 : -(l : ZMod 4) = a := by simpa using congrArg Prod.fst hl
    have h2 : l * 2 = m := by simpa using congrArg Prod.snd hl
    have h3 : ∀ x : ZMod 8, double₄ (-(ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) x)) +
        x * 2 = 0 := by decide
    have h4 := h3 l
    rw [map_intCast] at h4
    rw [← h1, ← h2]
    push_cast
    exact h4

/-- The Hopf map $`\nu_4` of the model. -/
def nu : group 3 2 := ((0 : ZMod 4), (1 : ℤ))

theorem known_model : Known (fun k j ↦ group k j) suspension nu where
  pi_5_2 := ⟨AddEquiv.refl (ZMod 2)⟩
  pi_6_5 := ⟨AddEquiv.refl (ZMod 2)⟩
  pi_7_5 := ⟨AddEquiv.refl (ZMod 2)⟩
  pi_8_7 := ⟨AddEquiv.refl (ZMod 2)⟩
  pi_10_9 := ⟨AddEquiv.refl (ZMod 2)⟩
  pi_9_9 := ⟨AddEquiv.refl ℤ⟩
  pi_11_11 := ⟨AddEquiv.refl ℤ⟩
  hopf_2 := ⟨AddEquiv.refl (ZMod 4)⟩
  hopf_4 := ⟨AddEquiv.refl (ZMod 2 × ZMod 2)⟩
  injective_3 := fun _ _ h ↦ congrArg Prod.fst h
  torsion_3 := fun x ↦ (addOrderOf_pos (G := ZMod 4) x).ne'
  ν_span := span_model
  ν_free := by
    rintro m ⟨x, hx⟩
    have h : (0 : ℤ) = m • (1 : ℤ) := congrArg (fun y : ZMod 4 × ℤ ↦ y.2) hx
    simpa using h.symm
  surjective_4 := surjective_model
  surjective_5 := fun _ ↦ ⟨0, rfl⟩

/-- Twice, on $`\mathbb{Z}`: the Hopf invariant on $`\pi_{11}(S^6)` in the model. -/
def twice : ℤ →+ ℤ := AddMonoidHom.mulLeft 2

lemma mem_range_twice (x : ℤ) : x ∈ twice.range ↔ 2 ∣ x :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩⟩

lemma even_twice (x : ℤ) : x ∈ twice.range ↔ ∃ y, x = 2 • y := by
  rw [mem_range_twice]
  exact exists_congr fun y ↦ by rw [two_nsmul, two_mul]

/-- $`P` from $`\pi_8(S^5)` onto $`\pi_6(S^2)` in the model. -/
def residue₈ : ZMod 8 →+ ZMod 4 := AddMonoidHom.mk' (fun x ↦ (x.val : ZMod 4)) (by decide)

/-- *The hypotheses do not contradict each other.* -/
theorem exists_model_inputs : Nonempty (Inputs (fun k j ↦ group k j) suspension nu) := ⟨{
  ehp₃₂ :=
    { P := twoMap (0 : ZMod 2 →+ ZMod 2)
      H := twoMap residue
      exact_E := exact_twoMap (A := ZMod 2) (B := ZMod 2) (C := ZMod 4) (n := 1) (by decide)
        (by decide)
      exact_H := exact_twoMap (A := ZMod 2) (B := ZMod 4) (C := ZMod 2) (n := 1) (by decide)
        (by decide) }
  ehp₄₂ :=
    { P := twoMap residue₈
      H := twoMap (AddMonoidHom.id (ZMod 2))
      exact_E := exact_twoMap (A := ZMod 8) (B := ZMod 4) (C := ZMod 2) (n := 3) (by decide)
        (g := 0) (by decide)
      exact_H := exact_twoMap (A := ZMod 4) (B := ZMod 2) (C := ZMod 2) (n := 2) (by decide)
        (f := 0) (by decide) }
  P₄₂ := surjective_twoMap (A := ZMod 8) (B := ZMod 4) (n := 3) (by decide) (by decide)
  exact₇ := fun x ↦ ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ rfl⟩
  ehp₄₄ :=
    { P := twoMap (AddMonoidHom.inl (ZMod 2) (ZMod 2))
      H := twoMap (0 : ZMod 2 →+ ℤ)
      exact_E := exact_twoMap (A := ZMod 2) (B := ZMod 2 × ZMod 2) (C := ZMod 2) (n := 1)
        (by decide) (g := AddMonoidHom.snd (ZMod 2) (ZMod 2)) (by decide)
      exact_H := exact_twoMap (A := ZMod 2 × ZMod 2) (B := ZMod 2) (C := ℤ) (n := 1)
        (by decide) (f := AddMonoidHom.snd (ZMod 2) (ZMod 2)) (by decide) }
  P₄₄ := fun _ _ h ↦ Subtype.ext (congrArg (fun x ↦ (x.1 : ZMod 2 × ZMod 2).1) h)
  ν' := (1 : ZMod 4)
  order_ν' := (ZMod.addOrderOf_one 4).symm.dvd
  edge₄ := edge_model
  seq₅ :=
    { H := twice
      P := Int.castAddHom (ZMod 2)
      exact_P := fun x ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).trans (mem_range_twice x).symm
      exact_E := fun y ↦ ⟨fun _ ↦ ⟨(ZMod.val (n := 2) y : ℤ),
        (Int.cast_natCast _).trans (ZMod.natCast_zmod_val (n := 2) y)⟩, fun _ ↦ rfl⟩ }
  even₆ := even_twice }⟩

end AtlasOfSpheres.Conditional.Unstable
