import AtlasOfSpheres.Theory.Groups.JSuspensionHomotopy
import AtlasOfSpheres.Theory.Groups.JStable
import AtlasOfSpheres.Theory.Realization.StableRealization

/-!
# The stable `J` exists

Step (4) towards `StableJ`: the named hypothesis `StableJ` of `Theory/Groups/JStable.lean` is
constructed here (`stableJ`), with the sign `+1`. So the two rules of `J` in the stable range rest
on Adams' theorem on the image of `J` alone (`injective_jHom_of_adamsImageOfJ`,
`surjective_jHom_of_adamsImageOfJ`).

The stable `J` is `πᵢ(SO) ≅ πᵢ(SO(i + 2)) → πᵢ₊ᵢ₊₂(Sⁱ⁺²) → πˢᵢ` (`stableJHom`). That `J` on `SO(n)`
factors through it for every `n ≥ i + 2` (`stabJ_eq`) is an induction on `n`: one step is
`stabClassical_jHom_map`, which combines `E ∘ Jₙ = Jₙ₊₁ ∘ (A ↦ diag(1, A))`
(`sphereSuspensionHom_jHomSucc_eq`, `Theory/Groups/JSuspensionHomotopy.lean`) with the compatibility
of the stabilization with the suspension (`stabClassical_suspension`).
-/

namespace AtlasOfSpheres
open scoped unitInterval Topology
open CategoryTheory HomotopyGroup TauCeti

namespace JSuspension

/-- The colimit inclusions are compatible with the block embedding. -/
theorem stabSO_map (n i : ℕ) [NeZero i] (a : SOPi n i) :
    stabSO (n + 1) i (Additive.ofMul (HomotopyGroup.mapHom (N := Fin i) (soBlock n)
      (specialUnitaryBlock_one ℝ n) a)) = stabSO n i (Additive.ofMul a) := by
  let F := stagePiSequence (fun n ↦ Matrix.specialUnitaryGroup (Fin n) ℝ) (specialUnitaryBlock ℝ)
    (specialUnitaryBlock_one ℝ) i
  have hmap : F.map (homOfLE (n.le_add_right 1)) = stepPi (fun n ↦ Matrix.specialUnitaryGroup
      (Fin n) ℝ) (specialUnitaryBlock ℝ) (specialUnitaryBlock_one ℝ) i n :=
    Functor.ofSequence_map_homOfLE_succ _ n
  have := ConcreteCategory.congr_hom
    ((GrpCat.FilteredColimits.colimitCocone.{0, 0} F).w (homOfLE (n.le_add_right 1))) a
  rw [hmap] at this
  exact congrArg Additive.ofMul this

/-- Reindexing along `finCongr` of `k = k` is the identity. -/
theorem congrMulEquiv_finCongr_self {k : ℕ} {X : Type*} [TopologicalSpace X] {x : X}
    (h : k = k) (a : HomotopyGroup (Fin k) X x) [Nonempty (Fin k)] :
    congrMulEquiv (finCongr h) a = a := by
  induction a using Quotient.inductionOn with
  | h p => rw [congrMulEquiv_mk]; rfl

/-- The stabilization does not see a reindexing of the degree along `finCongr`. -/
theorem stabClassical_congrMulEquiv {n i i' : ℕ} [NeZero i] [NeZero i'] (h : i = i') (k : ℤ)
    (x : SpherePi n i) :
    stabClassical n i' k (Additive.ofMul (congrMulEquiv (finCongr h) x)) =
      stabClassical n i k (Additive.ofMul x) := by
  subst h
  rw [congrMulEquiv_finCongr_self]

/-- `a + b ≠ 0` when `a ≠ 0`. -/
theorem neZero_add {a b : ℕ} [NeZero a] : NeZero (a + b : ℕ) := ⟨by have := NeZero.ne a; omega⟩

/-- `jHom` in degree `m + 1` is `jHomSucc`. -/
theorem jHom_succ (n m : ℕ) [NeZero (m + 1 + n)] (hn : 0 < n) (a : Additive (SOPi n (m + 1))) :
    jHom n (m + 1) (m + 1 + n) hn rfl a = Additive.ofMul (jHomSucc n m hn a.toMul) := by
  change SpherePi.castHom (n := n) (i := m + 1 + n) (i' := m + 1 + n) rfl
    (Additive.ofMul (jHomSucc n m hn (congrMulEquiv (finCongr (rfl : m + 1 = m + 1)) a.toMul))) = _
  rw [congrMulEquiv_finCongr_self]
  rfl

/-- **The stabilized `J` is compatible with the block embedding**: from
`sphereSuspensionHom_jHomSucc_eq` and the compatibility of the stabilization with the suspension. -/
theorem stabClassical_jHom_map (n m : ℕ) [NeZero n] (hn : 2 ≤ n) [NeZero (m + 1 + n)]
    [NeZero (m + 1 + (n + 1))] (a : SOPi n (m + 1)) :
    stabClassical (n + 1) (m + 1 + (n + 1)) ((m + 1 : ℕ) : ℤ)
        (jHom (n + 1) (m + 1) (m + 1 + (n + 1)) (Nat.succ_pos n) rfl
          (Additive.ofMul (HomotopyGroup.mapHom (N := Fin (m + 1)) (soBlock n)
            (specialUnitaryBlock_one ℝ n) a))) =
      stabClassical n (m + 1 + n) ((m + 1 : ℕ) : ℤ)
        (jHom n (m + 1) (m + 1 + n) (by omega) rfl (Additive.ofMul a)) := by
  rw [jHom_succ, jHom_succ]
  have hn0 : 0 < n := by omega
  have e1 := stabClassical_congrMulEquiv (n := n + 1) (show m + 1 + (n + 1) = m + n + 2 by omega)
    ((m + 1 : ℕ) : ℤ) (jHomSucc (n + 1) m (Nat.succ_pos n)
      (HomotopyGroup.map (soBlock n) (specialUnitaryBlock_one ℝ n) a))
  have e2 := sphereSuspensionHom_jHomSucc_eq n m hn0 a
  have e3 := stabClassical_suspension (k := n) (i := m + n) hn (by omega) ((m + 1 : ℕ) : ℤ)
    (by push_cast; ring) (congrMulEquiv (finCongr (by omega : m + 1 + n = m + n + 1))
      (jHomSucc n m hn0 a))
  have e4 := stabClassical_congrMulEquiv (n := n) (show m + 1 + n = m + n + 1 by omega)
    ((m + 1 : ℕ) : ℤ) (jHomSucc n m hn0 a)
  exact e1.symm.trans ((congrArg (fun y ↦ stabClassical (n + 1) (m + n + 2) ((m + 1 : ℕ) : ℤ)
    (Additive.ofMul y)) e2).symm.trans (e3.trans e4))

/-- `J` on `SO(n)` followed by the stabilization, `πᵢ(SO(n)) → πᵢ₊ₙ(Sⁿ) → πˢᵢ`. -/
noncomputable def stabJ (n i : ℕ) [NeZero i] (hn : 0 < n) :
    Additive (SOPi n i) →+ StableStem (i : ℤ) :=
  haveI : NeZero (i + n) := neZero_add
  (stabClassical n (i + n) i).comp (jHom n i (i + n) hn rfl)

/-- `πᵢ(SO(i + 2)) ≅ πᵢ(SO)`. -/
noncomputable def stabSOEquiv (i : ℕ) [NeZero i] :
    Additive (SOPi (i + 2) i) ≃+ Additive (SOStablePi i) :=
  AddEquiv.ofBijective (stabSO (i + 2) i) (stabSO_bijective (i + 2) i (by omega))

/-- **The stable `J`**, `πᵢ(SO) ≅ πᵢ(SO(i + 2)) → πᵢ₊ᵢ₊₂(Sⁱ⁺²) → πˢᵢ`. -/
noncomputable def stableJHom (i : ℕ) [NeZero i] : Additive (SOStablePi i) →+ StableStem (i : ℤ) :=
  (stabJ (i + 2) i (by omega)).comp (stabSOEquiv i).symm.toAddMonoidHom

/-- In the stable range, the stabilized `J` on `SO(n)` is the stable `J` after `πᵢ(SO(n)) → πᵢ(SO)`,
by induction on `n` with `stabClassical_jHom_map`. -/
theorem stabJ_eq (i : ℕ) [NeZero i] (n : ℕ) (hi : i + 2 ≤ n) (a : Additive (SOPi n i)) :
    stabJ n i (by omega) a = stableJHom i (stabSO n i a) := by
  induction n, hi using Nat.le_induction with
  | base =>
    change _ = stabJ (i + 2) i _ ((stabSOEquiv i).symm (stabSOEquiv i a))
    rw [AddEquiv.symm_apply_apply]
  | succ n hn ih =>
    obtain ⟨b, hb⟩ := (stabSO_bijective n i (by omega)).surjective (stabSO (n + 1) i a)
    have hab : Additive.ofMul (HomotopyGroup.mapHom (N := Fin i) (soBlock n)
        (specialUnitaryBlock_one ℝ n) b.toMul) = a :=
      (stabSO_bijective (n + 1) i (by omega)).injective ((stabSO_map n i b.toMul).trans hb)
    rw [← hab, stabSO_map n i b.toMul]
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by have := NeZero.ne i; omega⟩
    have : NeZero n := ⟨by omega⟩
    have : NeZero (m + 1 + n) := neZero_add
    have : NeZero (m + 1 + (n + 1)) := neZero_add
    exact (stabClassical_jHom_map n m (by omega) b.toMul).trans (ih b)

/-- **`J` is stable**: the stable `J` exists, and `J` on `SO(n)` factors through it in the stable
range, with the sign `+1`. -/
noncomputable def stableJ : StableJ where
  toHom i _ := stableJHom i
  factor n i d _ _ hn h hi := ⟨1, fun a ↦ by
    subst h
    rw [Units.val_one, one_smul]
    exact stabJ_eq i n hi a⟩

end JSuspension

/-- The rule `j_stable_injective` from Adams' theorem alone, in the form of the generated
statement: the stable `J` is `JSuspension.stableJ`. -/
theorem injective_jHom_of_adamsImageOfJ (hA : AdamsImageOfJ JSuspension.stableJ) (n i : ℤ)
    (h : i ≥ 1 ∧ n ≥ i + 2 ∧ (i % 8 = 0 ∨ i % 8 = 1)) (h1 : 1 ≤ n) (h2 : 0 ≤ i)
    (h3 : 0 ≤ n + i) [NeZero i.toNat] [NeZero (Int.toNat (n + i))] :
    Function.Injective (jHom n.toNat i.toNat (Int.toNat (n + i)) (by omega) (by omega)) :=
  injective_jHom_of_adams _ hA n i h h1 h2 h3

/-- The rule `j_stable_surjective` from Adams' theorem alone, in the form of the generated
statement: the stable `J` is `JSuspension.stableJ`. -/
theorem surjective_jHom_of_adamsImageOfJ (hA : AdamsImageOfJ JSuspension.stableJ) (n i : ℤ)
    (h : n ≥ i + 2 ∧ (i = 1 ∨ i = 3 ∨ i = 7 ∨ i = 11)) (h1 : 1 ≤ n) (h2 : 0 ≤ i)
    (h3 : 0 ≤ n + i) [NeZero i.toNat] [NeZero (Int.toNat (n + i))] :
    Function.Surjective (jHom n.toNat i.toNat (Int.toNat (n + i)) (by omega) (by omega)) :=
  surjective_jHom_of_adams _ hA n i h h1 h2 h3

end AtlasOfSpheres
