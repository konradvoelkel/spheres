import AtlasOfSpheres.Theory.Groups.JSuspension

/-!
# `J` of homotopic families

Step (3) towards `StableJ`, the general part: `familyJ` (`Theory/Groups/JSuspension.lean`) does
not change along a homotopy of families, even though the base loop `R(1)` moves
(`familyJ_eq_of_homotopy`, through TauCeti's `collar`); it is natural in the group
(`familyJ_map`); and conjugation by an element of the path-connected group `SO(n)` acts trivially
on its homotopy groups (`map_conjMap`). Still missing: the homotopy from the suspended family
`A ↦ σ(A · qₙ, ·)` to `A ↦ diag(A, 1) · qₙ₊₁`.
-/

namespace AtlasOfSpheres

open scoped unitInterval Topology Topology.Homotopy
open HomotopyGroup TauCeti

namespace JSuspension

section Transport

variable {N X : Type*} [Fintype N] [TopologicalSpace X]

/-- **Transport along a continuous family.** If `F` is a family of cube maps whose boundary sits at
the start of the paths `G`, all ending at `z₀`, then transporting the member at time `0` along its
path gives the same class as transporting the member at time `1` along its path. The homotopy is
TauCeti's `collar` of the family. -/
theorem homotopyGroupTransport_eq_of_family {z₀ x₀ x₁ : X} (F : C(I × (I^N), X)) (G : C(I × I, X))
    (hFG : ∀ s, ∀ v ∈ Cube.boundary N, F (s, v) = G (s, 0)) (hG : ∀ s, G (s, 1) = z₀)
    (γ₀ : Path x₀ z₀) (γ₁ : Path x₁ z₀) (f₀ : Ω^ N X x₀) (f₁ : Ω^ N X x₁)
    (hf₀ : ∀ v, F (0, v) = f₀ v) (hf₁ : ∀ v, F (1, v) = f₁ v)
    (hγ₀ : ∀ t, G (0, t) = γ₀ t) (hγ₁ : ∀ t, G (1, t) = γ₁ t) :
    homotopyGroupTransport γ₀ (⟦f₀⟧ : HomotopyGroup N X x₀) = homotopyGroupTransport γ₁ ⟦f₁⟧ := by
  rw [homotopyGroupTransport_mk, homotopyGroupTransport_mk]
  refine Quotient.sound ⟨⟨⟨collar ⟨fun _ ↦ 1 / 2, continuous_const⟩ F G (fun _ ↦ le_rfl) hFG,
    fun v ↦ ?_, fun v ↦ ?_⟩, fun s v hv ↦ ?_⟩⟩
  · rw [ContinuousMap.toFun_eq_coe, collar_apply]
    show _ = GenLoop.transport γ₀ f₀ v
    rw [GenLoop.transport_apply_eq]
    norm_num [hf₀, hγ₀]
  · rw [ContinuousMap.toFun_eq_coe, collar_apply]
    show _ = GenLoop.transport γ₁ f₁ v
    rw [GenLoop.transport_apply_eq]
    norm_num [hf₁, hγ₁]
  · have hu : cubeRadius v = 1 := (cubeRadius_eq_one_iff v).2 hv
    simp only [ContinuousMap.toFun_eq_coe, ContinuousMap.coe_mk]
    rw [collar_apply, hu, (GenLoop.transport γ₀ f₀).property v hv]
    norm_num [Set.projIcc_right, hG]

end Transport

section Families

variable {N X : Type*} [DecidableEq N] [TopologicalSpace X] {x : X}

/-- The translation `(q, f) ↦ f · q⁻¹` of `jHomSucc`, continuous in both loops. -/
noncomputable def translateLoop₂ (j : N) : C(GenLoop N X x × GenLoop N X x, GenLoop N X x) where
  toFun p := translateLoop j p.1 p.2
  continuous_toFun := (GenLoop.continuous_fromLoop j).comp (Path.continuous_trans.comp
    (((GenLoop.continuous_toLoop j).comp continuous_snd).prodMk
      (Path.continuous_symm.comp ((GenLoop.continuous_toLoop j).comp continuous_fst))))

/-- The path `translatePath j q`, continuous in `q` and the time. -/
noncomputable def translatePath₂ (j : N) : C(GenLoop N X x × I, GenLoop N X x) where
  toFun p := translatePath j p.1 p.2
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    refine Continuous.congr (f := fun p : (GenLoop N X x × I) × (N → I) ↦
        (p.1.1 : C(N → I, X)) (Cube.insertAt j
          (⟨Path.Homotopy.reflTransSymmAux (σ p.1.2, p.2 j),
            Path.Homotopy.reflTransSymmAux_mem_I _⟩, (Cube.splitAt j p.2).2))) ?_ fun p ↦ ?_
    · exact continuous_eval.comp ((continuous_subtypeVal.comp
        (continuous_fst.comp continuous_fst)).prodMk ((Cube.insertAt j).continuous.comp
          (Continuous.prodMk (Continuous.subtype_mk (Path.Homotopy.continuous_reflTransSymmAux.comp
            ((unitInterval.continuous_symm.comp (continuous_snd.comp continuous_fst)).prodMk
              ((continuous_apply j).comp continuous_snd))) _)
            (continuous_snd.comp ((Cube.splitAt j).continuous.comp continuous_snd)))))
    · show _ = translatePath j p.1.1 p.1.2 p.2
      rw [translatePath_apply]
      rfl

end Families

/-- **`J` of homotopic families agree**: along a homotopy `H` from `R₀` to `R₁`, the base loop
`H(s, 1)` moves, and the whole construction moves with it
(`homotopyGroupTransport_eq_of_family`). -/
theorem familyJ_eq_of_homotopy {l k m : ℕ} (hk : 0 < k)
    {R₀ R₁ : C(SO l, GenLoop (Fin k) (Sphere k) (Sphere.pt k))} (H : R₀.Homotopy R₁)
    (a : SOPi l (m + 1)) : familyJ l k m hk R₀ a = familyJ l k m hk R₁ a := by
  induction a using Quotient.inductionOn with
  | h α =>
  let j : Fin k := ⟨0, hk⟩
  let Q : C(I, GenLoop (Fin k) (Sphere k) (Sphere.pt k)) :=
    H.toContinuousMap.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I 1))
  let F : C(I × (Fin (m + 1) → I), GenLoop (Fin k) (Sphere k) (Sphere.pt k)) :=
    (translateLoop₂ j).comp ((Q.comp ContinuousMap.fst).prodMk
      (H.toContinuousMap.comp ((ContinuousMap.id I).prodMap α.1)))
  let G : C(I × I, GenLoop (Fin k) (Sphere k) (Sphere.pt k)) :=
    (translatePath₂ j).comp (Q.prodMap (ContinuousMap.id I))
  refine congrArg (piGenLoopMulEquiv ⟨Sphere k, Sphere.pt k⟩ k m)
    (homotopyGroupTransport_eq_of_family F G (fun s v hv ↦ ?_)
      (fun s ↦ (translatePath j (Q s)).target)
      (translatePath j (R₀ 1)) (translatePath j (R₁ 1))
      (GenLoop.map (translateLoop j (R₀ 1)) rfl (GenLoop.map R₀ rfl α))
      (GenLoop.map (translateLoop j (R₁ 1)) rfl (GenLoop.map R₁ rfl α))
      (fun v ↦ ?_) (fun v ↦ ?_) (fun t ↦ ?_) (fun t ↦ ?_))
  · show translateLoop j (Q s) (H (s, α v)) = translatePath j (Q s) 0
    rw [show α v = 1 from α.2 v hv, Path.source]
    rfl
  · show translateLoop j (H (0, 1)) (H (0, α v)) = translateLoop j (R₀ 1) (R₀ (α v))
    rw [H.apply_zero, H.apply_zero]
  · show translateLoop j (H (1, 1)) (H (1, α v)) = translateLoop j (R₁ 1) (R₁ (α v))
    rw [H.apply_one, H.apply_one]
  · show translatePath j (H (0, 1)) t = translatePath j (R₀ 1) t
    rw [H.apply_zero]
  · show translatePath j (H (1, 1)) t = translatePath j (R₁ 1) t
    rw [H.apply_one]

/-- **`J` is natural in the group**: `J` of a family `R` on the image of `a` under a map of groups
`φ` is `J` of the family `R ∘ φ` on `a`. -/
theorem familyJ_map {l l' k m : ℕ} (hk : 0 < k)
    (R : C(SO l', GenLoop (Fin k) (Sphere k) (Sphere.pt k))) (φ : C(SO l, SO l')) (hφ : φ 1 = 1)
    (a : SOPi l (m + 1)) :
    familyJ l' k m hk R (HomotopyGroup.map φ hφ a) = familyJ l k m hk (R.comp φ) a := by
  induction a using Quotient.inductionOn with
  | h α =>
  let j : Fin k := ⟨0, hk⟩
  refine congrArg (piGenLoopMulEquiv ⟨Sphere k, Sphere.pt k⟩ k m)
    (homotopyGroupTransport_congr_of_eq ?_ (translatePath j (R 1)) (translatePath j (R (φ 1)))
      (fun t ↦ ?_)
      (GenLoop.map (translateLoop j (R 1)) rfl (GenLoop.map R rfl (GenLoop.map φ hφ α)))
      (GenLoop.map (translateLoop j (R (φ 1))) rfl (GenLoop.map (R.comp φ) rfl α)) fun s ↦ ?_)
  · show translateLoop j (R 1) (R 1) = translateLoop j (R (φ 1)) (R (φ 1))
    rw [hφ]
  · show translatePath j (R 1) t = translatePath j (R (φ 1)) t
    rw [hφ]
  · show translateLoop j (R 1) (R (φ (α s))) = translateLoop j (R (φ 1)) (R (φ (α s)))
    rw [hφ]

/-- Conjugation by `P` on `SO(n)`. -/
noncomputable def conjMap {n : ℕ} (P : SO n) : C(SO n, SO n) where
  toFun A := P * A * P⁻¹
  continuous_toFun := by fun_prop

/-- **Conjugation acts trivially on the homotopy groups of `SO(n)`**: `SO(n)` is path-connected,
so conjugation by `P` is homotopic to the identity relative to `1`. -/
theorem map_conjMap {n m : ℕ} (P : SO n) (a : SOPi n (m + 1)) :
    HomotopyGroup.map (conjMap P) (by simp [conjMap]) a = a := by
  let γ := PathConnectedSpace.somePath P 1
  have H : (conjMap P).HomotopicRel (ContinuousMap.id (SO n)) {1} :=
    ⟨⟨⟨⟨fun p ↦ γ p.1 * p.2 * (γ p.1)⁻¹, by fun_prop⟩, fun A ↦ by simp [γ, conjMap],
      fun A ↦ by simp [γ]⟩, fun t A hA ↦ by
        rw [Set.mem_singleton_iff] at hA
        subst hA
        simp [conjMap]⟩⟩
  rw [map_eq_of_homotopicRel _ (Set.mem_singleton 1) H]
  induction a using Quotient.inductionOn with
  | h α => rfl

end JSuspension

end AtlasOfSpheres
