module

public import AtlasOfSpheres.Theory.Equivariant.EquivariantFixedPoints
public import AtlasOfSpheres.Theory.Equivariant.RepSphereOrder

/-!
# The underlying map and the suspensions of `π^{C₂}_{a,b}(S^{p,q})`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The underlying map `c2Underlying : π^{C₂}_{a,b}(S^{p,q}) → πₐ(Sᵖ)` (`EquivariantHomotopy.lean`)
reads a generalized loop on the cube `I^{a-b} × I^b` (the trivial coordinates first, the sign ones
behind them) through TauCeti's cube map of `S^{bσ}`, and reads `S^{p,q}` as `Sᵖ` with the sign
coordinates first. Here it is compared with TauCeti's suspension `sphereSuspensionHom`, which puts
the new coordinate last, both in the cube and in the sphere. The two orders differ by a permutation
of coordinates, and the statements keep it (nothing is hidden in a sign).

* **The sign suspension** (`c2Underlying_c2SignSuspension`, for `1 ≤ b`, `1 ≤ p`): the new cube
  coordinate is the last of the sign ones, hence the last of the cube, as for TauCeti. In the
  sphere the new coordinate is the last of the `q + 1` sign ones, not the last of the `p + 1`:
  `underlying (Σ_σ x) = (permSphere (signPerm p q))_* (Σ (underlying x))`, where `signPerm` moves the
  coordinate `p` to `q` and shifts `q, …, p - 1` up (`signPerm_val`), a homeomorphism of `S^{p+1}`
  of degree `(-1)^{p-q}` that fixes the base point. The cube maps of `S^{(b+1)σ}` and of
  `S^{bσ} ∧ S^σ` are not equal but nowhere antipodal, hence homotopic relative to the boundary
  (`repCube_succ_homotopicRel`), and the underlying loop only depends on that class
  (`underlyingLoop_homotopic`).
* **The trivial suspension** (`c2Underlying_c2Suspension`, for `1 ≤ p`): the new coordinate of the
  sphere is the last trivial one, the last of `S^{p+1}`, as for TauCeti; but in the cube the new
  coordinate stands behind the `a - b` trivial ones and before the `b` sign ones, not last. The
  cube permutation `trivRot` moves it to the end (a transposition of the new coordinate across `b`
  others, which acts by `(-1)^b` on `π_{a+1}`, not formalized):
  `congrEquiv (trivRot a b) (underlying (Σ x)) = Σ (underlying x)`.

Both go through `underlying_suspension_core`: a loop of the form `(t, s) ↦ γ t ∧ κ s` in ordered
coordinates is TauCeti's suspension of `γ` (`SmashSuspension.lean`, the two maps are nowhere
antipodal). Open: `b = 0` for the sign suspension (`S^{0σ} = S⁰` has no TauCeti cube map to
compare with; `x ∧ south pole` has to be shown the identity instead), and that the two coordinate
permutations act by `±1` on the stable stems (so that the underlying maps form a cocone, up to
signs, on the `ρ`-suspensions of `EquivariantStable.lean`).
-/

@[expose] public section

open TauCeti Metric Topology
open scoped unitInterval

noncomputable section

namespace AtlasOfSpheres

/-- The ordered-coordinates homeomorphism `repToSphere` with the standard order of the coordinates
is the underlying homeomorphism of `S^{m+nσ}`. -/
theorem repToSphere_finSumFinEquiv (m n : ℕ) (x : RepSphere m n) :
    repToSphere (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m)) x =
      RepSphere.underlyingHomeomorph m n x := by
  apply Subtype.ext
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [repToSphere, Homeomorph.trans_apply, PSph.toSphere_last, RepSphere.toPSph_apply]
    have := underlyingHomeomorph_apply x (Sum.inr (Fin.last m))
    have h : (finSumFinEquiv (m := n) (n := m + 1) (Sum.inr (Fin.last m))) = Fin.last (n + m) :=
      Fin.ext (by simp)
    rw [h] at this
    rw [this]
    rfl
  · obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m)).surjective i
    rw [repToSphere, Homeomorph.trans_apply, PSph.toSphere_castSucc, RepSphere.toPSph_apply]
    have := underlyingHomeomorph_apply x ((repIndex m n).symm (some j))
    have h : (finSumFinEquiv (m := n) (n := m + 1) ((repIndex m n).symm (some j))) =
        (finSumFinEquiv j).castSucc := by
      rcases j with j | j
      · exact Fin.ext (by simp [repIndex])
      · exact Fin.ext (by simp [repIndex])
    rw [h] at this
    exact this.symm

/-- **Smashing with a circle, the new coordinate last, is TauCeti's suspension**, for a loop
read in ordered coordinates: if `Q` is `(t, s) ↦ γ t ∧ κ s` in the ordered coordinates, and `δ` is
`γ` in the coordinates `β`, then the class of `Q` is the suspension of the class of `δ`. -/
theorem underlying_suspension_core {d q a' b' k m : ℕ} [Unique (Fin b' ⊕ Fin a')] [NeZero k]
    (β : Fin q ⊕ Fin d ≃ Fin k) (κ : I → RepSphere a' b')
    (hκ : ∀ s, PSph.Over (RepSphere.toPSph a' b' (κ s)) s)
    (δ : GenLoop (Fin (m + 1)) (Sphere k) (Sphere.pt k))
    (Q : GenLoop (Fin (m + 2)) (Sphere (k + 1)) (Sphere.pt (k + 1)))
    (γ : (I^(Fin (m + 1))) → RepSphere d q)
    (hδ : ∀ t, δ t = repToSphere β (γ t))
    (hQ : ∀ t, Q t = repToSphere (stepIndex a' b' β)
      (RepSphere.smash d q a' b' (γ (Fin.init t), κ (t (Fin.last (m + 1)))))) :
    (⟦Q⟧ : SpherePi (k + 1) (m + 2)) = sphereSuspensionHom k m (⟦δ⟧ : SpherePi k (m + 1)) := by
  refine PSph.mk_eq_sphereSuspensionHom β (fun s ↦ RepSphere.toPSph a' b' (κ s)) hκ δ Q
    fun t ↦ ?_
  rw [hQ, repToSphere_smash, hδ]

/-- The homeomorphism of `Sⁿ` that permutes the `n` coordinates before the last one. -/
def permSphere {k : ℕ} (r : Fin k ≃ Fin k) : Sphere k ≃ₜ Sphere k :=
  (PSph.toSphere (Equiv.refl (Fin k))).symm.trans (PSph.toSphere r)

/-- Reordering the coordinates of a representation sphere permutes those of the sphere. -/
theorem repToSphere_trans {d q k : ℕ} (β : Fin q ⊕ Fin d ≃ Fin k) (r : Fin k ≃ Fin k)
    (x : RepSphere d q) :
    repToSphere (β.trans r) x = permSphere r (repToSphere β x) := by
  have h : (PSph.toSphere (Equiv.refl (Fin k))).symm (PSph.toSphere β (RepSphere.toPSph d q x)) =
      PSph.reindex β (RepSphere.toPSph d q x) := by
    rw [Homeomorph.symm_apply_eq, PSph.toSphere_reindex]
    rfl
  rw [permSphere, repToSphere, repToSphere, Homeomorph.trans_apply, Homeomorph.trans_apply,
    Homeomorph.trans_apply, h, PSph.toSphere_reindex]

/-- The cast of the sphere dimension, on the ordered coordinates. -/
theorem sphereCongr_repToSphere {d q k k' : ℕ} (h : k = k') (β : Fin q ⊕ Fin d ≃ Fin k)
    (x : RepSphere d q) :
    sphereCongr h (repToSphere β x) = repToSphere (β.trans (finCongr h)) x := by
  subst h
  rfl

/-- The cast of the exponents of a representation sphere, on the ordered coordinates. -/
theorem repToSphere_congr {m m' n n' k : ℕ} (h₁ : m = m') (h₂ : n = n')
    (β : Fin n' ⊕ Fin m' ≃ Fin k) (w : RepSphere m n) :
    repToSphere β (RepSphere.congr h₁ h₂ w) =
      repToSphere ((Equiv.sumCongr (finCongr h₂) (finCongr h₁)).trans β) w := by
  subst h₁ h₂
  have e : ((finCongr rfl).sumCongr (finCongr rfl)).trans β = β :=
    Equiv.ext fun x => by rcases x <;> rfl
  rw [e]
  rfl

/-- The underlying homeomorphism of `S^{p,q}` is the ordered one, sign coordinates first. -/
theorem c2UnderlyingHomeomorph_eq (p q : ℕ) (hq : q ≤ p) (x : RepSphere (p - q) q) :
    c2UnderlyingHomeomorph p q hq x =
      repToSphere ((finSumFinEquiv : Fin q ⊕ Fin (p - q) ≃ Fin (q + (p - q))).trans
        (finCongr (Nat.add_sub_of_le hq))) x := by
  rw [c2UnderlyingHomeomorph, Homeomorph.trans_apply, ← repToSphere_finSumFinEquiv,
    sphereCongr_repToSphere]

/-- With no trivial coordinates, adding the sign coordinate last is the standard order. -/
theorem stepIndex_sign_zero (b : ℕ) :
    stepIndex 0 1 (finSumFinEquiv : Fin b ⊕ Fin 0 ≃ Fin (b + 0)) =
      (finSumFinEquiv : Fin (b + 1) ⊕ Fin (0 + 0) ≃ Fin (b + 1 + (0 + 0))) := by
  apply Equiv.ext
  intro x
  obtain ⟨u, rfl⟩ := (RepSphere.smashIndex 0 b 0 1).surjective x
  rcases u with u | u
  · rw [stepIndex_inl]
    rcases u with j | j
    · exact Fin.ext (by simp [RepSphere.smashIndex]; rfl)
    · exact j.elim0
  · rw [stepIndex_inr]
    rcases u with j | j
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact Fin.ext (by simp [RepSphere.smashIndex, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right])
    · exact j.elim0

/-- The cube map of `S^{(b+1)σ}` is nowhere antipodal to the smash of the cube maps of `S^{bσ}`
and of `S^σ`. -/
theorem repCube_succ_ne_neg (b : ℕ) [NeZero b] (s : I^(Fin (b + 1))) :
    (repToSphere (finSumFinEquiv : Fin (b + 1) ⊕ Fin (0 + 0) ≃ Fin (b + 1 + (0 + 0)))
        (repCube (b + 1) s) : EuclideanSpace ℝ (Fin (b + 1 + 1))) ≠
      -(repToSphere (finSumFinEquiv : Fin (b + 1) ⊕ Fin (0 + 0) ≃ Fin (b + 1 + (0 + 0)))
        (RepSphere.smash 0 b 0 1 (repCube b (Fin.init s), repCube 1 fun _ ↦ s (Fin.last b))) :
          EuclideanSpace ℝ (Fin (b + 1 + 1))) := by
  have E1 : repToSphere (finSumFinEquiv : Fin b ⊕ Fin 0 ≃ Fin (b + 0)) (repCube b (Fin.init s)) =
      cubeToSphere b (Fin.init s) := by
    rw [repToSphere_finSumFinEquiv, repCube]
    exact Homeomorph.apply_symm_apply _ _
  have E2 : repToSphere (finSumFinEquiv : Fin (b + 1) ⊕ Fin (0 + 0) ≃ Fin (b + 1 + (0 + 0)))
      (repCube (b + 1) s) = cubeToSphere (b + 1) s := by
    rw [repToSphere_finSumFinEquiv, repCube]
    exact Homeomorph.apply_symm_apply _ _
  rw [E2, ← stepIndex_sign_zero b, repToSphere_smash, E1]
  have key := PSph.smash_ne_neg (finSumFinEquiv : Fin b ⊕ Fin 0 ≃ Fin (b + 0))
    ((PSph.toSphere (finSumFinEquiv : Fin b ⊕ Fin 0 ≃ Fin (b + 0))).symm
      (repToSphere (finSumFinEquiv : Fin b ⊕ Fin 0 ≃ Fin (b + 0)) (repCube b (Fin.init s))))
    (over_repCube (s (Fin.last b)))
  have hS : sphereSuspensionMap (b + 0) (cubeToSphere b (Fin.init s), s (Fin.last b)) =
      cubeToSphere (b + 1) s := by
    have := sphereSuspensionMap_cubeToSphere (n := b) (Fin.init s) (s (Fin.last b))
    rw [Fin.snoc_init_self] at this
    exact this
  rw [Homeomorph.apply_symm_apply, E1, hS] at key
  intro h
  refine key ?_
  rw [h, neg_neg]

/-- The cube map of `S^{(b+1)σ}` rewritten through the smash product: `(s, u) ↦ [κ_b s, κ_1 u]`. -/
def signCubeSmash (b : ℕ) : C(I^(Fin (b + 1)), RepSphere 0 (b + 1)) :=
  (RepSphere.smash 0 b 0 1).comp ⟨fun s => (repCube b (Fin.init s), repCube 1 fun _ => s (Fin.last b)),
    ((map_continuous (repCube b)).comp (continuous_pi fun i => continuous_apply i.castSucc)).prodMk
      ((map_continuous (repCube 1)).comp (continuous_pi fun _ => continuous_apply _))⟩

/-- The cube map of `S^{(b+1)σ}` is the smash of the cube map on the first `b` coordinates with the
cube map on the last one. -/
theorem signCubeSmash_apply (b : ℕ) (s : I^(Fin (b + 1))) :
    signCubeSmash b s =
      RepSphere.smash 0 b 0 1 (repCube b (Fin.init s), repCube 1 fun _ => s (Fin.last b)) :=
  rfl

/-- **The cube map of `S^{(b+1)σ}` is homotopic to the smash of the cube maps**, relative to the
boundary of the cube: they are nowhere antipodal (`repCube_succ_ne_neg`). -/
theorem repCube_succ_homotopicRel (b : ℕ) [NeZero b] :
    (repCube (b + 1)).HomotopicRel (signCubeSmash b) (Cube.boundary (Fin (b + 1))) := by
  let e := repToSphere (finSumFinEquiv : Fin (b + 1) ⊕ Fin (0 + 0) ≃ Fin (b + 1 + (0 + 0)))
  have h := sphere_homotopicRel_of_ne_neg (e.toContinuousMap.comp (repCube (b + 1)))
    (e.toContinuousMap.comp (signCubeSmash b)) (fun s => repCube_succ_ne_neg b s)
    (Cube.boundary (Fin (b + 1))) (fun s hs => by
      change e (repCube (b + 1) s) = e (signCubeSmash b s)
      rw [repCube_boundary _ s hs, signCubeSmash_apply]
      refine congrArg e ?_
      obtain ⟨y, t, rfl⟩ : ∃ (y : I^(Fin b)) (t : I), s = Fin.snoc y t :=
        ⟨Fin.init s, s (Fin.last b), (Fin.snoc_init_self s).symm⟩
      rw [Fin.init_snoc, Fin.snoc_last, eq_comm, RepSphere.smash_eq_pt_iff]
      rcases Cube.snoc_mem_boundary_iff.1 hs with hy | ht
      · exact Or.inl (repCube_boundary b _ hy)
      · refine Or.inr ((repCube_eq_pt_iff 1 _).2 ?_)
        simpa [Cube.boundary] using ht)
  have h' := h.comp_continuousMap e.symm.toContinuousMap
  have c : ∀ f : C(I^(Fin (b + 1)), RepSphere 0 (b + 1)),
      e.symm.toContinuousMap.comp (e.toContinuousMap.comp f) = f := fun f =>
    ContinuousMap.ext fun s => e.symm_apply_apply _
  rwa [c, c] at h'

section Underlying

variable {G : Type*} [Group G]
  {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MulAction G Y] {y₀ : Y}
  {X : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X} {hx₀ : x₀ ∈ MulAction.fixedPoints G X}
  {N M : Type*}

/-- **The underlying loop only depends on the homotopy class of `κ`** (relative to `∂Iᴹ`):
homotopic cube maps `κ ≃ κ'` that collapse the boundary give homotopic underlying loops. -/
theorem underlyingLoop_homotopic (κ κ' : C(I^M, Y)) (hκ : ∀ s ∈ Cube.boundary M, κ s = y₀)
    (hκ' : ∀ s ∈ Cube.boundary M, κ' s = y₀) (h : κ.HomotopicRel κ' (Cube.boundary M))
    (γ : EquivLoop G Y X y₀ x₀ N hx₀) :
    GenLoop.Homotopic (underlyingLoop κ hκ γ) (underlyingLoop κ' hκ' γ) := by
  obtain ⟨H⟩ := h
  let L : C(I × I^(N ⊕ M), X) := (evalMap G Y y₀ X x₀).comp
    ⟨fun q => (H (q.1, fun j => q.2 (Sum.inr j)), γ.1 fun i => q.2 (Sum.inl i)),
      (H.continuous.comp (continuous_fst.prodMk (continuous_pi fun j =>
        (continuous_apply (Sum.inr j)).comp continuous_snd))).prodMk
        (γ.1.continuous.comp (continuous_pi fun i =>
          (continuous_apply (Sum.inl i)).comp continuous_snd))⟩
  have hL : ∀ r t, L (r, t) = (γ.1 fun i => t (Sum.inl i)).1 (H (r, fun j => t (Sum.inr j))) :=
    fun _ _ => rfl
  refine ⟨{ toContinuousMap := L, map_zero_left := fun t => ?_, map_one_left := fun t => ?_,
            prop' := ?_ }⟩
  · change L (0, t) = _
    rw [hL, H.apply_zero]
    rfl
  · change L (1, t) = _
    rw [hL, H.apply_one]
    rfl
  · intro r t ht
    change L (r, t) = underlyingLoop κ hκ γ t
    rw [hL, underlyingLoop_apply]
    obtain ⟨k, hk⟩ := ht
    rcases k with i | j
    · have h1 := γ.2 (fun i => t (Sum.inl i)) ⟨i, hk⟩
      change (γ.1 fun i => t (Sum.inl i)).1 _ = (γ.1 fun i => t (Sum.inl i)).1 _
      rw [h1]
      rfl
    · have h1 : (fun j => t (Sum.inr j)) ∈ Cube.boundary M := ⟨j, hk⟩
      change (γ.1 fun i => t (Sum.inl i)).1 _ = (γ.1 fun i => t (Sum.inl i)).1 _
      rw [H.eq_fst r h1, hκ _ h1]

end Underlying

/-- A permutation of coordinates fixes the base point of the sphere. -/
theorem permSphere_pt {k : ℕ} (r : Fin k ≃ Fin k) : permSphere r (Sphere.pt k) = Sphere.pt k := by
  have h1 : (PSph.toSphere (Equiv.refl (Fin k))).symm (Sphere.pt k) = PSph.pole _ := by
    rw [Homeomorph.symm_apply_eq]
    exact ((PSph.toSphere_eq_iff _ _).2 rfl).symm
  rw [permSphere, Homeomorph.trans_apply, h1]
  exact (PSph.toSphere_eq_iff r _).2 rfl

/-- The permutation of the `p + 1` coordinates before the pole of `S^{p+1}` that goes from the order
of TauCeti's suspension (the new coordinate last) to the order of `S^{p+1,q+1}` (the sign
coordinates first, the new one the last of them). -/
def signPerm (p q : ℕ) (hq : q ≤ p) : Fin (p + 1) ≃ Fin (p + 1) :=
  (stepIndex 0 1 ((finSumFinEquiv : Fin q ⊕ Fin (p - q) ≃ Fin (q + (p - q))).trans
      (finCongr (Nat.add_sub_of_le hq)))).symm.trans
    ((Equiv.sumCongr (finCongr (rfl : q + 1 = q + 1)) (finCongr (by omega : p - q + 0 = p + 1 - (q + 1)))).trans
      ((finSumFinEquiv : Fin (q + 1) ⊕ Fin (p + 1 - (q + 1)) ≃ Fin (q + 1 + (p + 1 - (q + 1)))).trans
        (finCongr (Nat.add_sub_of_le (by omega : q + 1 ≤ p + 1)))))

/-- **The permutation `signPerm`, explicitly**: the `q` sign coordinates stay, the trivial ones
`q, …, p - 1` move up by one, and the new coordinate `p` (TauCeti's last) goes to `q`. -/
theorem signPerm_val (p q : ℕ) (hq : q ≤ p) (z : Fin (p + 1)) :
    (signPerm p q hq z : ℕ) =
      if (z : ℕ) < q then (z : ℕ) else if (z : ℕ) < p then (z : ℕ) + 1 else q := by
  obtain ⟨u, rfl⟩ := (PSph.sucIndex (Fin 1 ⊕ Fin 0) ((finSumFinEquiv : Fin q ⊕ Fin (p - q) ≃
    Fin (q + (p - q))).trans (finCongr (Nat.add_sub_of_le hq)))).surjective z
  have h : PSph.sucIndex (Fin 1 ⊕ Fin 0) ((finSumFinEquiv : Fin q ⊕ Fin (p - q) ≃
    Fin (q + (p - q))).trans (finCongr (Nat.add_sub_of_le hq))) u =
      stepIndex 0 1 ((finSumFinEquiv : Fin q ⊕ Fin (p - q) ≃ Fin (q + (p - q))).trans
        (finCongr (Nat.add_sub_of_le hq))) (RepSphere.smashIndex (p - q) q 0 1 u) := by
    simp [stepIndex]
  rw [h]
  simp only [signPerm, Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases u with (j | i) | u
  · rw [stepIndex_inl]
    simp [RepSphere.smashIndex]
  · rw [stepIndex_inl]
    simp [RepSphere.smashIndex]
    have hi := i.2
    rw [show ((finSumFinEquiv (Sum.inl i) : Fin (p - q + 0)) : ℕ) = i.val from rfl]
    split_ifs <;> omega
  · rw [stepIndex_inr]
    rcases u with j | j
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      simp [RepSphere.smashIndex]
      intro h
      omega
    · exact j.elim0

/-- The coordinates `Fin q ⊕ Fin (p - q)` of `ℝ^{qσ} ⊕ ℝ^{p-q}`, the sign ones first, as `Fin p`. -/
def signTrivIndex (p q : ℕ) (hq : q ≤ p) : Fin q ⊕ Fin (p - q) ≃ Fin p :=
  (finSumFinEquiv : Fin q ⊕ Fin (p - q) ≃ Fin (q + (p - q))).trans (finCongr (Nat.add_sub_of_le hq))

/-- The loop of `Sᵖ` that represents the underlying class of a based `C₂`-loop `γ` of
`Map_*(S^{bσ}, S^{p,q})`: `γ` read on the cube `I^a` through the coordinates of `S^{(a-b) + bσ}`. -/
noncomputable def c2UnderlyingLoop (p q a b : ℕ) (hq : q ≤ p) (hb : b ≤ a)
    (γ : EquivLoop C₂ (RepSphere 0 b) (RepSphere (p - q) q) (RepSphere.pt 0 b)
      (RepSphere.pt (p - q) q) (Fin (a - b)) RepSphere.pt_mem_fixedPoints) :
    GenLoop (Fin a) (Sphere p) (Sphere.pt p) :=
  GenLoop.map ⟨c2UnderlyingHomeomorph p q hq, (c2UnderlyingHomeomorph p q hq).continuous⟩
    (c2UnderlyingHomeomorph_pt p q hq)
    (GenLoop.congr (RepSphere.pt (p - q) q) (c2UnderlyingIndex a b hb)
      (underlyingLoop (repCube b) (repCube_boundary b) γ))

/-- The underlying class of `[γ]` is the class of `c2UnderlyingLoop γ`. -/
theorem c2Underlying_mk (p q a b : ℕ) (hq : q ≤ p) (hb : b ≤ a)
    (γ : EquivLoop C₂ (RepSphere 0 b) (RepSphere (p - q) q) (RepSphere.pt 0 b)
      (RepSphere.pt (p - q) q) (Fin (a - b)) RepSphere.pt_mem_fixedPoints) :
    c2Underlying p q a b hq hb ⟦γ⟧ = (⟦c2UnderlyingLoop p q a b hq hb γ⟧ : SpherePi p a) := by
  change HomotopyGroup.homeomorphEquivOfEq _ _
    (HomotopyGroup.congrEquiv _ ⟦underlyingLoop (repCube b) (repCube_boundary b) γ⟧) = _
  rw [HomotopyGroup.congrEquiv_mk]
  rfl

/-- The value of `c2UnderlyingLoop γ` at a point `T` of the cube: the value of `γ` at the trivial
coordinates of `T`, evaluated at the point of `S^{bσ}` given by the sign coordinates. -/
theorem c2UnderlyingLoop_apply (p q a b : ℕ) (hq : q ≤ p) (hb : b ≤ a)
    (γ : EquivLoop C₂ (RepSphere 0 b) (RepSphere (p - q) q) (RepSphere.pt 0 b)
      (RepSphere.pt (p - q) q) (Fin (a - b)) RepSphere.pt_mem_fixedPoints) (T : I^(Fin a)) :
    c2UnderlyingLoop p q a b hq hb γ T = repToSphere (signTrivIndex p q hq)
      ((γ fun i => T (c2UnderlyingIndex a b hb (Sum.inl i))).1
        (repCube b fun j => T (c2UnderlyingIndex a b hb (Sum.inr j)))) := by
  rw [c2UnderlyingLoop, GenLoop.map_apply, GenLoop.congr_apply, underlyingLoop_apply]
  exact c2UnderlyingHomeomorph_eq p q hq _

/-- The smash map `S^{bσ} ∧ S^σ` on the cube sends the boundary of the cube to the base point. -/
theorem signCubeSmash_boundary (b : ℕ) [NeZero b] :
    ∀ s ∈ Cube.boundary (Fin (b + 1)), signCubeSmash b s = RepSphere.pt 0 (b + 1) :=
  fun s hs => ((repCube_succ_homotopicRel b).fst_eq_snd hs).symm.trans (repCube_boundary _ s hs)

/-- The underlying loop of the sign suspension of `γ`, at a point `T` of the cube: the smash of the
value of `γ` with the last coordinate, read in `Sᵖ⁺¹` after the permutation `signPerm`. -/
theorem underlyingLoop_c2SignSuspensionLoop_apply (p q m b : ℕ) (hq : q ≤ p) (hb : b ≤ m + 1)
    [NeZero b]
    (γ : EquivLoop C₂ (RepSphere 0 b) (RepSphere (p - q) q) (RepSphere.pt 0 b)
      (RepSphere.pt (p - q) q) (Fin (m + 1 - b)) RepSphere.pt_mem_fixedPoints)
    (T : I^(Fin (m + 1 + 1))) :
    c2UnderlyingHomeomorph (p + 1) (q + 1) (by omega)
      ((GenLoop.congr (RepSphere.pt (p + 1 - (q + 1)) (q + 1))
        (c2UnderlyingIndex (m + 1 + 1) (b + 1) (by omega))
          (underlyingLoop (signCubeSmash b) (signCubeSmash_boundary b)
            (c2SignSuspensionLoop p q (m + 1) b γ))) T) =
    permSphere (signPerm p q hq) (repToSphere (stepIndex 0 1
      ((finSumFinEquiv : Fin q ⊕ Fin (p - q) ≃ Fin (q + (p - q))).trans
        (finCongr (Nat.add_sub_of_le hq))))
      (RepSphere.smash (p - q) q 0 1
        ((γ fun i => (Fin.init T) (c2UnderlyingIndex (m + 1) b hb (Sum.inl i))).1
          (repCube b fun j => (Fin.init T) (c2UnderlyingIndex (m + 1) b hb (Sum.inr j))),
         repCube 1 fun _ => T (Fin.last (m + 1))))) := by
  rw [GenLoop.congr_apply, underlyingLoop_apply]
  erw [c2SignSuspensionLoop_apply]
  rw [signCubeSmash_apply]
  erw [smashRight_apply]
  rw [ c2UnderlyingHomeomorph_eq, signSmash_apply,
    repToSphere_congr, ← repToSphere_trans]
  have hE : (stepIndex 0 1 ((finSumFinEquiv : Fin q ⊕ Fin (p - q) ≃ Fin (q + (p - q))).trans
      (finCongr (Nat.add_sub_of_le hq)))).trans (signPerm p q hq) =
      ((Equiv.sumCongr (finCongr (rfl : q + 1 = q + 1))
        (finCongr (by omega : p - q + 0 = p + 1 - (q + 1)))).trans
      ((finSumFinEquiv : Fin (q + 1) ⊕ Fin (p + 1 - (q + 1)) ≃ Fin (q + 1 + (p + 1 - (q + 1)))).trans
      (finCongr (Nat.add_sub_of_le (by omega : q + 1 ≤ p + 1))))) :=
    Equiv.ext fun x => by simp [signPerm]
  rw [hE]
  have hN : (fun i => T (c2UnderlyingIndex (m + 1 + 1) (b + 1) (by omega)
      (Sum.inl (finCongr (by omega : m + 1 - b = m + 1 + 1 - (b + 1)) i)))) =
      fun i => (Fin.init T) (c2UnderlyingIndex (m + 1) b hb (Sum.inl i)) :=
    funext fun i => congrArg T (Fin.ext (by simp [c2UnderlyingIndex]))
  have hM : (Fin.init fun j => T (c2UnderlyingIndex (m + 1 + 1) (b + 1) (by omega) (Sum.inr j))) =
      fun j => (Fin.init T) (c2UnderlyingIndex (m + 1) b hb (Sum.inr j)) :=
    funext fun j => congrArg T (Fin.ext (by simp [c2UnderlyingIndex]))
  have hl : T (c2UnderlyingIndex (m + 1 + 1) (b + 1) (by omega) (Sum.inr (Fin.last b))) =
      T (Fin.last (m + 1)) :=
    congrArg T (Fin.ext (by simp [c2UnderlyingIndex]; omega))
  rw [hN, hM, hl]

/-- The underlying class of the sign suspension is the sphere suspension of the underlying class, up
to the coordinate permutation `signPerm`. -/
theorem c2Underlying_c2SignSuspension (p q m b : ℕ) (hq : q ≤ p) (hb : b ≤ m + 1) [NeZero b]
    [NeZero p] (x : C2Pi p q (m + 1) b) :
    c2Underlying (p + 1) (q + 1) (m + 1 + 1) (b + 1) (by omega) (by omega)
        (c2SignSuspension p q (m + 1) b x) =
      HomotopyGroup.homeomorphEquivOfEq (permSphere (signPerm p q hq)) (permSphere_pt _)
        (sphereSuspensionHom p m (c2Underlying p q (m + 1) b hq hb x)) := by
  refine Quotient.inductionOn x fun γ => ?_
  have hκ := signCubeSmash_boundary b
  have h1 : c2Underlying (p + 1) (q + 1) (m + 1 + 1) (b + 1) (by omega) (by omega)
      (c2SignSuspension p q (m + 1) b ⟦γ⟧) =
      HomotopyGroup.homeomorphEquivOfEq (c2UnderlyingHomeomorph (p + 1) (q + 1) (by omega))
        (c2UnderlyingHomeomorph_pt (p + 1) (q + 1) (by omega))
        (HomotopyGroup.congrEquiv (c2UnderlyingIndex (m + 1 + 1) (b + 1) (by omega))
          (underlying (repCube (b + 1)) (repCube_boundary (b + 1))
            (⟦c2SignSuspensionLoop p q (m + 1) b γ⟧ :
              EquivariantHomotopyGroup C₂ _ _ _ _ _ _))) := by
    rw [c2SignSuspension_mk]
    rfl
  set Γ := c2SignSuspensionLoop p q (m + 1) b γ
  have h2 : underlying (repCube (b + 1)) (repCube_boundary (b + 1))
      (⟦Γ⟧ : EquivariantHomotopyGroup C₂ _ _ _ _ _ _) =
      underlying (signCubeSmash b) hκ (⟦Γ⟧ : EquivariantHomotopyGroup C₂ _ _ _ _ _ _) := by
    rw [underlying_mk, underlying_mk]
    exact Quotient.sound (underlyingLoop_homotopic _ _ (repCube_boundary (b + 1)) hκ
      (repCube_succ_homotopicRel b) Γ)
  rw [h1, h2, underlying_mk, HomotopyGroup.congrEquiv_mk]
  -- the pointwise value of the underlying loop of `Γ`
  have hL := underlyingLoop_c2SignSuspensionLoop_apply p q m b hq hb γ
  -- the loop of the underlying class of `γ`
  let β0 := signTrivIndex p q hq
  let γ' : (I^(Fin (m + 1))) → RepSphere (p - q) q := fun T =>
    (γ fun i => T (c2UnderlyingIndex (m + 1) b hb (Sum.inl i))).1
      (repCube b fun j => T (c2UnderlyingIndex (m + 1) b hb (Sum.inr j)))
  let δ := c2UnderlyingLoop p q (m + 1) b hq hb γ
  have hδ := c2Underlying_mk p q (m + 1) b hq hb γ
  have hδ' : ∀ T, δ T = repToSphere β0 (γ' T) := c2UnderlyingLoop_apply p q (m + 1) b hq hb γ
  let L' : GenLoop (Fin (m + 1 + 1)) (Sphere (p + 1)) (Sphere.pt (p + 1)) :=
    GenLoop.map ⟨c2UnderlyingHomeomorph (p + 1) (q + 1) (by omega),
        (c2UnderlyingHomeomorph (p + 1) (q + 1) (by omega)).continuous⟩
      (c2UnderlyingHomeomorph_pt (p + 1) (q + 1) (by omega))
      (GenLoop.congr (RepSphere.pt (p + 1 - (q + 1)) (q + 1))
        (c2UnderlyingIndex (m + 1 + 1) (b + 1) (by omega)) (underlyingLoop (signCubeSmash b) hκ Γ))
  let π := permSphere (signPerm p q hq)
  let Q : GenLoop (Fin (m + 1 + 1)) (Sphere (p + 1)) (Sphere.pt (p + 1)) :=
    GenLoop.map ⟨π.symm, π.symm.continuous⟩ ((Homeomorph.symm_apply_eq _).2 (permSphere_pt _).symm) L'
  have hQ : ∀ T, Q T = repToSphere (stepIndex 0 1 β0)
      (RepSphere.smash (p - q) q 0 1 (γ' (Fin.init T), repCube 1 fun _ => T (Fin.last (m + 1)))) :=
    fun T => by
      rw [GenLoop.map_apply]
      change π.symm (L' T) = _
      rw [Homeomorph.symm_apply_eq]
      exact (GenLoop.map_apply _ _ _ T).trans (hL T)
  have hcore := underlying_suspension_core (a' := 0) (b' := 1) β0 (fun s => repCube 1 fun _ => s)
    (fun s => over_repCube s) δ Q γ' hδ' hQ
  rw [hδ, ← hcore]
  change (⟦L'⟧ : SpherePi (p + 1) (m + 1 + 1)) =
    (⟦GenLoop.map ⟨π, π.continuous⟩ (permSphere_pt _) Q⟧ : SpherePi (p + 1) (m + 1 + 1))
  refine congrArg _ (GenLoop.ext _ _ fun T => ?_)
  refine Eq.trans ?_ (GenLoop.map_apply _ _ Q T).symm
  rw [show Q T = π.symm (L' T) from GenLoop.map_apply _ _ L' T]
  exact (Homeomorph.apply_symm_apply π _).symm

/-! ## The trivial suspension -/

/-- The permutation of the `a + 1` cube coordinates of `π_{a+1}` that moves the suspension coordinate
from the last of the `a + 1 - b` trivial ones (position `a - b`) to the end, behind the `b` sign
ones: the coordinates before it stay, those behind it move up by one. -/
def trivRot (a b : ℕ) : Fin (a + 1) ≃ Fin (a + 1) where
  toFun k := ⟨if k.val < a - b then k.val else if k.val = a - b then a else k.val - 1, by
    split_ifs <;> omega⟩
  invFun k := ⟨if k.val < a - b then k.val else if k.val = a then a - b else k.val + 1, by
    split_ifs <;> omega⟩
  left_inv k := Fin.ext (by simp only; split_ifs <;> omega)
  right_inv k := Fin.ext (by simp only; split_ifs <;> omega)

/-- With the trivial coordinates and the new one, adding the trivial coordinate last is the standard
order. -/
theorem stepIndex_triv (p q : ℕ) (hq : q ≤ p) :
    stepIndex 1 0 ((finSumFinEquiv : Fin q ⊕ Fin (p - q) ≃ Fin (q + (p - q))).trans
        (finCongr (Nat.add_sub_of_le hq))) =
      (Equiv.sumCongr (finCongr (by omega : q + 0 = q)) (finCongr (by omega : p - q + 1 = p + 1 - q))).trans
        ((finSumFinEquiv : Fin q ⊕ Fin (p + 1 - q) ≃ Fin (q + (p + 1 - q))).trans
          (finCongr (Nat.add_sub_of_le (by omega : q ≤ p + 1)))) := by
  apply Equiv.ext
  intro x
  obtain ⟨u, rfl⟩ := (RepSphere.smashIndex (p - q) q 1 0).surjective x
  rcases u with (j | i) | u
  · rw [stepIndex_inl]
    exact Fin.ext (by simp [RepSphere.smashIndex]; rfl)
  · rw [stepIndex_inl]
    exact Fin.ext (by simp [RepSphere.smashIndex])
  · rw [stepIndex_inr]
    rcases u with j | j
    · exact j.elim0
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact Fin.ext (by simp [RepSphere.smashIndex]; omega)

/-- The underlying loop of the trivial suspension of `γ`, after the rotation `trivRot`, at a point
`T` of the cube: the smash of the value of `γ` with the circle in the last coordinate. -/
theorem c2UnderlyingLoop_c2SuspensionLoop_apply (p q m b : ℕ) (hq : q ≤ p) (hb : b ≤ m + 1)
    (γ : EquivLoop C₂ (RepSphere 0 b) (RepSphere (p - q) q) (RepSphere.pt 0 b)
      (RepSphere.pt (p - q) q) (Fin (m + 1 - b)) RepSphere.pt_mem_fixedPoints)
    (T : I^(Fin (m + 1 + 1))) :
    (GenLoop.congr (Sphere.pt (p + 1)) (trivRot (m + 1) b)
      (c2UnderlyingLoop (p + 1) q (m + 1 + 1) b (by omega) (by omega)
        (c2SuspensionLoop p q (m + 1) b hq hb γ))) T =
      repToSphere (stepIndex 1 0 (signTrivIndex p q hq))
        (RepSphere.smash (p - q) q 1 0
          ((γ fun i => (Fin.init T) (c2UnderlyingIndex (m + 1) b hb (Sum.inl i))).1
            (repCube b fun j => (Fin.init T) (c2UnderlyingIndex (m + 1) b hb (Sum.inr j))),
           circleCube fun _ => T (Fin.last (m + 1)))) := by
  rw [GenLoop.congr_apply, c2UnderlyingLoop, GenLoop.map_apply, GenLoop.congr_apply,
    underlyingLoop_apply]
  erw [c2SuspensionLoop_apply]
  erw [c2UnderlyingHomeomorph_eq (p + 1) q (by omega)]
  rw [trivSmash_apply, repToSphere_congr, signTrivIndex,
    stepIndex_triv p q hq]
  have hN : (fun i => T (trivRot (m + 1) b (c2UnderlyingIndex (m + 1 + 1) b (by omega)
      (Sum.inl (finCongr (by omega : m + 1 - b + 1 = m + 1 + 1 - b) (Fin.castAdd 1 i)))))) =
      fun i => (Fin.init T) (c2UnderlyingIndex (m + 1) b hb (Sum.inl i)) :=
    funext fun i => congrArg T (Fin.ext (by simp [c2UnderlyingIndex, trivRot]))
  have hM : (fun j => T (trivRot (m + 1) b (c2UnderlyingIndex (m + 1 + 1) b (by omega)
      (Sum.inr j)))) =
      fun j => (Fin.init T) (c2UnderlyingIndex (m + 1) b hb (Sum.inr j)) :=
    funext fun j => congrArg T (Fin.ext (by
      simp [c2UnderlyingIndex, trivRot]; split_ifs <;> omega))
  have hl : (fun j : Fin 1 => T (trivRot (m + 1) b (c2UnderlyingIndex (m + 1 + 1) b (by omega)
      (Sum.inl (finCongr (by omega : m + 1 - b + 1 = m + 1 + 1 - b) (Fin.natAdd (m + 1 - b) j)))))) =
      fun _ => T (Fin.last (m + 1)) :=
    funext fun j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact congrArg T (Fin.ext (by simp [c2UnderlyingIndex, trivRot]))
  rw [hN, hM, hl]

/-- The underlying class of the trivial suspension is the sphere suspension of the underlying class,
up to the rotation `trivRot`. -/
theorem c2Underlying_c2Suspension (p q m b : ℕ) (hq : q ≤ p) (hb : b ≤ m + 1) [NeZero p]
    (x : C2Pi p q (m + 1) b) :
    HomotopyGroup.congrEquiv (trivRot (m + 1) b)
        (c2Underlying (p + 1) q (m + 1 + 1) b (by omega) (by omega)
          (c2Suspension p q (m + 1) b hq hb x)) =
      sphereSuspensionHom p m (c2Underlying p q (m + 1) b hq hb x) := by
  refine Quotient.inductionOn x fun γ => ?_
  set Γ := c2SuspensionLoop p q (m + 1) b hq hb γ
  let β0 := signTrivIndex p q hq
  let γ' : (I^(Fin (m + 1))) → RepSphere (p - q) q := fun T =>
    (γ fun i => T (c2UnderlyingIndex (m + 1) b hb (Sum.inl i))).1
      (repCube b fun j => T (c2UnderlyingIndex (m + 1) b hb (Sum.inr j)))
  let δ := c2UnderlyingLoop p q (m + 1) b hq hb γ
  have hδ := c2Underlying_mk p q (m + 1) b hq hb γ
  have hδ' : ∀ T, δ T = repToSphere β0 (γ' T) := c2UnderlyingLoop_apply p q (m + 1) b hq hb γ
  let L := c2UnderlyingLoop (p + 1) q (m + 1 + 1) b (by omega) (by omega) Γ
  have h1 : HomotopyGroup.congrEquiv (trivRot (m + 1) b)
      (c2Underlying (p + 1) q (m + 1 + 1) b (by omega) (by omega)
          (c2Suspension p q (m + 1) b hq hb ⟦γ⟧)) =
      (⟦GenLoop.congr (Sphere.pt (p + 1)) (trivRot (m + 1) b) L⟧ : SpherePi (p + 1) (m + 1 + 1)) := by
    rw [c2Suspension_mk, c2Underlying_mk, HomotopyGroup.congrEquiv_mk]
  have hQ := c2UnderlyingLoop_c2SuspensionLoop_apply p q m b hq hb γ
  have hcore := underlying_suspension_core (a' := 1) (b' := 0) β0
    (fun s => circleCube fun _ => s) (fun s => over_circleCube s) δ
    (GenLoop.congr (Sphere.pt (p + 1)) (trivRot (m + 1) b) L) γ' hδ' hQ
  rw [h1, hδ, ← hcore]

/-- The homomorphism form of `c2Underlying_c2SignSuspension`. -/
theorem c2UnderlyingHom_c2SignSuspensionHom (p q m b : ℕ) (hq : q ≤ p) (hb : b ≤ m + 1)
    [NeZero b] [NeZero p] [NeZero (m + 1 - b)] [NeZero (m + 1 + 1 - (b + 1))] [NeZero (m + 1)]
    [NeZero (m + 1 + 1)] (x : C2Pi p q (m + 1) b) :
    c2UnderlyingHom (p + 1) (q + 1) (m + 1 + 1) (b + 1) (by omega) (by omega)
        (c2SignSuspensionHom p q (m + 1) b x) =
      HomotopyGroup.homeomorphEquivOfEq (permSphere (signPerm p q hq)) (permSphere_pt _)
        (sphereSuspensionHom p m (c2UnderlyingHom p q (m + 1) b hq hb x)) := by
  simp only [coe_c2UnderlyingHom, coe_c2SignSuspensionHom]
  exact c2Underlying_c2SignSuspension p q m b hq hb x

/-- The homomorphism form of `c2Underlying_c2Suspension`. -/
theorem c2UnderlyingHom_c2SuspensionHom (p q m b : ℕ) (hq : q ≤ p) (hb : b ≤ m + 1) [NeZero p]
    [NeZero (m + 1 - b)] [NeZero (m + 1 + 1 - b)] [NeZero (m + 1)] [NeZero (m + 1 + 1)]
    (x : C2Pi p q (m + 1) b) :
    HomotopyGroup.congrEquiv (trivRot (m + 1) b)
        (c2UnderlyingHom (p + 1) q (m + 1 + 1) b (by omega) (by omega)
          (c2SuspensionHom p q (m + 1) b hq hb x)) =
      sphereSuspensionHom p m (c2UnderlyingHom p q (m + 1) b hq hb x) := by
  simp only [coe_c2UnderlyingHom, coe_c2SuspensionHom]
  exact c2Underlying_c2Suspension p q m b hq hb x

end AtlasOfSpheres

end
