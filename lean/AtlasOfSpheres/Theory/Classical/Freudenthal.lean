module

public import AtlasOfSpheres.Theory.Foundations.ConnectedMapHomology
public import AtlasOfSpheres.TauCeti
public import AtlasOfSpheres.ForTauCeti.Topology.Homotopy.HomotopyGroup.Cast
public import AtlasOfSpheres.ForTauCeti.CategoryTheory.Limits.Constructions.EventuallyConstant
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Sphere.Basic
public import TauCeti.AlgebraicTopology.Singular.Homotopy.ConnectedMap
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Loop
public import TauCeti.Topology.Homotopy.MappingPath.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.SerreFibration.Connected
public import TauCeti.Topology.Homotopy.SerreFibration.MappingPath

/-!
# Freudenthal's suspension theorem

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

For `n ≥ 2` the suspension `πₖ(Sⁿ) → πₖ₊₁(Sⁿ⁺¹)` is the map induced on `πₖ` by
`σ : Sⁿ → ΩSⁿ⁺¹`, which sends a point to the meridian through it. The homology of `ΩSⁿ⁺¹` vanishes
in the degrees `n + 1, …, 2n - 1`, so `σ` is an isomorphism on homology below degree `2n`. A map to
a simply connected space whose fibres are `(m - 1)`-connected, injective on `Hₘ` and onto on `Hₘ₊₁`,
has `m`-connected fibres (`FibreHomology.isZero_fibre` and Hurewicz's theorem). So `σ` is
`(2n - 1)`-connected.

* `isNConnected_succ` (in `Theory/Foundations/ConnectedMapHomology.lean`): the step from
  `m`-connected to `(m + 1)`-connected, for any map;
* `isNConnected_suspensionLoop`: `σ` is `(2n - 1)`-connected;
* `bijective_sphereSuspensionHom`, `surjective_sphereSuspensionHom`: *Freudenthal's theorem*;
* `bijective_stabClassical`, `surjective_stabClassical`: the same for the stabilization
  `πᵢ(Sⁿ) → πˢᵢ₋ₙ` of the atlas.

Source of the statement: H. Freudenthal, _Über die Klassen der Sphärenabbildungen I_, Compositio
Math. 5 (1938). The proof by the fibre of `σ` is the usual one with the homology of the loop space.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Metric AlgebraicTopology TauCeti TauCeti.TopCat
open scoped Topology Topology.Homotopy ContinuousMap

namespace AtlasOfSpheres.Freudenthal

open FibreHomology (H isZero_fibre)

/-! ## The map from the sphere to the loops on the next sphere -/

/-- The loops on `Sⁿ⁺¹` at its base point. -/
abbrev LoopSphere (n : ℕ) : Type := Path (Sphere.pt (n + 1)) (Sphere.pt (n + 1))

/-- `σ : Sⁿ → ΩSⁿ⁺¹`, which sends a point to the meridian through it. -/
def suspensionLoop (n : ℕ) [NeZero n] : C(Sphere n, LoopSphere n) :=
  ((cubeSphereReducedSuspensionHomeomorph n).toContinuousMap.loopMap
    (cubeSphereReducedSuspensionHomeomorph_basepoint)).comp ReducedSuspension.meridian

/-- $`\sigma` sends the base point of $`S^n` to the constant loop. -/
lemma suspensionLoop_pt (n : ℕ) [NeZero n] : suspensionLoop n (Sphere.pt n) = Path.refl _ := by
  rw [suspensionLoop, ContinuousMap.comp_apply, ReducedSuspension.meridian_basepoint]
  exact ContinuousMap.loopMap_refl _ _

/-- The suspension homomorphism $`E \colon \pi_{m+1}(S^n) \to \pi_{m+2}(S^{n+1})` is the map induced
by $`\sigma` on $`\pi_{m+1}`, followed by the isomorphism
$`\pi_{m+1}(\Omega S^{n+1}) \cong \pi_{m+2}(S^{n+1})`. -/
theorem sphereSuspensionHom_eq (n m : ℕ) [NeZero n] (a : SpherePi n (m + 1)) :
    sphereSuspensionHom n m a = HomotopyGroup.pathLoopSpaceMulEquiv m
      (HomotopyGroup.map (suspensionLoop n) (suspensionLoop_pt n) a) := by
  let h := (cubeSphereReducedSuspensionHomeomorph n).toContinuousMap
  have hh : h ReducedSuspension.basepoint = Sphere.pt (n + 1) :=
    cubeSphereReducedSuspensionHomeomorph_basepoint
  have key := ContinuousMap.pathLoopSpaceMulEquiv_map h hh (h.loopMap hh)
    (fun _ _ ↦ ContinuousMap.loopMap_apply _ _ _ _) m
    (HomotopyGroup.map ReducedSuspension.meridian ReducedSuspension.meridian_basepoint a)
  have hs : HomotopyGroup.suspension _ _ m a = HomotopyGroup.pathLoopSpaceMulEquiv m
      (HomotopyGroup.map ReducedSuspension.meridian ReducedSuspension.meridian_basepoint a) := by
    induction a using Quotient.inductionOn with
    | h p =>
      rw [HomotopyGroup.suspension_mk, HomotopyGroup.map_mk,
        HomotopyGroup.pathLoopSpaceMulEquiv_mk_eq_genLoopLoopHomeomorph]
      refine congrArg _ (GenLoop.ext _ _ fun t ↦ ?_)
      rw [GenLoop.suspension_apply, GenLoop.genLoopLoopHomeomorph_apply, GenLoop.map_apply,
        ReducedSuspension.meridian_apply]
      rfl
  rw [sphereSuspensionHom_eq_mapHom_comp_suspension]
  refine Eq.trans ?_ (key.symm.trans (congrArg _ ?_))
  · rw [MonoidHom.comp_apply, HomotopyGroup.coe_mapHom, hs]
  · exact congrFun (HomotopyGroup.map_comp_map _ _ _ _) a

/-- $`\pi_k(S^n) = 0` for $`k < n`, at every base point (TauCeti's statement, for the spheres of the
atlas). -/
lemma subsingleton_spherePi {n k : ℕ} (hk : k < n) (x : Sphere n) :
    Subsingleton (π_ k (Sphere n) x) :=
  subsingleton_homotopyGroup_sphere_of_lt (n := n) (by simp) (by simpa using hk) x

/-- $`\pi_n(S^n)` is generated by the class $`\iota_n` of the tautological loop, for $`n \geq 2`:
the Hurewicz map $`\pi_n(S^n) \to H_n(S^n)` is an isomorphism, and the image of $`\iota_n` generates
$`H_n(S^n)` (both TauCeti). -/
theorem exists_zpow_sphereGenLoopClass (n : ℕ) (a : SpherePi (n + 2) (n + 2)) :
    ∃ k : ℤ, sphereGenLoopClass (n + 2) ^ k = a := by
  let e := HomotopyGroup.hurewiczAddEquiv (n := n) (x := Sphere.pt (n + 2))
    fun k hk ↦ subsingleton_spherePi hk _
  obtain ⟨k, hk⟩ := exists_zsmul_hurewicz_sphereGenLoop (n + 1) (e (Additive.ofMul a))
  refine ⟨k, Additive.ofMul.injective (e.injective ?_)⟩
  rw [ofMul_zpow, map_zsmul, ← hk, sphereGenLoopClass_def]
  exact congrArg (k • ·) (HomotopyGroup.hurewiczAddEquiv_ofMul_mk _ _)

/-- The suspension $`\pi_n(S^n) \to \pi_{n+1}(S^{n+1})` is onto for $`n \geq 1`: it sends $`\iota_n`
to $`\iota_{n+1}`, which generates (`exists_zpow_sphereGenLoopClass`). -/
theorem surjective_sphereSuspensionHom_top (n : ℕ) :
    Function.Surjective (sphereSuspensionHom (n + 1) n) := fun b ↦ by
  obtain ⟨k, rfl⟩ := exists_zpow_sphereGenLoopClass n b
  exact ⟨sphereGenLoopClass (n + 1) ^ k, by rw [map_zpow, sphereSuspensionHom_sphereGenLoopClass]⟩

/-- The dimension of the Euclidean space around $`S^{n+1}` is $`n + 2`, in the form in which
TauCeti's statements on the loop space of a sphere ask for it. -/
lemma finrank_sphere (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1 + 1))) = (n + 1) + 1 := by simp

/-- $`\Omega S^n` is path-connected for $`n \geq 2`, because $`\pi_1(S^n) = 0`. -/
instance pathConnectedSpace_loopSphere (m : ℕ) : PathConnectedSpace (LoopSphere (m + 1)) :=
  (pathConnectedSpace_loopSpace_iff_subsingleton_pi1 _).2 (subsingleton_spherePi (by omega) _)

/-- $`\Omega S^n` is simply connected for $`n \geq 3`, because $`\pi_2(S^n) = 0`. -/
instance simplyConnectedSpace_loopSphere (m : ℕ) : SimplyConnectedSpace (LoopSphere (m + 2)) := by
  have : Subsingleton (π_ 1 (LoopSphere (m + 2)) (Path.refl _)) :=
    (subsingleton_homotopyGroup_loopSpace_iff _ 1).2 (subsingleton_spherePi (by omega) _)
  have := HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.1 this
  exact simplyConnectedSpace_of_subsingleton_fundamentalGroup (Path.refl (Sphere.pt (m + 2 + 1)))

/-- $`\sigma \colon S^n \to \Omega S^{n+1}` is $`n`-connected, for $`n = m + 2 \geq 2`.

Proof: for $`k < n` both $`\pi_k(S^n)` and $`\pi_k(\Omega S^{n+1}) \cong \pi_{k+1}(S^{n+1})` vanish.
On $`\pi_n` the map is the suspension $`\pi_n(S^n) \to \pi_{n+1}(S^{n+1})`
(`sphereSuspensionHom_eq`), which is onto (`surjective_sphereSuspensionHom_top`). -/
theorem isNConnected_suspensionLoop_base (m : ℕ) :
    (suspensionLoop (m + 2)).IsNConnected (m + 2) := by
  refine ⟨fun y ↦ ⟨Sphere.pt _, PathConnectedSpace.joined _ _⟩, fun k hk x ↦ ?_, fun k hk x ↦ ?_⟩
  · have := subsingleton_spherePi hk x
    exact Function.injective_of_subsingleton _
  · have : PathConnectedSpace (Sphere (m + 2)) :=
      (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (Sphere.pt (m + 2))).2
        (subsingleton_spherePi (k := 0) (by omega) _)
    refine (ContinuousMap.surjective_map_iff_of_path _
      (PathConnectedSpace.somePath (Sphere.pt (m + 2)) x)).1 ?_
    suffices h : Function.Surjective (HomotopyGroup.map (N := Fin k) (suspensionLoop (m + 2))
        (suspensionLoop_pt (m + 2))) by
      have aux : ∀ y (hy : suspensionLoop (m + 2) (Sphere.pt (m + 2)) = y),
          Function.Surjective (HomotopyGroup.map (N := Fin k) (suspensionLoop (m + 2)) hy) →
          Function.Surjective (HomotopyGroup.map (N := Fin k) (suspensionLoop (m + 2))
            (rfl : _ = suspensionLoop (m + 2) (Sphere.pt (m + 2)))) := by
        rintro _ rfl h; exact h
      exact aux _ _ h
    rcases hk.lt_or_eq with hk | rfl
    · have : Subsingleton (π_ k (LoopSphere (m + 2)) (Path.refl _)) :=
        (subsingleton_homotopyGroup_loopSpace_iff _ k).2 (subsingleton_spherePi (by omega) _)
      exact fun b ↦ ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩
    · intro b
      obtain ⟨a, ha⟩ := surjective_sphereSuspensionHom_top (m + 1)
        (HomotopyGroup.pathLoopSpaceMulEquiv (m + 1) b)
      exact ⟨a, (HomotopyGroup.pathLoopSpaceMulEquiv (m + 1)).injective
        ((sphereSuspensionHom_eq _ _ a).symm.trans ha)⟩

/-- An epimorphism between modules isomorphic to $`\mathbb{Z}` is a monomorphism: a surjective
endomorphism of a finitely generated module is injective. -/
lemma mono_of_epi_int {M N : ModuleCat.{0} ℤ} (e : M ≅ ModuleCat.of ℤ ℤ) (e' : N ≅ ModuleCat.of ℤ ℤ)
    (f : M ⟶ N) [Epi f] : Mono f := by
  have h : Mono (e.inv ≫ f ≫ e'.hom) := by
    rw [ModuleCat.mono_iff_injective]
    exact OrzechProperty.injective_of_surjective_endomorphism (e.inv ≫ f ≫ e'.hom).hom
      ((ModuleCat.epi_iff_surjective _).1 inferInstance)
  have : f = e.hom ≫ (e.inv ≫ f ≫ e'.hom) ≫ e'.inv := by simp
  rw [this]
  infer_instance

/-- $`\sigma` is injective on $`H_n(-; \mathbb{Z})`, for $`n = m + 2 \geq 2`: it is $`n`-connected
(`isNConnected_suspensionLoop_base`), hence onto on $`H_n`, and both $`H_n(S^n)` and
$`H_n(\Omega S^{n+1})` are isomorphic to $`\mathbb{Z}` (TauCeti), so `mono_of_epi_int` applies. -/
theorem mono_homology_suspensionLoop (m : ℕ) :
    Mono ((H ℤ (m + 2)).map (TopCat.ofHom (suspensionLoop (m + 2)))) := by
  have := (isNConnected_suspensionLoop_base m).epi_singularHomologyMap ℤ le_rfl
  have e' := singularHomologyLoopSpaceSphereIso (finrank_sphere (m + 2)) (by omega)
    (Sphere.pt (m + 2 + 1)) ℤ 1
  rw [show 1 * (m + 2 + 1 - 1) = m + 2 by omega] at e'
  exact mono_of_epi_int ((ContinuousMap.HomotopyEquiv.refl _).singularHomologySphereIso
    (ModuleCat.of ℤ ℤ) (by simp) (by omega)) e' _

/-- *$`\sigma \colon S^n \to \Omega S^{n+1}` is $`(2n - 1)`-connected*, for $`n = m + 2 \geq 2`:
it is $`(n + j)`-connected for every $`j \leq n - 1`.

Proof: by induction on $`j`, from `isNConnected_suspensionLoop_base` with the step
`isNConnected_succ`. The step asks that $`\sigma` is injective on $`H_{n+j}` and onto on
$`H_{n+j+1}`. For $`j = 0` the first is `mono_homology_suspensionLoop`; for $`j > 0` the group
$`H_{n+j}(S^n)` is zero. The second holds because $`H_q(\Omega S^{n+1}) = 0` unless $`n` divides
$`q` (TauCeti), and $`n < n + j + 1 < 2n`. -/
theorem isNConnected_suspensionLoop (m : ℕ) : ∀ j ≤ m + 1,
    (suspensionLoop (m + 2)).IsNConnected (m + j + 2)
  | 0, _ => isNConnected_suspensionLoop_base m
  | j + 1, hj => by
    refine isNConnected_succ (m := m + j) (isNConnected_suspensionLoop m j (by omega)) ?_ ?_
    · rcases eq_or_ne j 0 with rfl | hj0
      · exact mono_homology_suspensionLoop m
      · have h0 : IsZero ((H ℤ (m + j + 2)).obj (TopCat.of (Sphere (m + 2)))) :=
          (ContinuousMap.HomotopyEquiv.refl _).isZero_singularHomology_of_sphere_of_ne
            (ModuleCat.of ℤ ℤ) (n := m + 2) (by simp) (by omega) (by omega)
        exact ⟨fun _ _ _ ↦ h0.eq_of_tgt _ _⟩
    · have h0 : IsZero ((H ℤ (m + j + 3)).obj (TopCat.of (LoopSphere (m + 2)))) := by
        refine isZero_singularHomology_loopSpace_sphere (finrank_sphere (m + 2)) (by omega)
          (Sphere.pt (m + 2 + 1)) ℤ ?_
        rintro ⟨c, hc⟩
        rw [show m + 2 + 1 - 1 = m + 2 by omega] at hc
        have h1 : 1 < c := by by_contra h; interval_cases c <;> omega
        nlinarith
      exact ⟨fun _ _ _ ↦ h0.eq_of_src _ _⟩

/-! ## Freudenthal's theorem -/

/-- *Freudenthal's suspension theorem*: the suspension
$`E \colon \pi_{k+1}(S^n) \to \pi_{k+2}(S^{n+1})` is bijective for $`k + 1 < 2n - 1` and
$`n \geq 2`.

Proof: $`E` is induced by $`\sigma \colon S^n \to \Omega S^{n+1}` (`sphereSuspensionHom_eq`), and
$`\sigma` is $`(2n - 1)`-connected (`isNConnected_suspensionLoop`). -/
theorem bijective_sphereSuspensionHom {n k : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : k + 2 < 2 * n) :
    Function.Bijective (sphereSuspensionHom n k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := isNConnected_suspensionLoop m (m + 1) le_rfl
  have aux : ∀ y (hy : suspensionLoop (m + 2) (Sphere.pt (m + 2)) = y),
      Function.Bijective (HomotopyGroup.map (N := Fin (k + 1)) (suspensionLoop (m + 2)) hy) := by
    rintro _ rfl
    exact ⟨h.injective _ (by omega) _, h.surjective _ (by omega) _⟩
  rw [show ⇑(sphereSuspensionHom (m + 2) k) = _ from funext (sphereSuspensionHom_eq (m + 2) k)]
  exact (HomotopyGroup.pathLoopSpaceMulEquiv k).bijective.comp (aux _ (suspensionLoop_pt _))

/-- *Freudenthal's suspension theorem, the edge*: the suspension
$`E \colon \pi_{k+1}(S^n) \to \pi_{k+2}(S^{n+1})` is onto for $`k + 1 \leq 2n - 1` and $`n \geq 1`.

Proof: for $`n \geq 2` as in `bijective_sphereSuspensionHom`, a $`(2n - 1)`-connected map being onto
on $`\pi_{2n-1}`. For $`n = 1` it is the case $`\pi_1(S^1) \to \pi_2(S^2)` of
`surjective_sphereSuspensionHom_top`. -/
theorem surjective_sphereSuspensionHom {n k : ℕ} [NeZero n] (hk : k + 2 ≤ 2 * n) :
    Function.Surjective (sphereSuspensionHom n k) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have := NeZero.ne n
    obtain rfl : n = 1 := by omega
    obtain rfl : k = 0 := by omega
    exact surjective_sphereSuspensionHom_top 0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := isNConnected_suspensionLoop m (m + 1) le_rfl
  have aux : ∀ y (hy : suspensionLoop (m + 2) (Sphere.pt (m + 2)) = y),
      Function.Surjective (HomotopyGroup.map (N := Fin (k + 1)) (suspensionLoop (m + 2)) hy) := by
    rintro _ rfl
    exact h.surjective _ (by omega) _
  rw [show ⇑(sphereSuspensionHom (m + 2) k) = _ from funext (sphereSuspensionHom_eq (m + 2) k)]
  exact (HomotopyGroup.pathLoopSpaceMulEquiv k).surjective.comp (aux _ (suspensionLoop_pt _))

/-! ## The stabilization -/

/-- *The stabilization $`\pi_{k+j+2}(S^{j+2}) \to \pi^s_k` is bijective for $`k \leq j`.*

Proof: the stable stem is the colimit of the sequence of the suspensions
$`\pi_{k+i+2}(S^{i+2}) \to \pi_{k+i+3}(S^{i+3})`, which are bijective for $`i \geq j` by
Freudenthal's theorem (`bijective_sphereSuspensionHom`); the map from a term to the colimit of a
sequence that is bijective from that term on is bijective
(`CategoryTheory.Functor.bijective_ι_ofSequence`). -/
theorem bijective_stableStemι {k j : ℕ} (h : k ≤ j) : Function.Bijective (stableStemι k j) :=
  Functor.bijective_ι_ofSequence _ (isColimitStableStemCocone k) fun i hi ↦
    (ConcreteCategory.isIso_iff_bijective _).1 ((ConcreteCategory.isIso_iff_bijective
      (AddCommGrpCat.ofHom (sphereSuspensionHom (i + 2) (k + i + 1)).toAdditive)).2
        (bijective_sphereSuspensionHom (by omega) (by omega)))

/-- `πₖ₊ⱼ₊₂(Sʲ⁺²) → πˢₖ` is onto for `k ≤ j + 1`. -/
theorem surjective_stableStemι {k j : ℕ} (h : k ≤ j + 1) :
    Function.Surjective (stableStemι k j) := fun b ↦ by
  obtain ⟨c, rfl⟩ := (bijective_stableStemι h).surjective b
  obtain ⟨a, ha⟩ := surjective_sphereSuspensionHom (n := j + 2) (k := k + j + 1) (by omega)
    (Additive.toMul c)
  exact ⟨Additive.ofMul a, (stableStem.ι_sphereSuspensionHom k j a).symm.trans
    (congrArg (stableStemι k (j + 1)) (congrArg Additive.ofMul ha))⟩

/-- *The cast of `πᵢ(Sⁿ)` along an equality of degrees is the general one.* The homomorphism
`SpherePi.castHom`, which the stabilization maps of the atlas are written with, is
`HomotopyGroup.castEquiv` on elements. -/
theorem spherePiCastHom_apply {n i i' : ℕ} [NeZero i] [NeZero i'] (h : i = i')
    (a : Additive (SpherePi n i)) :
    SpherePi.castHom (n := n) h a = Additive.ofMul (HomotopyGroup.castEquiv h a.toMul) := by
  subst h
  rw [HomotopyGroup.castEquiv_rfl]
  rfl

/-- The cast of `πᵢ(Sⁿ)` along an equality of degrees is bijective. -/
lemma bijective_spherePiCastHom {n i i' : ℕ} [NeZero i] [NeZero i'] (h : i = i') :
    Function.Bijective (SpherePi.castHom (n := n) h) := by
  rw [show ⇑(SpherePi.castHom (n := n) h) =
    Additive.ofMul ∘ HomotopyGroup.castEquiv h ∘ Additive.toMul from
      funext (spherePiCastHom_apply h)]
  exact Additive.ofMul.bijective.comp ((HomotopyGroup.castEquiv h).bijective.comp
    Additive.toMul.bijective)

/-- The cast of a stable stem along an equality of stems is bijective. -/
lemma bijective_stableStemCastHom {k k' : ℤ} (h : k = k') :
    Function.Bijective (StableStem.castHom h) := by
  subst h; exact Function.bijective_id

/-- *Freudenthal's theorem for the stabilization*: `πᵢ(Sⁿ) → πˢᵢ₋ₙ` is bijective for
`i < 2n - 1`. -/
theorem bijective_stabClassical {n i : ℕ} [NeZero i] {k : ℤ} (hk : k = (i : ℤ) - n)
    (h : i + 1 < 2 * n) : Function.Bijective (stabClassical n i k) := by
  have hi := NeZero.ne i
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  rcases Nat.lt_or_ge i (j + 2) with hij | hij
  · have h1 := subsingleton_spherePi hij (Sphere.pt (j + 2))
    have h2 := stableStem_subsingleton_of_neg (k := k) (by omega)
    exact ⟨fun _ _ _ ↦ h1.elim _ _, fun b ↦ ⟨0, h2.elim _ _⟩⟩
  · rw [stabClassical, dite_eq_left ⟨hij, hk⟩]
    exact (bijective_stableStemCastHom _).comp
      ((bijective_stableStemι (by omega)).comp (bijective_spherePiCastHom _))

/-- *Freudenthal's theorem for the stabilization, the edge*: `πᵢ(Sⁿ) → πˢᵢ₋ₙ` is onto for
`i = 2n - 1`. -/
theorem surjective_stabClassical {n i : ℕ} [NeZero i] {k : ℤ} (hk : k = (i : ℤ) - n)
    (h : i + 1 = 2 * n) : Function.Surjective (stabClassical n i k) := by
  have hi := NeZero.ne i
  match n, h, hk with
  | 1, h, hk =>
    obtain rfl : i = 1 := by omega
    rw [stabClassical, dite_eq_left (by simpa using hk)]
    exact (bijective_stableStemCastHom _).surjective.comp
      ((surjective_stableStemι (by omega)).comp
        ((surjective_sphereSuspensionHom (n := 1) (k := 0) (by omega)).comp
          (bijective_spherePiCastHom (i' := 0 + 1) rfl).surjective))
  | j + 2, h, hk =>
    rw [stabClassical, dite_eq_left ⟨by omega, hk⟩]
    exact (bijective_stableStemCastHom _).surjective.comp
      ((surjective_stableStemι (by omega)).comp (bijective_spherePiCastHom _).surjective)

end AtlasOfSpheres.Freudenthal
