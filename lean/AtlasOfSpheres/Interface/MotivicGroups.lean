import AtlasOfSpheres.Interface.MotivicCohomology
import AtlasOfSpheres.Theory.KTheory.FirstUnstableSheaves
import AtlasOfSpheres.Theory.Motivic.Contraction
import AtlasOfSpheres.Theory.Motivic.MotivicEvaluation
import AtlasOfSpheres.Theory.Motivic.MotivicExceptional
import AtlasOfSpheres.Theory.Motivic.MotivicGroups
import AtlasOfSpheres.Theory.Motivic.MotivicSpin
import AtlasOfSpheres.Theory.Motivic.MotivicSpinStable
import AtlasOfSpheres.Theory.Motivic.MotivicStableGroups
import AtlasOfSpheres.Theory.Motivic.MotivicSuspensionSet
import AtlasOfSpheres.Theory.Motivic.SpinCoincidenceSix
import AtlasOfSpheres.Theory.Motivic.SplitG2Spin
import AtlasOfSpheres.Theory.KTheory.KTheorySheaf
import AtlasOfSpheres.Theory.KTheory.UnitSymbols

/-!
# The notions of the atlases of the split groups

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. The motivic
spaces in which the statements of the atlases `motivic_sl`, `motivic_sp`, `motivic_spin` and
`motivic_exceptional` are written (SPEC §2.13, §2.14). Their homotopy sheaves are those of every
motivic space, `UnstablePiSet`, `UnstablePiGrp` and `UnstablePi` (`Interface/Motivic.lean`).

* `MotSL k n`, `MotSp k n`: the space of `SLₙ`, and of the symplectic group of matrices of size `n`.
* `MotSLStable k`, `MotSpStable k`: the spaces of the stable groups `SL = ⋃ SLₙ` and `Sp = ⋃ Sp₂ₙ`
  (`Theory/Motivic/MotivicStableGroups.lean`), with the maps `stabMotSL` and `stabMotSp` into them.
* `MotSpin k n`: the space of the split `Spinₙ` (`Theory/Motivic/MotivicSpin.lean`), and
  `MotSpinStable k` with the map `stabMotSpin` for the stable group `Spin = ⋃ Spinₙ`
  (`Theory/Motivic/MotivicSpinStable.lean`).
* `motSLInSpin`, `motSpInSpin`, `motG2InSpin`: the maps on homotopy sheaves of the isomorphisms
  `SL₂ ≅ Spin₃`, `SL₄ ≅ Spin₆` and `Sp₄ ≅ Spin₅` (`Theory/Motivic/SpinCoincidences.lean`,
  `SpinCoincidenceSix.lean`) and of `G₂ → Spin₇` (`Theory/Motivic/SplitG2Spin.lean`).
* `MotPunctured k i₀`, `MotQuadric k n`: the targets `𝔸ⁿ ∖ 0` and `{v | q v = 1}` of the evaluation
  maps `evalMotSL`, `evalMotSp` and `evalMotSpin`, and `PiZigzag.onSections`, the bijection of an
  identification of two spaces up to equivalence (`Theory/Motivic/MotivicEvaluation.lean`).
* `MotG2 k`: the space of the split `G₂`.
* `MotF4 k`, `MotE6 k`, `MotE7 k`, `MotE8 k`: the spaces of the other split simply connected
  exceptional groups (`Theory/Motivic/MotivicExceptional.lean`), and `MotExceptional k n` for the
  one of rank `n`, `G₂` included.
* `AbSheaf.contracted F j`: the contraction `F₋ⱼ`; `AsokFaselS`, `AsokFaselT`, `SpinOddCokernel` and
  `SpinEvenCokernel`: the cokernels of `π(G) → π(G/H)` in the first unstable groups;
  `IsUnitCokernelFour`: to be the cokernel of the unit map `𝐊^{MW}_4 ⟶ 𝐆𝐖^4_4`.
* `KQSheaf k n`: Quillen K-theory `𝐊^Q_n`, the stable values of `SLₙ`.
* `KIndSheaf k n`: `𝐊^ind_n`, the cokernel of `𝐊^M_n ⟶ 𝐊^Q_n`, that is `𝐊^Q_n` modulo the symbols.
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AtlasOfSpheres

/-- The pointed motivic space of `SLₙ` over `k`. -/
abbrev MotSL (k : Type u) [CommRing k] (n : ℕ) : MotSpace k :=
  grpSpace (Spec (.of k)) (slFunctor (Fin n))

/-- The pointed motivic space over `k` of the symplectic group of matrices of size `n`, for `n` even
(for `n` odd it is the one of size `n - 1`; the atlas has no such row). -/
abbrev MotSp (k : Type u) [CommRing k] (n : ℕ) : MotSpace k :=
  grpSpace (Spec (.of k)) (spFunctor (Fin (n / 2)))

/-- The pointed motivic space over `k` of the split group `Spinₙ`. -/
abbrev MotSpin (k : Type u) [CommRing k] (n : ℕ) : MotSpace k :=
  grpSpace (Spec (.of k)) (spinFunctor n)

/-- The pointed motivic space over `k` of the split group `G₂`, the automorphisms of the split
octonions. -/
abbrev MotG2 (k : Type u) [CommRing k] : MotSpace k :=
  grpSpace (Spec (.of k)) g2Functor

/-- The pointed motivic space over `k` of the split group `F₄`. -/
abbrev MotF4 (k : Type u) [CommRing k] : MotSpace k :=
  grpSpace (Spec (.of k)) f4Functor

/-- The pointed motivic space over `k` of the split simply connected group `E₆`. -/
abbrev MotE6 (k : Type u) [CommRing k] : MotSpace k :=
  grpSpace (Spec (.of k)) e6Functor

/-- The pointed motivic space over `k` of the split simply connected group `E₇`. -/
abbrev MotE7 (k : Type u) [CommRing k] : MotSpace k :=
  grpSpace (Spec (.of k)) e7Functor

/-- The pointed motivic space over `k` of the split group `E₈`. -/
abbrev MotE8 (k : Type u) [CommRing k] : MotSpace k :=
  grpSpace (Spec (.of k)) e8Functor

/-- The pointed motivic space over `k` of the split simply connected exceptional group of rank `n`,
for `n` one of `2, 4, 6, 7, 8`; for the other `n` a point without meaning. For statements in which
the rank is a variable. -/
abbrev MotExceptional (k : Type u) [CommRing k] (n : ℕ) : MotSpace k :=
  grpSpace (Spec (.of k)) (exceptionalFunctor n)

/-- The Nisnevich sheaf `𝐊^Q_n` of Quillen K-theory over `k`, for all integers `n`: `quillenKSheaf`
(`Theory/KTheory/KTheorySheaf.lean`) for `n ≥ 1`, `ℤ` for `n = 0` and `0` for `n < 0`. The last two
are definitions; on smooth schemes over a field they are the sheaves of `K₀` and of negative
K-theory, which is not formalized. -/
def KQSheaf (k : Type u) [CommRing k] (n : ℤ) : AbSheaf k :=
  if n < 0 then ZeroSheaf k else if n = 0 then ZSheaf k
  else quillenKSheaf (Spec (.of k)) n.toNat

/-- The Nisnevich sheaf `𝐊^ind_n` over `k`, the cokernel of `𝐊^M_n ⟶ 𝐊^Q_n`: for `n ≥ 1` the sheaf
`kIndSheaf` of Quillen K-theory modulo the products of `n` units
(`Theory/KTheory/UnitSymbols.lean`), and `0` for `n ≤ 0`, where the map is an isomorphism. -/
def KIndSheaf (k : Type u) [CommRing k] (n : ℤ) : AbSheaf k :=
  if n ≤ 0 then ZeroSheaf k else kIndSheaf (Spec (.of k)) n.toNat

/-- *`D` can be Asok–Fasel–Williams' or the atlas's `𝐊^low_n`*: `D` is a divisible sheaf, and it is
the cokernel of some map `𝐇^{n-2,n-1} ⟶ 𝐊^ind_n`. The atlas defines `𝐊^low_n` as the quotient of
`𝐊^Q_n` by its pieces of weight `≥ n - 1` in the motivic spectral sequence, over fields of
characteristic `0` that contain an algebraically closed subfield. That spectral sequence is not built
here. What is asked is what it gives: the piece of weight `n` is the image of the products of `n`
units, so `𝐊^ind_n` is left (`KIndSheaf`); the piece of weight `n - 1` is a quotient of
`𝐇^{n-2,n-1}`; and the rest is divisible. None of the three is proved here, and which map it is, and
the further layers `𝐇^{2q-n,q}`, `2 ≤ q ≤ n - 2`, are not said. So this is a property of `D` that
determines it less than the atlas does, and no definition of `𝐊^low_n`. -/
def IsKLow (k : Type u) [CommRing k] (n : ℤ) (D : AbSheaf k) : Prop :=
  (∃ (φ : HSheaf k (n - 2) (n - 1) ⟶ KIndSheaf k n) (π : KIndSheaf k n ⟶ D) (w : φ ≫ π = 0),
    (ShortComplex.mk φ π w).Exact ∧ Epi π) ∧ ∀ ℓ : ℕ, 0 < ℓ → Epi (ℓ • 𝟙 D)

/-- A `𝐊^low_n` is a quotient of `𝐊^ind_n`. -/
lemma IsKLow.exists_epi {k : Type u} [CommRing k] {n : ℤ} {D : AbSheaf k} (h : IsKLow k n D) :
    ∃ π : KIndSheaf k n ⟶ D, Epi π :=
  let ⟨⟨_, π, _, _, hπ⟩, _⟩ := h
  ⟨π, hπ⟩

/-- The `j`-fold contraction `F₋ⱼ` of a sheaf over `k`: `contractionIter`
(`Theory/Motivic/Contraction.lean`). -/
def AbSheaf.contracted {k : Type u} [CommRing k] (F : AbSheaf k) (j : ℕ) : AbSheaf k :=
  (contractionIter _ j).obj F

/-- *Asok–Fasel's sheaf `𝐒_n`*, for even `n ≥ 4`: the cokernel of
`π_{n-1}(SL_n) ⟶ π_{n-1}(SL_n/SL_{n-1})`. The paper defines it by a map from `𝐊^Q_n` to `𝐊^M_n`;
`asokFaselST` (`Theory/KTheory/FirstUnstableSheaves.lean`) says why this is the same. For odd `n`
the value is not `𝐒_n`. -/
def AsokFaselS (k : Type u) [CommRing k] (n : ℤ) : AbSheaf k :=
  asokFaselST (Spec (.of k)) n.toNat

/-- *Asok–Fasel's sheaf `𝐓_n`*, for odd `n ≥ 3`: the same cokernel as for `AsokFaselS`. The paper
defines it as the fibre product of `𝐈^n` and `𝐒_n` over `𝐊^M_n/2`; that this is the same sheaf is
not proved here. For even `n` the value is not `𝐓_n`. -/
def AsokFaselT (k : Type u) [CommRing k] (n : ℤ) : AbSheaf k :=
  asokFaselST (Spec (.of k)) n.toNat

/-- *The atlas's sheaf `𝐃_m`*, for `m ≥ 3`: the cokernel of
`π_{m-1}(Spin_{2m+1}) ⟶ π_{m-1}(Spin_{2m+1}/Spin_{2m-1})`. -/
def SpinOddCokernel (k : Type u) [CommRing k] (m : ℤ) : AbSheaf k :=
  spinCokernel (Spec (.of k)) (2 * m - 1).toNat (m - 2).toNat

/-- *The atlas's sheaf `𝐃'_m`*, for `m ≥ 2`: the cokernel of
`π_m(Spin_{2m+2}) ⟶ π_m(Spin_{2m+2}/Spin_{2m})`. -/
def SpinEvenCokernel (k : Type u) [CommRing k] (m : ℤ) : AbSheaf k :=
  spinCokernel (Spec (.of k)) (2 * m).toNat (m - 1).toNat

/-- *`G` is the cokernel of the unit map `𝐊^{MW}_4 ⟶ 𝐆𝐖^4_4`*, for `k` a perfect field of
characteristic not `2`. The unit map is not constructed. It is pinned down up to a factor that does
not change the cokernel: a homomorphism `𝐊^{MW}_4 ⟶ 𝐆𝐖^4_4` is a multiple of the unit map by an
element of `GW(k)`, since the fourth contraction of `𝐆𝐖^4_4` is `𝐆𝐖`; its contraction
`𝐊^{MW}_3 ⟶ 𝐆𝐖^3_3` is an isomorphism if and only if this element is a unit. For that, the
contraction of the unit map is the unit map in degree `3` up to a unit of `GW(k)`, and that one is
an isomorphism on fields (Asok–Fasel, arXiv:1403.4588v2, Theorem 2), so also on these strictly
`𝔸¹`-invariant sheaves. These facts are not proved here. -/
def IsUnitCokernelFour (k : Type u) [Field k] [PerfectField k] (G : AbSheaf k) : Prop :=
  ∃ u : KMWSm k 4 ⟶ GWSheaf k 4 4,
    CategoryTheory.IsIso ((contraction _).map u) ∧ AbSheaf.Iso G (Limits.cokernel u)

/-- The pointed motivic space over `k` of the stable group `SL`, the union of the `SLₙ`. -/
abbrev MotSLStable (k : Type u) [CommRing k] : MotSpace k :=
  grpSpace (Spec (.of k)) slStableFunctor

/-- The pointed motivic space over `k` of the stable group `Sp`, the union of the `Sp₂ₙ`. -/
abbrev MotSpStable (k : Type u) [CommRing k] : MotSpace k :=
  grpSpace (Spec (.of k)) spStableFunctor

/-- The map `π_{a,b}(X)(k) → π_{a,b}(Y)(k)` of a map of pointed motivic spaces, on the sections over
`Spec k` of the sheaves of sets, for every `a ≥ b`: `motivicPiSetMap`
(`Theory/Motivic/MotivicSuspensionSet.lean`). -/
def motivicMapSet (k : Type u) [CommRing k] {X Y : MotSpace k} (f : X ⟶ Y) (a b : ℕ) (h : b ≤ a) :
    (UnstablePiSet k X a b h).sections → (UnstablePiSet k Y a b h).sections :=
  (motivicPiSetMap f (a - b) b).hom.app (Opposite.op (smBase (Spec (.of k))))

/-- `π_{a,b}(SLₙ)(k) → π_{a,b}(SL)(k)`, induced by the inclusion, for every `a ≥ b`: a function on
the sections of the sheaves of sets. The map of the atlas map `stab_msl`. -/
def stabMotSL (k : Type u) [CommRing k] (n a b : ℕ) (h : b ≤ a) :
    (UnstablePiSet k (MotSL k n) a b h).sections →
      (UnstablePiSet k (MotSLStable k) a b h).sections :=
  motivicMapSet k (slToStable _ n) a b h

/-- `π_{a,b}(Sp_n)(k) → π_{a,b}(Sp)(k)`, induced by the inclusion, for matrices of even size `n` and
every `a ≥ b`: a function on the sections of the sheaves of sets. The map of the atlas map
`stab_msp`. -/
def stabMotSp (k : Type u) [CommRing k] (n a b : ℕ) (h : b ≤ a) :
    (UnstablePiSet k (MotSp k n) a b h).sections →
      (UnstablePiSet k (MotSpStable k) a b h).sections :=
  motivicMapSet k (spToStable _ (n / 2)) a b h

/-- The pointed motivic space over `k` of the stable split group `Spin`, the union of the
`Spin₂ₘ₊₁`. -/
abbrev MotSpinStable (k : Type u) [CommRing k] : MotSpace k :=
  grpSpace (Spec (.of k)) spinStableFunctor

/-- `π_{a,b}(Spinₙ)(k) → π_{a,b}(Spin)(k)`, induced by the inclusion, for every `a ≥ b`: a function
on the sections of the sheaves of sets. The map of the atlas map `stab_mspin`. -/
def stabMotSpin (k : Type u) [CommRing k] (n a b : ℕ) (h : b ≤ a) :
    (UnstablePiSet k (MotSpin k n) a b h).sections →
      (UnstablePiSet k (MotSpinStable k) a b h).sections :=
  motivicMapSet k (spinToStable _ n) a b h

/-! ## The coincidences and `G₂ → Spin₇` -/

/-- An isomorphism of motivic spaces is a bijection on the sections of the homotopy sheaves. -/
lemma bijective_motivicMapSet (k : Type u) [CommRing k] {X Y : MotSpace k} (f : X ⟶ Y) [IsIso f]
    (a b : ℕ) (h : b ≤ a) : Function.Bijective (motivicMapSet k f a b h) := by
  have := (IsPiEquivalence.of_isIso f).set (a - b) b
  exact (isIso_iff_bijective _).1 (inferInstanceAs (IsIso (((sheafToPresheaf _ _).map
    (motivicPiSetMap f (a - b) b)).app (Opposite.op (smBase (Spec (.of k)))))))

/-- `SL₂ ≅ Spin₃` on the pointed motivic spaces. -/
def motSLTwoSpin (k : Type u) [CommRing k] : MotSL k 2 ≅ MotSpin k 3 := grpSpaceIso _ slTwoSpin

/-- `SL₄ ≅ Spin₆` on the pointed motivic spaces. -/
def motSLFourSpin (k : Type u) [CommRing k] : MotSL k 4 ≅ MotSpin k 6 := grpSpaceIso _ slFourSpin

/-- `Sp₄ ≅ Spin₅` on the pointed motivic spaces. -/
def motSpFourSpin (k : Type u) [CommRing k] : MotSp k 4 ≅ MotSpin k 5 := grpSpaceIso _ spFourSpin

/-- The isomorphisms `SL₂ ≅ Spin₃` and `SL₄ ≅ Spin₆`, with the rank `3n/2` of the target. -/
def motSLInSpinMap (k : Type u) [CommRing k] (n : ℕ) (hn : n = 2 ∨ n = 4) :
    MotSL k n ⟶ MotSpin k (3 * n / 2) :=
  if h₂ : n = 2 then
    eqToHom (by rw [h₂]) ≫ (motSLTwoSpin k).hom ≫ eqToHom (by rw [h₂])
  else
    have h₄ : n = 4 := hn.resolve_left h₂
    eqToHom (by rw [h₄]) ≫ (motSLFourSpin k).hom ≫ eqToHom (by rw [h₄])

/-- For `n = 2` it is `SL₂ ≅ Spin₃`. -/
lemma motSLInSpinMap_two (k : Type u) [CommRing k] :
    motSLInSpinMap k 2 (.inl rfl) = (motSLTwoSpin k).hom :=
  (Category.id_comp _).trans (Category.comp_id _)

/-- For `n = 4` it is `SL₄ ≅ Spin₆`. -/
lemma motSLInSpinMap_four (k : Type u) [CommRing k] :
    motSLInSpinMap k 4 (.inr rfl) = (motSLFourSpin k).hom :=
  (Category.id_comp _).trans (Category.comp_id _)

lemma isIso_motSLInSpinMap (k : Type u) [CommRing k] (n : ℕ) (hn : n = 2 ∨ n = 4) :
    IsIso (motSLInSpinMap k n hn) := by
  rcases hn with rfl | rfl
  · rw [motSLInSpinMap_two]; infer_instance
  · rw [motSLInSpinMap_four]; infer_instance

/-- `π_{a,b}(SLₙ)(k) → π_{a,b}(Spin_{3n/2})(k)` for `n = 2` and `n = 4`, induced by the
isomorphisms `SL₂ ≅ Spin₃` and `SL₄ ≅ Spin₆`, for every `a ≥ b`. The map of the atlas map
`msl_in_mspin`. -/
def motSLInSpin (k : Type u) [CommRing k] (n a b : ℕ) (hn : n = 2 ∨ n = 4)
    (h : b ≤ a) : (UnstablePiSet k (MotSL k n) a b h).sections →
      (UnstablePiSet k (MotSpin k (3 * n / 2)) a b h).sections :=
  motivicMapSet k (motSLInSpinMap k n hn) a b h

/-- `SL₂ ≅ Spin₃` and `SL₄ ≅ Spin₆` are isomorphisms on all homotopy sheaves, not only on the
sections over `Spec k`. -/
theorem isPiEquivalence_motSLInSpinMap (k : Type u) [CommRing k] (n : ℕ) (hn : n = 2 ∨ n = 4) :
    IsPiEquivalence (motSLInSpinMap k n hn) := by
  have := isIso_motSLInSpinMap k n hn
  exact .of_isIso _

/-- `SL₂ ≅ Spin₃` and `SL₄ ≅ Spin₆` are bijective on the sections of every homotopy sheaf. -/
theorem bijective_motSLInSpin (k : Type u) [CommRing k] (n a b : ℕ)
    (hn : n = 2 ∨ n = 4) (h : b ≤ a) : Function.Bijective (motSLInSpin k n a b hn h) := by
  have := isIso_motSLInSpinMap k n hn
  exact bijective_motivicMapSet k _ a b h

/-- `π_{a,b}(Sp₄)(k) → π_{a,b}(Spin₅)(k)`, induced by the isomorphism `Sp₄ ≅ Spin₅`, for every
`a ≥ b`. The map of the atlas map `msp_in_mspin`. -/
def motSpInSpin (k : Type u) [CommRing k] (a b : ℕ) (h : b ≤ a) :
    (UnstablePiSet k (MotSp k 4) a b h).sections →
      (UnstablePiSet k (MotSpin k 5) a b h).sections :=
  motivicMapSet k (motSpFourSpin k).hom a b h

/-- `Sp₄ ≅ Spin₅` is an isomorphism on all homotopy sheaves, not only on the sections over
`Spec k`. -/
theorem isPiEquivalence_motSpFourSpin (k : Type u) [CommRing k] :
    IsPiEquivalence (motSpFourSpin k).hom := .of_isIso _

/-- `Sp₄ ≅ Spin₅` is bijective on the sections of every homotopy sheaf. -/
theorem bijective_motSpInSpin (k : Type u) [CommRing k] (a b : ℕ) (h : b ≤ a) :
    Function.Bijective (motSpInSpin k a b h) :=
  bijective_motivicMapSet k _ a b h

/-- `π_{a,b}(G₂)(k) → π_{a,b}(Spin₇)(k)`, induced by the action of `G₂` on the split octonions, for
every `a ≥ b`. The map of the atlas map `mg2_in_mspin`. -/
def motG2InSpin (k : Type u) [CommRing k] (a b : ℕ) (h : b ≤ a) :
    (UnstablePiSet k (MotG2 k) a b h).sections →
      (UnstablePiSet k (MotSpin k 7) a b h).sections :=
  motivicMapSet k (grpSpaceMap _ gTwoSpin) a b h

/-! ## The evaluation maps -/

/-- The pointed motivic space `𝔸ⁿ ∖ 0` over `k`, with coordinates in `ι`, pointed at the basis
vector of `i₀`. -/
abbrev MotPunctured (k : Type u) [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    MotSpace k :=
  puncturedSpace (Spec (.of k)) i₀

/-- The pointed motivic space over `k` of the quadric `{v | q v = 1}` of the split form of
rank `n`. -/
abbrev MotQuadric (k : Type u) [CommRing k] (n : ℕ) (hn : 2 ≤ n) : MotSpace k :=
  quadricSpace n hn (Spec (.of k))

/-- The bijection `π_{a,b}(X)(k) ≃ π_{a,b}(Y)(k)` of an identification of two pointed motivic
spaces up to equivalence. -/
def PiZigzag.onSections {k : Type u} [CommRing k] {X Y : MotSpace k} (e : PiZigzag X Y) (a b : ℕ)
    (h : b ≤ a) : (UnstablePiSet k X a b h).sections ≃ (UnstablePiSet k Y a b h).sections :=
  (((sheafToPresheaf _ _).mapIso (e.piSet (a - b) b)).app
    (Opposite.op (smBase (Spec (.of k))))).toEquiv

/-- The isomorphism of groups `π_{a,b}(X)(k) ≃ π_{a,b}(Y)(k)`, for `a > b`, of an identification of
two pointed motivic spaces up to equivalence. -/
def PiZigzag.onGroups {k : Type u} [CommRing k] {X Y : MotSpace k} (e : PiZigzag X Y) (a b : ℕ)
    (h : b + 1 ≤ a) : (UnstablePiGrp k X a b h).sections ≃+ (UnstablePiGrp k Y a b h).sections :=
  (((sheafToPresheaf _ _).mapIso (e.piGrp (a - b - 1) b)).app
    (Opposite.op (smBase (Spec (.of k))))).addGroupIsoToAddEquiv

/-- The homomorphism `π_{a,b}(X)(k) → π_{a,b}(Y)(k)` of a map of pointed motivic spaces, for
`a > b`, on the sections over `Spec k` of the sheaves of groups. -/
def motivicMapGrp (k : Type u) [CommRing k] {X Y : MotSpace k} (f : X ⟶ Y) (a b : ℕ)
    (h : b + 1 ≤ a) : (UnstablePiGrp k X a b h).sections →+ (UnstablePiGrp k Y a b h).sections :=
  ((motivicPiGrpMap f (a - b - 1) b).hom.app (Opposite.op (smBase (Spec (.of k))))).hom

/-- `π_{a,b}(SLₙ)(k) → π_{a,b}(𝔸ⁿ ∖ 0)(k)`, induced by the first column of a matrix, for every
`a ≥ b`. The map of the atlas map `eval_msl`, before `𝔸ⁿ ∖ 0` is identified with `S^{2n-1,n}`. -/
def evalMotSL (k : Type u) [CommRing k] (n a b : ℕ) (hn : 1 ≤ n) (h : b ≤ a) :
    (UnstablePiSet k (MotSL k n) a b h).sections →
      (UnstablePiSet k (MotPunctured k (⟨0, hn⟩ : Fin n)) a b h).sections :=
  motivicMapSet k (slEval _ n hn) a b h

/-- `π_{a,b}(Sp_n)(k) → π_{a,b}(𝔸ⁿ ∖ 0)(k)`, induced by the first column of a matrix, for matrices
of even size `n` and every `a ≥ b`. The coordinates of `𝔸ⁿ` are in `Fin (n / 2) ⊕ Fin (n / 2)`. The
map of the atlas map `eval_msp`, before `𝔸ⁿ ∖ 0` is identified with `S^{2n-1,n}`. -/
def evalMotSp (k : Type u) [CommRing k] (n a b : ℕ) (hn : 1 ≤ n / 2) (h : b ≤ a) :
    (UnstablePiSet k (MotSp k n) a b h).sections →
      (UnstablePiSet k (MotPunctured k (.inl ⟨0, hn⟩ : Fin (n / 2) ⊕ Fin (n / 2)))
        a b h).sections :=
  motivicMapSet k (spEval _ (n / 2) hn) a b h

/-- *The evaluation `π_{a,b}(Spinₙ)(k) → π_{a,b}(S^{p,q})(k)` has a section*, for an identification
`e` of the quadric `{v | q v = 1}` with `S^{p,q}`: it is onto on the sheaves of sets, and for
`a > b` there is a homomorphism of groups in the other direction whose composite with it is the
identity. The evaluation is `u ↦ u v₀ u⁻¹` (`spinEval`). For the atlas map `eval_mspin`. This is
said for each `(a, b)` by itself and on the sections over `Spec k`; the sources have a section of
the map of spaces. -/
def MotSpinEvalSplits (k : Type u) [CommRing k] (n p q a b : ℕ) (hn : 2 ≤ n) (h : b ≤ a)
    (e : PiZigzag (MotQuadric k n hn) (MotSphere k p q)) : Prop :=
  Function.Surjective (e.onSections a b h ∘ motivicMapSet k (spinEval _ n hn) a b h) ∧
    ∀ h' : b + 1 ≤ a, ∃ g : (UnstablePiGrp k (MotSphere k p q) a b h').sections →+
        (UnstablePiGrp k (MotSpin k n) a b h').sections,
      ((e.onGroups a b h').toAddMonoidHom.comp (motivicMapGrp k (spinEval _ n hn) a b h')).comp g =
        AddMonoidHom.id _

end AtlasOfSpheres
