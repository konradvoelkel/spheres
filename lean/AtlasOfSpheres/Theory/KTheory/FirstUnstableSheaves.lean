import AtlasOfSpheres.Theory.KTheory.AsokFaselSheaves
import AtlasOfSpheres.Theory.Motivic.MotivicSpinStable

/-!
# The kernels of the first unstable stabilization maps

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

For groups `H ⊂ G` with `G/H` highly connected, the kernel of `π_{i-1}(H) ⟶ π_{i-1}(G)` is the
cokernel of `π_i(G) ⟶ π_i(G/H)`. Asok–Fasel's `𝐒_n` and `𝐓_n`, and the sheaves that the atlas calls
`𝐃_m` and `𝐃'_m`, are of this kind, and they are defined here as such, over any base, like `𝐓'` in
`AsokFaselSheaves.lean`:

* `asokFaselST S n`, for `SL_{n-1} ⊂ SL_n` and `i = n - 1`. Asok and Fasel (arXiv:1204.4538v3)
  define `𝐒_n` as the cokernel of a map `ψ_n : 𝐊^Q_n ⟶ 𝐊^M_n` (Definition 3.6) and, for odd `n`,
  `𝐓_n` as the fibre product of `𝐈^n` and `𝐒_n` over `𝐊^M_n/2` (p. 20). For even `n` the sheaf here
  is `𝐒_n`, because the image of `π_{n-1}(SL_n)` in `𝐊^{MW}_n` contains the multiples of `η`
  (Lemma 3.5); for odd `n` it is `𝐓_n` (Lemma 3.13, and Theorem 3.14 with its proof).
* `spinCokernel S n i`, for `Spin_n ⊂ Spin_{n+2}`.

These two identifications with K-theory sheaves are not used and not formalized.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry Matrix

noncomputable section

namespace AtlasOfSpheres

universe u

/-- The cokernel of `π_{n+1}(G) ⟶ π_{n+1}(G/H)`. -/
def cosetCokernel (S : Scheme.{u}) {G : CommRingCat.{u} ⥤ GrpCat.{u}} (H : SubgroupFunctor G)
    (n : ℕ) : AbSheafOn S :=
  cokernel (motivicPiAbMap ((ringSpace S).map (grpToCoset H)) n 0)

/-- `𝐓'_{2n+2}` is a cokernel of this kind. -/
theorem asokFaselTprime_eq (S : Scheme.{u}) (n : ℕ) :
    asokFaselTprime S n = cosetCokernel S (spInSp (Fin n)) (2 * n) := rfl

/-- For `n ≥ 3`, the cokernel of `π_{n-1}(SL_n) ⟶ π_{n-1}(SL_n/SL_{n-1})`: *Asok–Fasel's sheaf
`𝐒_n`* for even `n`, and *their sheaf `𝐓_n`* for odd `n`. -/
def asokFaselST (S : Scheme.{u}) (n : ℕ) : AbSheafOn S :=
  cosetCokernel S (slInSl (Fin (n - 1))) (n - 2)

/-- The image of a map of group functors, as a subgroup functor. -/
def rangeFunctor {G H : CommRingCat.{u} ⥤ GrpCat.{u}} (f : H ⟶ G) : SubgroupFunctor G where
  obj R := (f.app R).hom.range
  map_mem := by
    rintro R R' φ _ ⟨A, rfl⟩
    exact ⟨(H.map φ).hom A, ConcreteCategory.congr_hom (f.naturality φ) A⟩

/-- `Spin_n ⊂ Spin_{n+2}`, for the split groups. -/
def spinInSpin (n : ℕ) : SubgroupFunctor (spinFunctor.{u} (n + 2)) :=
  rangeFunctor (spinExtend (n := n) (n' := n + 2) ⟨by omega, by omega⟩)

/-- The cokernel of `π_{i+1}(Spin_{n+2}) ⟶ π_{i+1}(Spin_{n+2}/Spin_n)`. -/
def spinCokernel (S : Scheme.{u}) (n i : ℕ) : AbSheafOn S := cosetCokernel S (spinInSpin n) i

end AtlasOfSpheres
