module

public import AtlasOfSpheres.TauCeti
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
import Mathlib.Algebra.Field.ZMod

/-!
# The Adams filtration of an element of a homotopy group

An element of a homotopy group has mod $`p` Adams filtration at least $`s` if it comes from another
space through a composite of $`s` maps, each of which is zero on mod $`p` homology. With this notion
the atlas can state that a class on a low line of the Adams spectral sequence survives, without the
spectral sequence itself, which neither mathlib nor TauCeti has.

## Main definitions

* `IsZeroOnHomology p f`: the map $`f` is zero on $`H_k(-; \mathbb{Z}/p)` for all $`k \geq 1`.
* `PiAdamsFiltrationAtLeast p s a`: the filtration for $`a \in \pi_n(Y, y)`, by induction on $`s`.
* `StableStem.AdamsFiltrationAtLeast p s x`: the filtration for $`x \in \pi^s_k`: some unstable
  representative on some sphere has it.

## Main results

* `StableStem.adamsFiltrationAtLeast_zero_element`: the element $`0` has every filtration, so an
  element that lacks one is not zero.
* `not_piAdamsFiltrationAtLeast_sphereGenLoopClass`: the class of the identity of $`S^{n+1}` does
  not have filtration at least $`1`, for any prime $`p`; so the notion does not hold for every
  element.

## The Kervaire classes

The statement $`\exists x \in \pi^s_{126}`, not of filtration at least $`3` at $`p = 2`, says that
$`h_6^2` survives, that is, that $`\theta_6` exists. The argument is not formalized:

1. _The lines 0 to 2._ On the $`E_2`-page of the sphere at $`2`, line $`0` is in stem $`0`, line
   $`1` is spanned by the $`h_i` in the stems $`2^i - 1`, line $`2` by the $`h_ih_j` in the stems
   $`2^i + 2^j - 2` (Adams). In stem $`126` this leaves $`h_6^2` alone, and nothing on the lines
   below it in stem $`127` could hit it. The group $`\pi^s_{126}` is finite, so $`h_6^2` survives if
   and only if some element has filtration exactly $`2`, equivalently not at least $`3`.
2. _From spaces to spectra._ For a map of spectra it is the same to be zero on
   $`H\mathbb{F}_p`-homology and to be zero after smashing with $`H\mathbb{F}_p`, as modules over
   $`H\mathbb{F}_p` are free. A composite of $`s` such maps lifts to the $`s`-th stage of the Adams
   tower. A factorization through spaces gives one through suspension spectra: only the path
   components of the base points matter, so degree $`0` plays no role.
3. _From spectra to spaces._ The stages of the canonical Adams tower of the sphere are connective
   and of finite type. A lift of $`x` to the $`s`-th stage therefore factors through finite
   subcomplexes $`K_s \to \dots \to K_1 \to S^0` with cells in degrees $`\geq 0`; each can be chosen
   so large that the map $`K_{i+1} \to K_i` is zero on homology, because the image of the finite
   homology of $`K_{i+1}` dies in the colimit. After $`j` suspensions, $`j` large against the
   dimensions of the $`K_i`, these are complexes and maps of spaces, and the composite is a
   representative of $`x` on $`S^j`. This is why the definition asks for _some_ representative.

By Browder's theorem $`\theta_6` exists if and only if there is a closed framed manifold of
dimension $`126` with Kervaire invariant one. That is not part of the statement either.

## Generality

The definitions are for any natural number $`p`, any space and any degree. The atlas uses $`p = 2`
and $`s = 3` in stem $`126`; the classes $`\theta_j` in the stems $`2^{j+1} - 2` would be the next
instances.

## References

The definition by factorization is the standard one: J. F. Adams, _On the structure and applications
of the Steenrod algebra_, Comment. Math. Helv. 32 (1958) (not read for this file, so without a
locator); W. Lin, G. Wang, Z. Xu, _On the last Kervaire invariant problem_, arXiv:2412.10879,
Theorem 1.4, for $`\theta_6`.
-/

@[expose] public section

namespace AtlasOfSpheres

open CategoryTheory AlgebraicTopology TauCeti

/-- The map $`f \colon X \to Y` is zero on $`H_k(-; \mathbb{Z}/p)` for every $`k \geq 1`. Degree
$`0` is left out: a map of nonempty spaces is never zero there. -/
def IsZeroOnHomology (p : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ((singularHomologyFunctor (ModuleCat.{0} (ZMod p)) k).obj
      (ModuleCat.of (ZMod p) (ZMod p))).map (TopCat.ofHom f) = 0

/-- The element $`a \in \pi_n(Y, y)` has mod $`p` *Adams filtration at least $`s`*. Every element
has filtration at least $`0`; $`a` has filtration at least $`s + 1` if $`a = h_*(b)` for a map
$`h \colon (Z, z) \to (Y, y)` that is zero on mod $`p` homology and an element $`b \in \pi_n(Z, z)`
of filtration at least $`s`. On a single sphere this is an unstable notion; the usual one is
`StableStem.AdamsFiltrationAtLeast`. -/
def PiAdamsFiltrationAtLeast (p : ℕ) : (s : ℕ) → {n : ℕ} → {Y : Type} → [TopologicalSpace Y] →
    {y : Y} → HomotopyGroup.Pi n Y y → Prop
  | 0, _, _, _, _, _ => True
  | s + 1, n, Y, _, y, a =>
    ∃ (Z : Type) (_ : TopologicalSpace Z) (z : Z) (b : HomotopyGroup.Pi n Z z) (h : C(Z, Y))
      (hz : h z = y),
      PiAdamsFiltrationAtLeast p s b ∧ IsZeroOnHomology p h ∧ HomotopyGroup.map h hz b = a

/-- The element $`x \in \pi^s_k` has mod $`p` *Adams filtration at least $`s`*: some representative
$`a \in \pi_{k+j+2}(S^{j+2})` of $`x` has it (`PiAdamsFiltrationAtLeast`). For $`k < 0` the group is
zero and every element has every filtration. -/
def StableStem.AdamsFiltrationAtLeast (p s : ℕ) : {k : ℤ} → StableStem k → Prop
  | .ofNat k, x => ∃ (j : ℕ) (a : SpherePi (j + 2) (k + j + 2)),
      stableStem.ι k j (Additive.ofMul a) = x ∧ PiAdamsFiltrationAtLeast p s a
  | .negSucc _, _ => True

/-- A constant map is zero on homology in positive degrees. -/
lemma isZeroOnHomology_const (p : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y : Y) : IsZeroOnHomology p (ContinuousMap.const X y) := by
  intro k hk
  have h : TopCat.ofHom (ContinuousMap.const X y) =
      TopCat.ofHom (ContinuousMap.const X ()) ≫ TopCat.ofHom (ContinuousMap.const Unit y) := rfl
  rw [h, Functor.map_comp]
  have h0 := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (C := ModuleCat.{0} (ZMod p)) k (ModuleCat.of (ZMod p) (ZMod p)) (TopCat.of Unit) (by omega)
  exact (congrArg _ (h0.eq_of_src _ 0)).trans Limits.comp_zero

/-- The identity element of $`\pi_{n+1}(Y, y)` has every Adams filtration. -/
theorem piAdamsFiltrationAtLeast_one (p s : ℕ) {n : ℕ} {Y : Type} [TopologicalSpace Y] {y : Y} :
    PiAdamsFiltrationAtLeast p s (1 : HomotopyGroup.Pi (n + 1) Y y) := by
  induction s generalizing Y with
  | zero => trivial
  | succ s ih =>
    exact ⟨Unit, inferInstance, (), 1, ContinuousMap.const Unit y, rfl, ih,
      isZeroOnHomology_const p y, HomotopyGroup.map_continuousMap_const_apply_eq_one y rfl 1⟩

/-- *The element $`0 \in \pi^s_k` has every Adams filtration.* -/
theorem StableStem.adamsFiltrationAtLeast_zero_element (p s : ℕ) :
    (k : ℤ) → StableStem.AdamsFiltrationAtLeast p s (0 : StableStem k)
  | .ofNat k => ⟨0, 1, map_zero (stableStem.ι k 0).hom, piAdamsFiltrationAtLeast_one p s⟩
  | .negSucc _ => trivial

/-- A stable stem with an element that lacks some Adams filtration is not zero: the statement about
$`\theta_6` implies $`\pi^s_{126} \neq 0`. -/
theorem StableStem.nontrivial_of_not_adamsFiltrationAtLeast {p s : ℕ} {k : ℤ}
    (h : ∃ x : StableStem k, ¬ StableStem.AdamsFiltrationAtLeast p s x) :
    Nontrivial (StableStem k) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, 0, fun h0 ↦ hx (h0 ▸ StableStem.adamsFiltrationAtLeast_zero_element p s k)⟩

/-- An element of filtration at least $`1` has Hurewicz image zero in mod $`p` homology. -/
theorem hurewicz_eq_zero_of_piAdamsFiltrationAtLeast {p s n : ℕ} {Y : Type} [TopologicalSpace Y]
    {y : Y} {a : HomotopyGroup.Pi (n + 1) Y y} (h : PiAdamsFiltrationAtLeast p (s + 1) a) :
    HomotopyGroup.hurewicz (ModuleCat.of (ZMod p) (ZMod p)) n a = 0 := by
  obtain ⟨Z, _, z, b, h, hz, -, h0, rfl⟩ := h
  rw [HomotopyGroup.hurewicz_map, h0 (n + 1) (by omega), Limits.comp_zero]

/-- *The class of the identity of $`S^{n+1}` does not have Adams filtration at least $`1`*, for
every prime $`p` (its Hurewicz image generates $`H_{n+1}(S^{n+1}; \mathbb{Z}/p)`). So the notion is
not true of every element. -/
theorem not_piAdamsFiltrationAtLeast_sphereGenLoopClass (p : ℕ) [Fact p.Prime] (s n : ℕ) :
    ¬ PiAdamsFiltrationAtLeast p (s + 1) (sphereGenLoopClass (n + 1)) := by
  intro h
  have h0 := hurewicz_eq_zero_of_piAdamsFiltrationAtLeast h
  rw [sphereGenLoopClass_def, HomotopyGroup.hurewicz_mk] at h0
  have hinj := ((ConcreteCategory.isIso_iff_bijective
    (GenLoop.hurewicz (ModuleCat.of (ZMod p) (ZMod p)) (sphereGenLoop (n + 1)))).1 inferInstance).1
  exact one_ne_zero (hinj (a₁ := (1 : ZMod p)) (a₂ := 0) (by rw [h0]; rfl))

end AtlasOfSpheres
