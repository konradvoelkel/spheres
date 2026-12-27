import AtlasOfSpheres.Interface.Groups
import AtlasOfSpheres.Interface.Equivariant
import AtlasOfSpheres.Interface.EquivariantGroups
import AtlasOfSpheres.Interface.Motivic
import AtlasOfSpheres.Interface.MotivicGroups
import AtlasOfSpheres.Theory.Realization.RealizationMaps
import AtlasOfSpheres.Theory.Realization.ComplexRealizationSet
import AtlasOfSpheres.Theory.Realization.StableRealization
import AtlasOfSpheres.Theory.Realization.StableC2Realization

/-!
# The maps between the atlases

The realization maps from the motivic atlases to the classical and the `C₂`-equivariant ones, under
the names the generated statements use. The other maps (stabilization, fixed points, completion, the
maps of the groups) are defined with the notions of their atlases.

The five maps read a class on the cube and in the sphere by the same identifications;
`AtlasOfSpheres/Theory/Realization/RealizationMaps.lean` has the list. With them realization
commutes with the two suspensions without a sign when the new coordinates of the cube and of the
sphere are placed last (`sphereVal_circleSuspension`, `sphereVal_gmSuspension`), which is the order
of the stable maps along their sequence. The unstable maps order the coordinates in blocks; for
this order the compatibility with the suspensions is not proved. The identifications are choices,
so an agreement with a map of the literature may hold only up to a sign that depends on the
degrees.

On the first term of its sequence `motivicComplexStable` is `complexPiHom`, the map on the
homotopy presheaves from which `motivicComplex` is defined, followed by the stabilization
(`complexStable_ι_zero`, `StableRealization.lean`). No statement compares it with `motivicComplex`
itself.
-/

namespace AtlasOfSpheres

/-- *Complex realization* `π_{a,b}(S^{p,q})(ℂ) → πₐ(Sᵖ)`, the atlas map `complex_unstable`, for
`a ≥ b + 2` (the abelian level) and `q ≤ p`: `complexUnstable`
(`AtlasOfSpheres/Theory/Realization/RealizationMaps.lean`), the map induced on complex points. That
file says by which identifications a class is read on the cube and in the sphere, and what is not
formalized. -/
noncomputable def motivicComplex (p q a b : ℕ) (hq : q ≤ p) (hb : b + 2 ≤ a) [NeZero a] :
    (UnstablePi ℂ (MotSphere ℂ p q) a b).sections →+ Additive (SpherePi p a) :=
  complexUnstable p q a b hq hb

/-- *Complex realization out of the sheaf of sets* `π_{a,b}(S^{p,q})(ℂ) → πₐ(Sᵖ)`, the atlas map
`complex_unstable` for every `a ≥ b` (`q ≤ p`), a function: `complexUnstableSet`
(`AtlasOfSpheres/Theory/Realization/ComplexRealizationSet.lean`). For `a ≥ b + 1` it is
`complexPiHom` on the underlying set of the group; for `a = b` a component of the `b`-fold derived
`𝔾ₘ`-loops goes to the path component of its map on complex points, read on the cube `I^b`. The
identifications are those of `motivicComplex`. A real definition since 2026-12-20. -/
noncomputable def motivicComplexSet (p q a b : ℕ) (hq : q ≤ p) (hb : b ≤ a) [NeZero a] :
    (UnstablePiSet ℂ (MotSphere ℂ p q) a b).sections → Additive (SpherePi p a) :=
  Additive.ofMul ∘ complexUnstableSet p q a b hq hb

/-- *Real realization* `π_{a,b}(S^{p,q})(ℝ) → πᵢ(Sᵐ)` for `m = p - q` and `i = a - b`, the atlas
map `real_unstable`, for `a ≥ b + 2` (the abelian level): `realUnstable`
(`AtlasOfSpheres/Theory/Realization/RealizationMaps.lean`), the map induced on complex points with
complex conjugation, restricted to the fixed points, which are the real points. The
identifications are those of `motivicComplex`. -/
noncomputable def motivicReal (p q a b m i : ℕ) (hm : p - q = m) (hi : a - b = i) (hb : b + 2 ≤ a)
    [NeZero i] : (UnstablePi ℝ (MotSphere ℝ p q) a b).sections →+ Additive (SpherePi m i) :=
  realUnstable p q a b m i hm hi hb

/-- `motivicReal` on the sheaves of groups, for `a ≥ b + 1` and `p ≥ q + 1`. The definition
(`realUnstableGrp`) does not use `p ≥ q + 1`: it is the range in which the atlas states the map. -/
noncomputable def motivicRealGrp (p q a b m i : ℕ) (hm : p - q = m) (hi : a - b = i)
    (hb : b + 1 ≤ a) (_hq : q + 1 ≤ p) [NeZero i] :
    (UnstablePiGrp ℝ (MotSphere ℝ p q) a b).sections →+ Additive (SpherePi m i) :=
  realUnstableGrp p q a b m i hm hi hb

/-- *Stable complex realization* `π_{s,w}(𝟙)(ℂ) → π_s`, the atlas map `complex_stable`:
`complexStable` (`AtlasOfSpheres/Theory/Realization/StableRealization.lean`), on each term of the
colimit the map induced on complex points, which commutes with the suspensions. That file says
what is not formalized. -/
noncomputable def motivicComplexStable (s w : ℤ) : (StablePi ℂ s w).sections →+ StableStem s :=
  complexStable s w

/-- *Stable `C₂`-equivariant realization* `π_{s,w}(𝟙)(ℝ) → π^{C₂}_{s,w}`, the atlas map
`c2_stable_realization`: `c2StableRealization`
(`AtlasOfSpheres/Theory/Realization/StableC2Realization.lean`), on each term of the colimit the map
induced on complex points with complex conjugation, which commutes with the suspensions. -/
noncomputable def motivicC2Stable (s w : ℤ) : (StablePi ℝ s w).sections →+ C2StablePi s w :=
  c2StableRealization s w

end AtlasOfSpheres
