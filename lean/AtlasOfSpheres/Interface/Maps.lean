import AtlasOfSpheres.Theory.Realization.CompletedRealization
import AtlasOfSpheres.Interface.Groups
import AtlasOfSpheres.Interface.Equivariant
import AtlasOfSpheres.Interface.EquivariantGroups
import AtlasOfSpheres.Interface.Motivic
import AtlasOfSpheres.Interface.MotivicGroups
import AtlasOfSpheres.Interface.Spectra
import AtlasOfSpheres.Theory.Realization.RealizationMaps
import AtlasOfSpheres.Theory.Realization.ComplexRealizationSet
import AtlasOfSpheres.Theory.Realization.StableRealization
import AtlasOfSpheres.Theory.Realization.StableC2Realization
import AtlasOfSpheres.Theory.Realization.CompactRetraction
import AtlasOfSpheres.Theory.Groups.JStableHom
import AtlasOfSpheres.Theory.Realization.SpinRetraction
import AtlasOfSpheres.Theory.Realization.G2Retraction

/-!
# The maps between the atlases

The realization maps from the motivic atlases to the classical and the `C₂`-equivariant ones, under
the names the generated statements use. The other maps (stabilization, fixed points, completion, the
maps of the groups) are defined with the notions of their atlases.

The maps of the spheres and of the stems read a class on the cube and in the sphere by the same
identifications; `AtlasOfSpheres/Theory/Realization/RealizationMaps.lean` has the list. With them realization
commutes with the two suspensions without a sign when the new coordinates of the cube and of the
sphere are placed last (`sphereVal_circleSuspension`, `sphereVal_gmSuspension`), which is the order
of the stable maps along their sequence. The unstable maps order the coordinates in blocks; for
this order the compatibility with the suspensions is not proved. The identifications are choices,
so an agreement with a map of the literature may hold only up to a sign that depends on the
degrees.

The maps out of the split groups (`motivicComplexSL`, `motivicComplexSp`, `motivicComplexSpin`,
`motivicComplexG2`) go to the compact groups: a section over a scheme has a value in `G(ℂ)` at each
complex point, and this value goes to the compact group by the polar decomposition of matrices.
Classes are read on the cube as for the spheres. That `G(ℂ)` has the homotopy type of the compact
group is not used and, except for `SLₙ`, not proved. The target of
the map of `Spinₙ` is `πₐ(SO(n))`, which is `πₐ(Spin(n))` for `a ≥ 2` only. For `Spinₙ` and `G₂` the
map depends on coordinates over `ℂ`: for `Spinₙ` some in which the form is the sum of the squares,
for `G₂` some in which the division octonions are the real vectors. How another choice changes the
map is not proved. That the maps of `SL₂` and `S^{3,2}` agree is not proved.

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

/-- `motivicComplex` on the sheaves of groups, for `a ≥ b + 1`: `complexUnstableGrp`
(`AtlasOfSpheres/Theory/Realization/GroupRealization.lean`), from the same homomorphism on the
presheaf of homotopy groups. -/
noncomputable def motivicComplexGrp (p q a b : ℕ) (hq : q ≤ p) (hb : b + 1 ≤ a) [NeZero a] :
    (UnstablePiGrp ℂ (MotSphere ℂ p q) a b).sections →+ Additive (SpherePi p a) :=
  complexUnstableGrp p q a b hq hb

/-- *Complex realization* `π_{a,b}(SLₙ)(ℂ) → πₐ(SU(n))`, the atlas map `complex_msl`, for
`a ≥ b + 2` (the abelian level). A matrix goes to its unitary factor in the polar decomposition
(`slTarget`, `AtlasOfSpheres/Theory/Realization/CompactRetraction.lean`). -/
noncomputable def motivicComplexSL (n a b : ℕ) (hb : b + 2 ≤ a) [NeZero a] :
    (UnstablePi ℂ (MotSL ℂ n) a b).sections →+ Additive (SUPi n a) :=
  (slTarget n).realizationAb a b hb

/-- `motivicComplexSL` on the sheaves of groups, for `a ≥ b + 1`. -/
noncomputable def motivicComplexSLGrp (n a b : ℕ) (hb : b + 1 ≤ a) [NeZero a] :
    (UnstablePiGrp ℂ (MotSL ℂ n) a b).sections →+ Additive (SUPi n a) :=
  (slTarget n).realization a b hb

/-- *Complex realization* `π_{a,b}(Sp_n)(ℂ) → πₐ(Sp(n/2))`, the atlas map `complex_msp`, for
`a ≥ b + 2` (the abelian level). The matrices have the even size `n`. A matrix goes to
its unitary factor in the polar decomposition, read as a matrix of quaternions (`spTarget`,
`AtlasOfSpheres/Theory/Realization/CompactRetraction.lean`). -/
noncomputable def motivicComplexSp (n a b : ℕ) (hb : b + 2 ≤ a) [NeZero a] :
    (UnstablePi ℂ (MotSp ℂ n) a b).sections →+ Additive (CompactSpPi (n / 2) a) :=
  (spTarget (n / 2)).realizationAb a b hb

/-- `motivicComplexSp` on the sheaves of groups, for `a ≥ b + 1`. -/
noncomputable def motivicComplexSpGrp (n a b : ℕ) (hb : b + 1 ≤ a) [NeZero a] :
    (UnstablePiGrp ℂ (MotSp ℂ n) a b).sections →+ Additive (CompactSpPi (n / 2) a) :=
  (spTarget (n / 2)).realization a b hb

/-- *Complex realization* `π_{a,b}(Spinₙ)(ℂ) → πₐ(SO(n))`, the atlas map `complex_mspin`, for
`a ≥ b + 2` (the abelian level). An element acts on the quadratic space by a complex
orthogonal matrix, whose unitary factor is real (`spinTarget`,
`AtlasOfSpheres/Theory/Realization/SpinRetraction.lean`). For `a ≥ 2` the target is `πₐ(Spin(n))`,
as `Spin(n) → SO(n)` is a covering. -/
noncomputable def motivicComplexSpin (n a b : ℕ) (hb : b + 2 ≤ a) [NeZero a] :
    (UnstablePi ℂ (MotSpin ℂ n) a b).sections →+ Additive (SOPi n a) :=
  (spinTarget n).realizationAb a b hb

/-- `motivicComplexSpin` on the sheaves of groups, for `a ≥ b + 1`. For `a = 1` the target
`π₁(SO(n))` is not `π₁(Spin(n))`; the atlas states nothing there. -/
noncomputable def motivicComplexSpinGrp (n a b : ℕ) (hb : b + 1 ≤ a) [NeZero a] :
    (UnstablePiGrp ℂ (MotSpin ℂ n) a b).sections →+ Additive (SOPi n a) :=
  (spinTarget n).realization a b hb

/-- *Complex realization* `π_{a,b}(G₂)(ℂ) → πₐ(G₂)`, the atlas map `complex_mexc`, for
`a ≥ b + 2` (the abelian level). An automorphism of the split octonions over `ℂ` has
a unitary factor, which is an automorphism of the division octonions (`g2Target`,
`AtlasOfSpheres/Theory/Realization/G2Retraction.lean`). -/
noncomputable def motivicComplexG2 (a b : ℕ) (hb : b + 2 ≤ a) [NeZero a] :
    (UnstablePi ℂ (MotG2 ℂ) a b).sections →+ Additive (G2Pi a) :=
  g2Target.realizationAb a b hb

/-- `motivicComplexG2` on the sheaves of groups, for `a ≥ b + 1`. -/
noncomputable def motivicComplexG2Grp (a b : ℕ) (hb : b + 1 ≤ a) [NeZero a] :
    (UnstablePiGrp ℂ (MotG2 ℂ) a b).sections →+ Additive (G2Pi a) :=
  g2Target.realization a b hb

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
