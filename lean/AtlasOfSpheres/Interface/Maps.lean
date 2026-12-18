import AtlasOfSpheres.Interface.Groups
import AtlasOfSpheres.Interface.Equivariant
import AtlasOfSpheres.Interface.Motivic
import AtlasOfSpheres.Theory.Realization.RealizationMaps
import AtlasOfSpheres.Theory.Realization.StableRealization
import AtlasOfSpheres.Theory.Realization.StableC2Realization

/-!
# The maps between the atlases

The realization maps from the motivic atlases to the classical and the `C₂`-equivariant ones, under
the names the generated statements use. The other maps (stabilization, fixed points, completion, the
maps of the groups) are defined with the notions of their atlases.

The five maps use one orientation (Konrad's decision of 2026-12-18): a class is read on the cube
and in the sphere by the same identifications in the unstable and in the stable maps, the ones for
which realization commutes with the suspensions without a sign.
`AtlasOfSpheres/Theory/Realization/RealizationMaps.lean` has the list of the identifications, and
`complexStable_ι_zero` (`StableRealization.lean`) the comparison of `motivicComplexStable` with
`motivicComplex` on the first term of the stable sequence.
-/

namespace AtlasOfSpheres

/-- **Complex realization** `π_{a,b}(S^{p,q})(ℂ) → πₐ(Sᵖ)`, the atlas map `complex_unstable`, for
`a ≥ b + 2` (the abelian level) and `q ≤ p`: `complexUnstable`
(`AtlasOfSpheres/Theory/Realization/RealizationMaps.lean`), the map induced on complex points. A
real definition since 2026-12-15, in the orientation of the stable maps since 2026-12-18 (a sign
`(-1)^{i(i+1)/2}`, `i = a - b`, against the map before); that file says what is not formalized. -/
noncomputable def motivicComplex (p q a b : ℕ) (hq : q ≤ p) (hb : b + 2 ≤ a) [NeZero a] :
    (UnstablePi ℂ (MotSphere ℂ p q) a b).sections →+ Additive (SpherePi p a) :=
  complexUnstable p q a b hq hb

/-- **Real realization** `π_{a,b}(S^{p,q})(ℝ) → πᵢ(Sᵐ)` for `m = p - q` and `i = a - b`, the atlas
map `real_unstable`, for `a ≥ b + 2` (the abelian level): `realUnstable`
(`AtlasOfSpheres/Theory/Realization/RealizationMaps.lean`), the map induced on complex points with
complex conjugation, restricted to the fixed points, which are the real points. A real definition
since 2026-12-15, in the orientation of the stable maps since 2026-12-18 (a sign `(-1)^{i(i+1)/2}`
against the map before). -/
noncomputable def motivicReal (p q a b m i : ℕ) (hm : p - q = m) (hi : a - b = i) (hb : b + 2 ≤ a)
    [NeZero i] : (UnstablePi ℝ (MotSphere ℝ p q) a b).sections →+ Additive (SpherePi m i) :=
  realUnstable p q a b m i hm hi hb

/-- `motivicReal` on the sheaves of groups, for `a ≥ b + 1` and `p ≥ q + 1`. -/
noncomputable def motivicRealGrp (p q a b m i : ℕ) (hm : p - q = m) (hi : a - b = i)
    (hb : b + 1 ≤ a) (hq : q + 1 ≤ p) [NeZero i] :
    (UnstablePiGrp ℝ (MotSphere ℝ p q) a b).sections →+ Additive (SpherePi m i) :=
  realUnstableGrp p q a b m i hm hi hb hq

/-- **Stable complex realization** `π_{s,w}(𝟙)(ℂ) → π_s`, the atlas map `complex_stable`:
`complexStable` (`AtlasOfSpheres/Theory/Realization/StableRealization.lean`), on each term of the
colimit the map induced on complex points, which commutes with the suspensions. A real definition
since 2026-12-15; that file says what is not formalized. -/
noncomputable def motivicComplexStable (s w : ℤ) : (StablePi ℂ s w).sections →+ StableStem s :=
  complexStable s w

/-- **Stable `C₂`-equivariant realization** `π_{s,w}(𝟙)(ℝ) → π^{C₂}_{s,w}`, the atlas map
`c2_stable_realization`: `c2StableRealization`
(`AtlasOfSpheres/Theory/Realization/StableC2Realization.lean`), on each term of the colimit the map
induced on complex points with complex conjugation, which commutes with the suspensions. A real
definition since 2026-12-15. -/
noncomputable def motivicC2Stable (s w : ℤ) : (StablePi ℝ s w).sections →+ C2StablePi s w :=
  c2StableRealization s w

end AtlasOfSpheres
