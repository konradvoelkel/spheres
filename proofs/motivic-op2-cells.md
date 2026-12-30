# The cells of OP² = F_4/Spin_9, unsuspended

**Ours, and not refereed.** Written by Claude, 2026-12-29. No source with this statement was found; Voelkel (arXiv 1805.04338v1, Conjecture in the introduction and Example 38) conjectures that OP² is unstably cellular and builds the cells of ΣOP².

**Theorem.** Let k be a field of characteristic 0 and OP² the variety of rank one elements of trace 1 in the split Albert algebra, F_4/Spin_9. Let Q_8 ⊂ OP² be the elements orthogonal to E = diag(1,0,0). Then there is a cofibre sequence Q_8 → OP² → (P¹)^{∧8}, and
**OP² ≃ cofib(α : S^{15,8} → S^{8,4})**
for a class α ∈ π_{15,8}(S^{8,4}) that the sequence determines up to the choice of Z ≃ S^{8,4} and OP²/Z ≃ S^{16,8}. So OP² is unstably cellular. What is known about α is in §7: up to units it is the Hopf map of the split octonions plus a suspension, and that determines π_i(OP²) ≅ π_{i−1}(S^{7,4}) for i ≤ 9 (§8).

**In Lean** (2026-12-30), conditionally: [`Theory/Conditional/OP2Cells.lean`](../lean/AtlasOfSpheres/Theory/Conditional/OP2Cells.lean) derives the theorem, in the form "the cone of a map `S^{15,8} → R Q_8`", from published theorems and four steps of this note (the P¹-stable equivalence of §2, the 2-effectivity of §3, `OP²` A¹-simply connected in §4, and the attaching map of §5, put generally), with no `sorry`. Proved there outright: the equations of §0 and `Z ≅ Q_8` ([`SplitCayleyPlane.lean`](../lean/AtlasOfSpheres/Theory/Motivic/SplitCayleyPlane.lean)), and that every point of `U` over every field is joined to `Z` by lines in `U` ([`SplitCayleyPlaneLines.lean`](../lean/AtlasOfSpheres/Theory/Motivic/SplitCayleyPlaneLines.lean)). The paths there are explicit and also show that `A` lies in `α_2 = α_3 = 0`, so the dimension count of §4 for `A ∩ Λ` is not needed (that intersection is empty). The Lean model of the octonions is Zorn's, and its `L` is `b = 0, w = 0` in each octonion, not the `L` of §0. The argument of §2 holds for every maximal isotropic `L`: on the compact cores `N` is positive definite, so `L` meets them in 0, with complementary dimensions. The cofibre of `U → OP²` is not taken from purity there: two Zariski excisions identify it with that of `A^16 ∖ A^8 → A^16`, whose value `S^{16,8}` is the one linear fact assumed.

## 0. Model

x = (α_i, c_i), with α_i on the diagonal and elements c_i ∈ C opposite, lies in OP² if α_1+α_2+α_3 = 1 and x^# = 0:
α_2α_3 = N(c_1), \overline{c_2c_3} = α_1c_1, and cyclically. C is the split octonion algebra, N its norm. We take C = H ⊕ Hε over ℚ with N(a+bε) = n(a) − n(b), where H are Hamilton's quaternions over ℚ and n their norm.

*α_1 ≠ 0.* Then c_1 = \overline{c_2c_3}/α_1, α_2 = N(c_3)/α_1, α_3 = N(c_2)/α_1, and the other equations follow. With y = (c_2,c_3)/α_1 and q = N(c_2)+N(c_3) (split, rank 16) the trace reads 1/α_1 = 1+q(y). So
W := {α_1 ≠ 0} ≅ A^16 ∖ E, E = {q = −1}.
The same holds for α_2 and α_3, with the other two octonions.

*α_1 = 0.* H := {α_1 = 0} has N(c_2) = N(c_3) = 0 and α_2+α_3 = 1. It is covered by {α_2 ≠ 0} and {α_3 ≠ 0}. In the coordinates y' = (c_3,c_1)/α_2 of {α_2 ≠ 0} one has α_1 = N(c_3)/α_2 = α_2·N(y'_3). So α_1 vanishes simply on H, and H is an irreducible rational divisor: a quadric cone times A^8, opened.

*The two closed sets.* Z := {α_1 = 0, c_2 = c_3 = 0} = {α_2+α_3 = 1, α_2α_3 = N(c_1)} = Q_8 ≃ S^{8,4}. Let L := {(c_2,c_3) ∈ C² : c_i = a_i+a_iε}, a maximal isotropic subspace of q, and A := {α_1 = 1, (c_2,c_3) ∈ L}, a closed A^8 in OP² which lies in W (as y ∈ L). Let U := OP² ∖ A. Then Z ⊂ U.

## 1. The cofibre of U → OP²

By homotopy purity OP²/U ≃ Th(ν_A), and ν_A is trivial on A = A^8. So OP²/U ≃ (P¹)^{∧8} = S^{16,8}. It remains to show that Z → U is an A¹-weak equivalence.

## 2. Z → U is a P¹-stable equivalence

Over ℚ; all varieties and maps are defined over ℚ, and base change gives every field of characteristic 0. Let F be the cofibre of Σ^∞_{P¹}Z_+ → Σ^∞_{P¹}U_+. It is very effective. By Asok–Bachmann–Hopkins, arXiv 2306.04631v3, Proposition 2.3.12 (ℚ has finite virtual 2-cohomological dimension), F lies in SH(ℚ)_{≥p} if F∧HZ and F[1/ρ] do; so F = 0 if F∧HZ = 0 and F[1/ρ] = 0 (apply it for all p), that is if the motive and the real realization of Z → U are equivalences.

*Topology.* Take for G = F_4(ℂ), or F_4(ℝ) (split), a Cartan involution θ and the compact core P of OP²: the elements whose c_i lie in the compact octonions H_ℝ ⊕ iH_ℝε (over ℂ) or in H_ℝ (over ℝ). The symmetric space OP² retracts to P, the octonionic plane over ℂ and HP² over ℝ (there is one orbit over ℝ, as C is split). Z retracts to the line of P, S^8 or S^4. A core element with (c_2,c_3) ∈ L has c_i = 0: over ℝ since b = 0, over ℂ since a ∈ H_ℝ and a ∈ iH_ℝ. So A ∩ P = {E}, and the tangent spaces there (L and the two c-coordinates of the core) are complementary. So A has intersection number ±1 with P, and the Thom class of ν_A goes to a generator of H^{top}(OP²). Hence H^*(U) is H^*(P) without its top class. U is simply connected (A has real codimension 16 over ℂ and 8 over ℝ), and Z → U induces the restriction from the plane to the line, an isomorphism. So Z → U is a homotopy equivalence on complex points and on real points.

*Motive.* OP² is the complement of the hyperplane section F_4/P_4 in E_6/P_1. Both have Tate motives, so by the Gysin triangle and the cohomology of OP²(ℂ), M(OP²) = Z ⊕ Z(4)[8] ⊕ Z(8)[16]. The Gysin triangle of A ⊂ OP², whose last term is Z(8)[16], gives M(U) = Z ⊕ Z(4)[8]. M(Z) = Z ⊕ Z(4)[8]. A map of these Tate motives is an isomorphism if it is one on complex points. ∎

## 3. Both are 2-effective

In SH^{S¹}(k) let SH^{S¹}(k)(n) be generated by the (G_m)^{∧n}∧X_+, and compute modulo n = 2. By purity and a smooth stratification, removing a closed set of codimension ≥ 2 changes nothing, and a smooth variety with a nonempty open set that is also open in A^m is a point modulo n = 1. The reduced spectrum of X is the fibre of Σ^∞X_+ → S^0.

**Lemma.** Let X be smooth, f a function on X with simple zeros along a geometrically irreducible rational divisor D, and suppose {f ≠ 0}, nonempty and up to codimension 2, is A^m ∖ E with E = {g = 0} a smooth irreducible rational quadric and g = 1/f. Then the reduced spectrum of X lies in SH^{S¹}(k)(2).

*Proof.* Put V = {f ≠ 0}. Modulo 2, the pair (X, V) maps by f to (A^1, G_m) and induces X/V ≅ T∧(D_+) → T, an isomorphism as D_+ is a point modulo 1; here T = A^1/G_m. In the same way g : A^m/V ≅ T. Since A^m is contractible, the reduced V is G_m, by g. Now f = 1/g on V, and inversion ι on G_m is −1 modulo 2: S¹-stably id + ι is minus a composite through (id∧ι)∘Δ : G_m → G_m∧G_m, so it vanishes modulo 2. So f : V → G_m is an isomorphism, and therefore X/V → ΣV is one. In the cofibre sequence V → X → X/V → ΣV the reduced X is 0. ∎

*U.* f = α_1, D = H, and {α_1 ≠ 0} ∩ U = W ∖ A, where A has codimension 8. *Z.* f = α_2: {α_2 ≠ 0} ∩ Z = A^8 ∖ {N = −1}, and D = {N(c_1) = 0, α_3 = 1}, a quadric cone. ∎

## 4. Z ≃ U

Let R be the cofibre of Σ^∞_{S¹}Z → Σ^∞_{S¹}U. It is connective, lies in SH^{S¹}(k)(2) by §3, and Σ^∞_{P¹}R = 0 by §2. By Asok–Bachmann–Hopkins, Theorem 2.2.30 (ε(k) ≤ 2), applied to a shift of R, the first nonzero π_n(R) is π_n(Ω^∞_{G_m}Σ^∞_{G_m}R) = 0. So R = 0 (compare their Theorem 3.2.10(4)). Hence Z → U is an isomorphism on A¹-homology. A map of A¹-simply connected spaces that is an isomorphism on A¹-homology is an A¹-weak equivalence (Morel's relative Hurewicz theorem). Z = Q_8 is A¹-3-connected. It remains to see that U is A¹-simply connected; then §1 gives Q_8 → OP² → S^{16,8}.

*OP² is A¹-simply connected.* F_4 → OP² is a Nisnevich-locally trivial Spin_9-torsor (Asok–Hoyois–Wendt), Spin_9 is A¹-connected, and π_1(Spin_9) → π_1(F_4) is onto, as a long root SL_2 lies in Spin_9. F_4 is A¹-connected.

*U is A¹-connected.* It is enough that every point p ∈ U(K), K finitely generated over k, is joined to Z by a chain of affine lines in U (then π_0 is trivial). Suppose α_2 ≠ 0. In the chart {α_2 ≠ 0}, with y' = (c_3,c_1)/α_2 and 1/α_2 = 1+q'(y'), p lies on the quadric Λ = {q'(y') = r}, r = 1/α_2 − 1, of dimension 15 and contained in OP². Its points with y'_3 = 0 are in Z (there α_1 = 0 and c_2 = 0), and A∩Λ has dimension at most 7. Let r ≠ 0. The lines in Λ through a point sweep out dimension 14, those meeting A∩Λ at most 8. So p is joined by a line outside A to a general point p_1, and p_1 and a point p_2 of Λ with y'_3 = 0 are joined by two lines outside A through a general point of the 13-dimensional intersection of their two cones of lines; such points are dense over K, the quadrics being isotropic. If r = 0, Λ is a cone: go to a general point and from there to the vertex, which lies in Z. α_3 ≠ 0 is symmetric. If α_2 = α_3 = 0, then α_1 = 1, q(c_2,c_3) = 0 and (c_2,c_3) ∉ L; a general line through this point in the cone q = 0 misses L and reaches N(c_3) ≠ 0, that is α_2 ≠ 0.

*U has no fundamental group.* G = π_1^{A¹}(U) is strongly A¹-invariant, and H¹_Nis(−, G) does not change when a closed set of codimension ≥ 3 is removed. H¹(OP², G) is trivial, so H¹(U, G) is, and the universal cover of U is trivial. ∎

## 5. The attaching map

By relative Hurewicz, π_8(OP², Z) ≅ H_8(OP², Z) = H_8(S^{16,8}) = K^MW_8. Take the class of 1 ∈ GW(k) in weight 8: a map of pairs (cone on S^{15,8}, S^{15,8}) → (OP², Z). Its boundary is α, and it gives φ : cofib(α) → OP² that is the identity on Z and on the cofibres S^{16,8}. So φ is an isomorphism on A¹-homology, hence an equivalence. ∎

## 6. What follows

- π_i(OP²) = π_i(S^{8,4}) for i ≤ 6, as used in [`motivic-groups-proofs.md`](motivic-groups-proofs.md) §9; further in §8.
- With the fibre sequence Spin_9 → F_4 → OP² (Asok–Hoyois–Wendt), F_4 and Spin_9 differ by the homotopy of a two-cell space.
- **Open.** The part β′ of α (§7). Characteristic p. Whether ΩOP² ≃ S^{7,4} × ΩS^{23,12}. The same method for other varieties with two cells above the point.

## 7. The attaching map

Let σ : Q_15 → Q_8 be the projection Spin_9/Spin_7 → Spin_9/Spin_8, the Hopf map of the split octonions, and E : S^{7,4} → ΩS^{8,4} the suspension. In characteristic 0, [`motivic-groups-small-rank.md`](motivic-groups-small-rank.md) §6 gives, in all degrees and weights,
π_{a,b}(S^{8,4}) = σ_\*π_{a,b}(S^{15,8}) ⊕ E_\*π_{a−1,b}(S^{7,4}),
so α = σ∘u + Eβ with u ∈ GW(k) and β ∈ π_{14,8}(S^{7,4}). All of this is defined over ℚ, and by uniqueness of the decomposition u over k is the base change of u over ℚ.

**u is a unit.** On complex points and on real points α is the attaching map of the projective plane (§2: OP²(ℂ) and OP²(ℝ) ≃ HP²), of Hopf invariant ±1. σ, a torsor-type bundle that is locally trivial, realizes to a sphere bundle S^7 → S^15 → S^8, or S^3 → S^7 → S^4, so it has Hopf invariant ±1 too, and Eβ has Hopf invariant 0. So u has rank ±1 and signature ±1. Such an element of GW(ℚ) lies in no prime ideal, so it is a unit.

**So α = σ + Eβ′ after a change of the identification OP²/Z ≃ S^{16,8}** (precompose with u^{-1}, a suspension, so composition is additive), with β′ = βu^{-1}:
**OP² ≃ cofib(σ + Eβ′ : S^{15,8} → S^{8,4}).**

**β′ is not determined here.** It lies in π_{14,8}(S^{7,4}), the third stem of S^{7,4}, which is not computed. Its complex realization lies in π_14(S^7) = Z/120; nothing here excludes a class that neither realization sees. So we do not claim α = σ.

## 8. π_i(OP²) for i ≤ 9

**Proposition.** In characteristic 0, for i ≤ 9 and all weights, the composite of E with S^{8,4} = Q_8 ⊂ OP² induces
**π_{i−1}(S^{7,4}) ≅ π_i(OP²)**,
whatever β′ is.

*Proof.* Q_8 is 3-connected and the pair (OP², Q_8) is 7-connected, so π_i(OP², Q_8) → π_i(S^{16,8}) is an isomorphism for i ≤ 10 (motivic Blakers–Massey, Asok–Fasel). The suspension π_{i−1}(S^{15,8}) → π_i(S^{16,8}) is onto there (Freudenthal for P¹ and for the circle, Asok–Bachmann–Hopkins), and the boundary of Σa is α∘a by §5. As a is a suspension in this range, α∘a = σ∘a + E(β′∘a′), whose first part is injective in a by the splitting. So the boundary π_{i+1}(OP², Q_8) → π_i(Q_8) is injective for i ≤ 9, and its image is a graph over σ_\*π_i(S^{15,8}). With the same injectivity one degree lower, π_i(S^{8,4}) → π_i(OP²) is onto, so π_i(OP²) = π_i(S^{8,4}) modulo that image, and E_\*π_{i−1}(S^{7,4}) maps isomorphically to it. ∎

So π_7(OP²) ≅ π_6(S^{7,4}), the third stem of S^{7,4} shifted by one. It agrees with π_i(OP²) ≅ π_{i−1}(S^7) on complex points and π_i(HP²) ≅ π_{i−1}(S^3) on real points. Whether ΩOP² ≃ S^{7,4} × ΩS^{23,12} stays open.

**Second reading** (2026-12-29, a separate session of Claude, asked to break it): the model checked by point counts and at random points over a finite field; §§1, 2, 3, 5 found valid with the small repairs that are now in; the connectedness of U was not proved in the first version, and the argument in §4 is the reader's, written out here and read once. Not reopened by the reader: the proofs inside the cited theorems, and §8 of the groups note. Morel's theorems (relative Hurewicz, universal covering), purity and Asok–Hoyois–Wendt are cited by name and were not reopened for this note.

**§7 and §8**, added on 2026-12-30, were read once more by a separate session asked to refute them: it found every step valid. The Blakers–Massey theorem is cited by name and was not reopened.
