# The cells of OP² = F_4/Spin_9, unsuspended

**Not refereed.** Written by Claude, 2026-12-29. Voelkel (arXiv 1805.04338v1, Conjecture in the introduction and Example 38) conjectures that OP² is unstably cellular and builds the cells of ΣOP².

**Theorem.** Let k be a field of characteristic 0 and OP² the variety of rank one elements of trace 1 in the split Albert algebra, F_4/Spin_9. Let Q_8 ⊂ OP² be the elements x with E∘x = 0, where E = diag(1,0,0). Then there is a cofibre sequence Q_8 → OP² → (P¹)^{∧8}, and
**OP² ≃ cofib(α : S^{15,8} → S^{8,4})**
for a class α ∈ π_{15,8}(S^{8,4}) that the sequence determines up to the choice of Z ≃ S^{8,4} and OP²/Z ≃ S^{16,8}. So OP² is unstably cellular. Up to a unit α is the Hopf map σ of the split octonions (§9), so **OP² ≃ cofib(σ)**; and π_i(OP²) ≅ π_{i−1}(S^{7,4}) for i ≤ 9 (§8).

**What it rests on** is listed at the end, with what no one has checked.

**In Lean** (2026-12-30), conditionally: [`Theory/Conditional/OP2Cells.lean`](../lean/AtlasOfSpheres/Theory/Conditional/OP2Cells.lean) derives the theorem, in the form "the cone of a map `S^{15,8} → R Q_8`", from published theorems and four steps of this note (the P¹-stable equivalence of §2, the 2-effectivity of §3, `OP²` A¹-simply connected in §4, and the attaching map of §5, put generally), with no `sorry`. Proved there outright: the equations of §0 and `Z ≅ Q_8` ([`SplitCayleyPlane.lean`](../lean/AtlasOfSpheres/Theory/Motivic/SplitCayleyPlane.lean)), and that every point of `U` over every field is joined to `Z` by lines in `U` ([`SplitCayleyPlaneLines.lean`](../lean/AtlasOfSpheres/Theory/Motivic/SplitCayleyPlaneLines.lean)). The paths there are explicit and also show that `A` lies in `α_2 = α_3 = 0`, so the dimension count of §4 for `A ∩ Λ` is not needed (that intersection is empty). The Lean model of the octonions is Zorn's, and its `L` is `b = 0, w = 0` in each octonion, not the `L` of §0. The argument of §2 holds for every maximal isotropic `L`: on the compact cores `N` is positive definite, so `L` meets them in 0, with complementary dimensions. The cofibre of `U → OP²` is not taken from purity there: two Zariski excisions identify it with that of `A^16 ∖ A^8 → A^16`, whose value `S^{16,8}` is the one linear fact assumed.

## 0. Model

x = (α_i, c_i), with α_i on the diagonal and elements c_i ∈ C opposite, lies in OP² if α_1+α_2+α_3 = 1 and x^# = 0:
α_2α_3 = N(c_1), \overline{c_2c_3} = α_1c_1, and cyclically. C is the split octonion algebra, N its norm. We take C = H ⊕ Hε over ℚ with N(a+bε) = n(a) − n(b), where H are Hamilton's quaternions over ℚ and n their norm.

*α_1 ≠ 0.* Then c_1 = \overline{c_2c_3}/α_1, α_2 = N(c_3)/α_1, α_3 = N(c_2)/α_1, and the other equations follow. With y = (c_2,c_3)/α_1 and q = N(c_2)+N(c_3) (split, rank 16) the trace reads 1/α_1 = 1+q(y). So
W := {α_1 ≠ 0} ≅ A^16 ∖ E, E = {q = −1}.
The same holds for α_2 and α_3, with the other two octonions.

*α_1 = 0.* H := {α_1 = 0} has N(c_2) = N(c_3) = 0 and α_2+α_3 = 1. It is covered by {α_2 ≠ 0} and {α_3 ≠ 0}. In the coordinates y' = (c_3,c_1)/α_2 of {α_2 ≠ 0} one has α_1 = N(c_3)/α_2 = α_2·N(y'_3). So α_1 vanishes simply on H, and H is an irreducible rational divisor: a quadric cone times A^8, opened.

*The two closed sets.* Z := {α_1 = 0, c_2 = c_3 = 0} = {α_2+α_3 = 1, α_2α_3 = N(c_1)} = Q_8 ≃ S^{8,4}. Let L := {(c_2,c_3) ∈ C² : c_i = a_i+a_iε}, a maximal isotropic subspace of q, and A := {α_1 = 1, (c_2,c_3) ∈ L}, a closed A^8 in OP² which lies in W (as y ∈ L). On A one has N(c_2) = N(c_3) = 0, so α_2 = α_3 = 0 there. Let U := OP² ∖ A. Then Z ⊂ U.

## 1. The cofibre of U → OP²

By homotopy purity OP²/U ≃ Th(ν_A), and ν_A is trivial on A = A^8. So OP²/U ≃ (P¹)^{∧8} = S^{16,8}. It remains to show that Z → U is an A¹-weak equivalence.

## 2. Z → U is a P¹-stable equivalence

Over ℚ; all varieties and maps are defined over ℚ, and base change gives every field of characteristic 0. Let F be the cofibre of Σ^∞_{P¹}Z_+ → Σ^∞_{P¹}U_+. It is very effective. By Asok–Bachmann–Hopkins, arXiv 2306.04631v3, Proposition 2.3.12 (for k perfect and F very effective; ℚ has finite virtual 2-étale cohomological dimension), F lies in SH(ℚ)_{≥p} if F∧HZ and F[1/ρ] do; so F = 0 if F∧HZ = 0 and F[1/ρ] = 0 (apply it for all p), that is if the motive and the real realization of Z → U are equivalences.

*Topology.* Take for G = F_4(ℂ), or F_4(ℝ) (split), a Cartan involution θ and the compact core P of OP²: the elements with real α_i whose c_i lie in the compact octonions H_ℝ ⊕ iH_ℝε (over ℂ) or in H_ℝ (over ℝ). The symmetric space OP² retracts to P, the octonionic plane over ℂ and HP² over ℝ (there is one orbit over ℝ, as C is split). Z retracts to the line of P, S^8 or S^4. A core element with (c_2,c_3) ∈ L has c_i = 0: over ℝ since b = 0, over ℂ since a ∈ H_ℝ and a ∈ iH_ℝ. So A ∩ P = {E}, and the tangent spaces there (L and the two c-coordinates of the core) are complementary. So A has intersection number ±1 with P, and the Thom class of ν_A goes to a generator of H^{top}(OP²). Hence H^*(U) is H^*(P) without its top class. U is simply connected (A has real codimension 16 over ℂ and 8 over ℝ), and Z → U induces the restriction from the plane to the line, an isomorphism. So Z → U is a homotopy equivalence on complex points and on real points.

*Motive.* OP² is the complement of the hyperplane section F_4/P_4 in E_6/P_1. Both have Tate motives, so by the Gysin triangle and the cohomology of OP²(ℂ), M(OP²) = Z ⊕ Z(4)[8] ⊕ Z(8)[16]. The Gysin triangle of A ⊂ OP², whose last term is Z(8)[16], gives M(U) = Z ⊕ Z(4)[8]. M(Z) = Z ⊕ Z(4)[8]. A map of these Tate motives is an isomorphism if it is one on complex points. ∎

## 3. Both are 2-effective

In SH^{S¹}(k) let SH^{S¹}(k)(n) be generated by the (G_m)^{∧n}∧X_+, and compute modulo n = 2. By purity and a smooth stratification, removing a closed set of codimension ≥ 2 changes nothing, and a smooth variety with a nonempty open set that is also open in A^m is a point modulo n = 1. The reduced spectrum of X is the fibre of Σ^∞X_+ → S^0.

**Lemma.** Let X be smooth, f a function on X with simple zeros along a geometrically irreducible rational divisor D, and suppose {f ≠ 0}, nonempty and up to codimension 2, is A^m ∖ E with E = {g = 0} a smooth irreducible rational quadric and g = 1/f. Then the reduced spectrum of X lies in SH^{S¹}(k)(2).

*Proof.* Put V = {f ≠ 0}. D may be singular; its singular locus has codimension ≥ 2 in X, so we remove it, which changes nothing modulo 2. Then, modulo 2, the pair (X, V) maps by f to (A^1, G_m) and, by the naturality of purity for this transverse map, induces X/V ≅ T∧(D_+) → T, an isomorphism as D_+ is a point modulo 1; here T = A^1/G_m. In the same way g : A^m/V ≅ T. Since A^m is contractible, the reduced V is G_m, by g. Now f = 1/g on V, and inversion ι on G_m is −1 modulo 2: S¹-stably id + ι is minus a composite through (id∧ι)∘Δ : G_m → G_m∧G_m, so it vanishes modulo 2. So f : V → G_m is an isomorphism, and therefore X/V → ΣV is one. In the cofibre sequence V → X → X/V → ΣV the reduced X is 0. ∎

*U.* f = α_1, D = H, and {α_1 ≠ 0} ∩ U = W ∖ A, where A has codimension 8. *Z.* f = α_2: {α_2 ≠ 0} ∩ Z = A^8 ∖ {N = −1}, and D = {N(c_1) = 0, α_3 = 1}, a quadric cone. ∎

## 4. Z ≃ U

Let R be the cofibre of Σ^∞_{S¹}Z → Σ^∞_{S¹}U. It is connective, lies in SH^{S¹}(k)(2) by §3, and Σ^∞_{P¹}R = 0 by §2. By Asok–Bachmann–Hopkins, Theorem 2.2.30 (for k perfect and a connective E in SH^{S¹}(k)(ε), where ε ≤ 2: π_0 E ≅ π_0 Ω^∞_{G_m}Σ^∞_{G_m}E), applied to a shift of R, the first nonzero π_n(R) is π_n(Ω^∞_{G_m}Σ^∞_{G_m}R) = 0. So R = 0 (compare their Theorem 3.2.10(4)). Hence Z → U is an isomorphism on A¹-homology. A map of A¹-simply connected spaces that is an isomorphism on A¹-homology is an A¹-weak equivalence (Morel's relative Hurewicz theorem). Z = Q_8 is A¹-3-connected. It remains to see that U is A¹-simply connected; then §1 gives Q_8 → OP² → S^{16,8}.

*U is A¹-connected.* It is enough that every point p ∈ U(K), K finitely generated over k, is joined to Z by a chain of affine lines in U (Asok–Morel, arXiv 0810.0324, Proposition 2.2.7), as Z is chain connected (below). Suppose α_2 ≠ 0. The whole set {α_2 ≠ 0} lies in U, as α_2 = 0 on A. In its chart, with y' = (c_3,c_1)/α_2 and 1/α_2 = 1+q'(y'), p lies on the quadric Λ = {q'(y') = r}, r = 1/α_2 − 1, which is contained in {α_2 ≠ 0}. Its points with y'_3 = 0 are in Z (there α_1 = 0 and c_2 = 0). If r = 0, the line t ↦ ty' joins p to y' = 0, which lies in Z. If r ≠ 0, write q' = x·w with x, w ∈ K^8; any two solutions of x·w = r are joined by a chain of lines: with x fixed the w fill an affine hyperplane, and likewise with w fixed, so one can pass from x to any x' independent of it through a common w, and from a multiple of x through a third vector. Some solution has y'_3 = 0. α_3 ≠ 0 is symmetric. If α_2 = α_3 = 0, then α_1 = 1, q(c_2,c_3) = 0 and (c_2,c_3) ∉ L; a general line through this point y in the cone q = 0 misses L and reaches N(c_3) ≠ 0, that is α_2 ≠ 0. (The lines through y in the cone go in the isotropic directions z ∈ y^⊥, a cone of dimension 14, which does not lie in L + Ky, of dimension at most 9; and N(z_3) does not vanish on y^⊥, whose image in z_3 has dimension at least 7. K-points are dense.)

*Every point of OP²(K) is joined to diag(0,1,0) by a chain of affine lines in OP²*, K any field of characteristic 0. No group theory enters.
- A point of U is joined to Z by the lines above.
- A point of A has α_1 = 1 and y = (c_2,c_3) ∈ L. As q(ty) = 0, the points with coordinate ty in the chart {α_1 ≠ 0} form a line from it to E.
- E to Z: take v, w ∈ O² with q(sv+rw) = sr. With π of §9, the lines t ↦ π(1, tv) and t ↦ π(1+t, v + t(v/2 − 2w)) lead from E = π(1,0) through π(1,v) to π(0, v/2 + 2w) ∈ Z.
- Z is chain connected: write it as x·w = a(1−a) with a = α_2 and x, w ∈ K^4. If x ≠ 0, choose w′ with x·w′ = (1−a)²; then (a + t(1−a), (1−t)x, w + tw′) is a line in Z, ending at a = 1, x = 0, from where w is scaled to 0: this is diag(0,1,0). If x = 0 and a = 1, scale w to 0. If x = 0 and a = 0, scale w to 0, go along (0, tx′, 0) to some x′ ≠ 0, and use the first case.

*F_4(K) is transitive on OP²(K).* Over an algebraically closed field F_4 is transitive on OP², with stabilizer Spin_9 (Springer–Veldkamp, *Octonions, Jordan algebras and exceptional groups*, Chapter 7; **not opened**). So F_4 → OP², g ↦ gE, is a Spin_9-torsor over K. Its pullback to an affine line x : A¹_K → OP² is a torsor under a connected reductive group over A¹_K, trivial over the separable closure (Steinberg, as in the proof of Proposition 3.7 there), hence extended from K (Raghunathan–Ramanathan 1984; the statement as in Elmanto–Kulkarni–Wendt, arXiv 2104.06273, Theorem 3.6). So the fibres over x(0) and x(1) are isomorphic torsors. The fibre over E has a K-point, the unit of F_4, and by the chains E and every other point of OP²(K) are joined to diag(0,1,0). So every fibre has a K-point.

*OP² is A¹-simply connected.* Over a henselian local ring the fibre of F_4 → OP² at a point is a smooth Spin_9-torsor with a point over the residue field, hence with a point: F_4 → OP² is a Nisnevich-locally trivial Spin_9-torsor, and Spin_9 → F_4 → OP² is an A¹-fibre sequence (Asok–Hoyois–Wendt II, arXiv 1507.08020, Theorem 2.2.5 applied to F_4 → OP² → B_Nis Spin_9, whose hypotheses hold by Theorem 3.3.7, as Spin_9 is isotropic and K infinite). Spin_9 and F_4 are A¹-connected. Both have π_1^{A¹} = K^M_2, given by the symbols of a long root SL_2, as they are split, simply connected and not symplectic (Matsumoto; [Völkel–Wendt](https://arxiv.org/abs/1207.2364), Theorem 1). A long root of F_4 lies in Spin_9. So π_1(Spin_9) → π_1(F_4) is onto and π_1(OP²) is trivial.

*U has no fundamental group.* G = π_1^{A¹}(U) is strongly A¹-invariant, and H¹_Nis(−, G) does not change when a closed set of codimension ≥ 3 is removed. (the Gersten description of H¹ for such a sheaf uses points of codimension ≤ 2 only; Morel) H¹(OP², G) is trivial, so H¹(U, G) is, and the universal cover of U is trivial. ∎

## 5. The attaching map

By relative Hurewicz, π_8(OP², Z) ≅ H_8(OP², Z) = H_8(S^{16,8}) = K^MW_8. Take the class of 1 ∈ GW(k) in weight 8: a map of pairs (cone on S^{15,8}, S^{15,8}) → (OP², Z). Its boundary is α, and it gives φ : cofib(α) → OP² (cofib(α) is A¹-simply connected by Morel's connectivity theorem) that is the identity on Z and on the cofibres S^{16,8}. So φ is an isomorphism on A¹-homology, hence an equivalence. ∎

## 6. What follows

- π_i(OP²) = π_i(S^{8,4}) for i ≤ 6, as used in [`motivic-groups-proofs.md`](motivic-groups-proofs.md) §9; further in §8.
- With the fibre sequence Spin_9 → F_4 → OP² (Asok–Hoyois–Wendt), F_4 and Spin_9 differ by the homotopy of a two-cell space.
- **Not covered:** characteristic p (§10). **Open:** whether ΩOP² ≃ S^{7,4} × ΩS^{23,12}. The same method for other varieties with two cells above the point.

## 7. The attaching map

Let σ : Q_15 → Q_8 be the projection Spin_9/Spin_7 → Spin_9/Spin_8, the Hopf map of the split octonions, and E : S^{7,4} → ΩS^{8,4} the suspension. In characteristic 0, [`motivic-groups-small-rank.md`](motivic-groups-small-rank.md) §6 gives, in all degrees and weights,
π_{a,b}(S^{8,4}) = σ_\*π_{a,b}(S^{15,8}) ⊕ E_\*π_{a−1,b}(S^{7,4}),
so α = σ∘u + Eβ with u ∈ GW(k) and β ∈ π_{14,8}(S^{7,4}). All of this is defined over ℚ, and by uniqueness of the decomposition u over k is the base change of u over ℚ.

**u is a unit.** On complex points and on real points α is the attaching map of the projective plane (§2: OP²(ℂ) and OP²(ℝ) ≃ HP²), of Hopf invariant ±1. σ, a torsor-type bundle that is locally trivial, realizes to a sphere bundle S^7 → S^15 → S^8, or S^3 → S^7 → S^4, so it has Hopf invariant ±1 too, and Eβ has Hopf invariant 0. So u has rank ±1 and signature ±1. Such an element of GW(ℚ) lies in no prime ideal, so it is a unit.

**So α = σ + Eβ′ after a change of the identification OP²/Z ≃ S^{16,8}** (precompose with u^{-1}, a suspension, so composition is additive), with β′ = βu^{-1}:
**OP² ≃ cofib(σ + Eβ′ : S^{15,8} → S^{8,4}).**

β′ lies in π_{14,8}(S^{7,4}), the third stem of S^{7,4}, which is not computed. §9 shows that β′ = 0 all the same.

## 8. π_i(OP²) for i ≤ 9

**Proposition.** In characteristic 0, for i ≤ 9 and all weights, the composite of E with S^{8,4} = Q_8 ⊂ OP² induces
**π_{i−1}(S^{7,4}) ≅ π_i(OP²)**,
whatever β′ is.

*Proof.* Q_8 is 3-connected and the pair (OP², Q_8) is 7-connected, so π_i(OP², Q_8) → π_i(S^{16,8}) is an isomorphism for i ≤ 10 (Asok–Fasel, arXiv 1306.5250, Theorem 4.2.1). The suspension π_{i−1}(S^{15,8}) → π_i(S^{16,8}) is onto there (simplicial suspension theorem, Morel), and the boundary of Σa is α∘a by §5. As a is a suspension in this range, α∘a = σ∘a + E(β′∘a′), whose first part is injective in a by the splitting. So the boundary π_{i+1}(OP², Q_8) → π_i(Q_8) is injective for i ≤ 9, and its image is a graph over σ_\*π_i(S^{15,8}). With the same injectivity one degree lower, π_i(S^{8,4}) → π_i(OP²) is onto, so π_i(OP²) = π_i(S^{8,4}) modulo that image, and E_\*π_{i−1}(S^{7,4}) maps isomorphically to it. ∎

So π_7(OP²) ≅ π_6(S^{7,4}), the third stem of S^{7,4} shifted by one. It agrees with π_i(OP²) ≅ π_{i−1}(S^7) on complex points and π_i(HP²) ≅ π_{i−1}(S^3) on real points. Whether ΩOP² ≃ S^{7,4} × ΩS^{23,12} stays open.

## 9. The attaching map is the Hopf map

**Theorem.** α = σ∘u with u a unit of GW(k). So **OP² ≃ cofib(σ : S^{15,8} → S^{8,4})**, the cofibre of the Hopf map of the split octonions.

*The map.* Let Q = {λ² + q(y) = 1} in A^17, with y = (y_2, y_3) ∈ C² and q = N(y_2)+N(y_3): a split affine quadric of dimension 16, so Q ≅ Q_16 ≃ (P^1)^{∧8} = S^{16,8}. Put
π(λ, y): α_1 = λ², α_2 = N(y_3), α_3 = N(y_2), c_1 = \overline{y_2y_3}, c_2 = λy_2, c_3 = λy_3.
It maps Q to OP²: the trace is λ² + q = 1; α_2α_3 = N(c_1), α_3α_1 = N(c_2) and α_1α_2 = N(c_3) since N is multiplicative; \overline{c_2c_3} = α_1c_1; and \overline{c_3c_1} = α_2c_2, \overline{c_1c_2} = α_3c_3 by alternativity, x(\bar x z) = N(x)z and (z\bar x)x = N(x)z. In invariant terms π(λ, y) is λ²E, plus λy in the half space of E, plus the part of y² that E annihilates.

*Its equator.* On Q_15 = {λ = 0, q(y) = 1} the point π(0, y) = h(y) lies in Z. The map h : Q_15 → Z is the part of y² annihilated by E, so it commutes with Spin_9, which is transitive on {q = 1} with stabilizer Spin_7, and on Z with stabilizer Spin_8. So h is the projection Spin_9/Spin_7 → Spin_9/Spin_8, that is σ.

*Which Hopf map.* With a = \overline{y_3} and b = y_2 the map h is (a, b) ↦ (N a, N b, a\bar b) from {N a + N b = 1} to {α_2 + α_3 = 1, α_2α_3 = N(c_1)}: the formula of the classical Hopf map. Other conventions (ab for a\bar b, the other order of the factors) differ by automorphisms of source and target and have the same cofibre. Dugger and Isaksen define the motivic Hopf element by the Hopf construction on the product of the norm-one split octonions. Up to pointed A¹-equivalences of source and target this is the map (u, v) ↦ (\overline{uv}, −N v), as is proved in Lean over every base (§10 names the theorem); and that map differs from h by such a change of conventions. The orientations are not compared; σ in this note means h.

*Proof of the theorem.* With i : Z ⊂ OP², we have i∘σ = π∘(Q_15 ⊂ Q). The inclusion of Q_15 ≃ S^{15,8} into Q ≃ S^{16,8} is null-homotopic, as S^{16,8} = S^8 ∧ G_m^{∧8} is A¹-7-connected (Morel) and Q_15 is of simplicial dimension 7. So i∘σ = 0 in π_{15,8}(OP²); the space OP² being A¹-simply connected, pointed and unpointed maps agree. By §7, α = σ∘u + Eβ, and i∘α = 0 by §5. So i∘Eβ = i∘α − (i∘σ)∘u = 0. By §8 the composite i∘E is injective on π_{14,8}(S^{7,4}), its simplicial degree being 6. So β = 0. ∎

On the compact core of the complex points, π on the hemisphere λ ≥ 0 is the characteristic map of the top cell of OP², and on its boundary S^15 → S^8 it is the Hopf fibration; on real points likewise with the disc of dimension 8, S^7 → S^4 and HP². (π itself has degree 0, as π(−x) = π(x).)

## 10. Characteristic p

§0, §1, §3 and the map π of §9 need only char ≠ 2 (and a perfect field where Morel is used). What fails is **§2**: over a field of characteristic p there are no complex or real points, and the statements relating motives to P¹-spectra hold with p inverted. So the first thing missing in this proof is a proof that Z → U is a P¹-stable equivalence there, p included. A direct unstable argument that Z → U is an equivalence (for instance a structure of affine bundle on U, or a chain of elementary pieces) would replace §2–§4 and give the theorem over every field of characteristic ≠ 2; this note has none. Such an argument, without suspension and over every base scheme, is now proved in Lean, with the Hopf map as attaching map: `octonionicPlane_hopf` in `lean/AtlasOfSpheres/Theory/Motivic/OctonionicHopf.lean`; up to pointed A¹-equivalences of source and target, that map is the Hopf construction on the product of the norm-one split octonions (`hopfConstruction_iso_hopf` in `OctonionicHopfElement.lean`). §7 also uses characteristic 0 (the splitting and the realizations).

## What it rests on

**Read by separate sessions of Claude asked to refute it**: on 2026-12-29 (model checked by point counts over a finite field); §§7–8 again; on 2026-12-30 a fresh reader for §§0–8 and another for §9. A third reader then read only the repaired places (the compact core, the chains and the transitivity of F_4, the surjectivity on π_1, the singular divisor and purity, the connectedness of U) and §9, asked to refute them: it found each valid, and two citations incomplete (triviality over the separable closure; the fibre sequence), now completed. Those last completions were not read again.

**Checked against the source text**: Asok–Bachmann–Hopkins (2306.04631v3) 2.2.11, 2.2.30, 2.3.12, 6.3.3; Asok–Doran–Fasel (1408.0413v3) 2.2.5; Asok–Fasel (1306.5250v2) 4.2.1; Asok–Morel (0810.0324v5) 2.2.7; Asok–Hoyois–Wendt II (1507.08020v4) 2.2.5 and 3.3.7; Völkel–Wendt (1207.2364v2), statements only; the theorem of Raghunathan–Ramanathan as quoted in Elmanto–Kulkarni–Wendt (2104.06273v1) 3.6, not in the original.

**Published, and not looked up by anyone**: the transitivity of F_4 on OP² over an algebraically closed field and its stabilizer Spin_9 (Springer–Veldkamp); Matsumoto; in Morel's book the relative Hurewicz theorem, universal coverings, the description of H¹ for non-abelian strongly invariant sheaves, the suspension and connectivity theorems; Morel–Voevodsky purity; Bachmann's real étale theorem (seen only as quoted by Asok–Bachmann–Hopkins); modules over HZ and motives; the Tate motives of E_6/P_1 and F_4/P_4 and the description of OP² as their difference; Asok–Hoyois–Wendt III for the fibre sequence of Spin groups used in the splitting.

No mathematician has read it.
