# Homogeneous spaces: a plan in four programmes

From projective spaces, Stiefel varieties, OP² and affine Grassmannians to the homotopy of the linear groups, and from there to spheres. Asked for by Konrad on 2026-12-26. Everything here that has no source is a plan or a guess.

## 1. What is free

In degrees i ≥ 2 many homogeneous spaces have the homotopy of something the atlas already has; they add pages, not knowledge.

- **Flag varieties**: π_i(G/B) = π_i(G) for i ≥ 2, since G → G/B is a torsor under a split torus up to A¹-homotopy.
- **Smooth toric varieties**: the same argument with Cox's quotient (Asok–Doran, arXiv 0902.1564). The complement of a coordinate arrangement splits into spheres after one suspension: Σ(A¹,G_m)^K ≃ ⋁_{I∉K} |K_I| ∧ S^{|I|+2,|I|} (Hornslien, arXiv 2406.13540v2, Theorem B). Unstably we know no such statement.
- **HPⁿ**: the fibre inclusion SL_2 → A^{2n+2}∖0 is null for n ≥ 1, so ΩHPⁿ ≃ SL_2 × Ω(A^{2n+2}∖0).

What can teach us something is the geometry: cells, Schubert varieties, equations.

## 2. What the literature has

| Subject | Source | What it gives us |
|---|---|---|
| Cells of spherical varieties | Voelkel, arXiv 1805.04338v1, Theorem 35 | ΣX has an unstable cell structure if X has a completion with one closed orbit as boundary: quadrics, HPⁿ, **OP²** |
| Stiefel varieties of SL | Gant, arXiv 2509.07263v4 | the map Σ^{1,1}P^{n−1}/P^{n−r−1} → V_r(Aⁿ), highly connected; a stable splitting of V_2 |
| The same over C | Gant–Williams, arXiv 2510.10033v3, Theorem 1.5 | a range where complex points give the unstable groups of V_r(Aⁿ) |
| Symplectic Stiefel varieties | arXiv 2510.13687v2, Corollary 16, Proposition 17 | the first two sheaves; the attaching map is left open there |
| The motive of GL_n | Gant, arXiv 2406.14687v1 | Miller's splitting in DM; in SH(k) a conjecture |
| Freudenthal for P¹ | Asok–Bachmann–Hopkins, arXiv 2306.04631v3, Theorem 6.3.3 | when the sheaves of A^d∖0 are stable |
| The 2-stem | Röndigs–Spitzweck–Østvær, arXiv 2103.17116v1, Theorem 1.2 | the new input for programme 1 |
| K-theory of SL_{2n}/Sp_{2n} and E_6/F_4 | arXiv 1601.02145v1 | K-theory only, no homotopy sheaves |
| Affine Grassmannians | Bachmann, arXiv 1801.08471v3, Theorem 20 | Ω_{G_m}G ≃ Gr_G for isotropic reductive G over an infinite field |
| The same in any characteristic | Bachmann–Hopkins, arXiv 2611.02320v1, §2.5 | cells for SL_n; the cofibre of Gr_{SL_2} built from A^m∖0 |

Read in full text: 1805.04338, 2103.17116, 2306.04631, 2510.13687 and 2611.02320, at the statements named. The papers of Gant, Gant–Williams, Hornslien and Bachmann (1801.08471) were read through a summary with quotations; before a proof cites them, they must be opened. Of 0902.1564 and 1601.02145 only title and abstract are used here.
Searched for and **not found**: a motivic Weiss calculus (there are an equivariant one, arXiv 2410.12087, and a unitary one), a motivic version of Ravenel's X(n), any motivic work on the homotopy of OP². Not finding is not proof that there is none.

## 3. Programme 1: Stiefel varieties and stunted projective spaces → SL_n, Sp_{2n}

SL_∞/SL_n and Sp_∞/Sp_{2n} have one sphere as a cell in every, or every second, degree. The stems 0, 1 and 2 are known, so three sheaves from the bottom are within reach for all n at once. The stems 0 and 1 are used up in `proofs/motivic-groups-proofs.md` §4 and §7.

- **Done**: π_{2m+2}(Sp_{2m}) for m ≥ 2 in weights ≥ 2m+3, and π_{n+1}(SL_n) for n ≥ 4 in weights ≥ n+3, the lowest weights over fields with a quadratically closed subfield: [`motivic-groups-metastable.md`](../proofs/motivic-groups-metastable.md), in the atlas (SPEC §5.7).
- **Done, one weight further**: SL_n in weights n+2 to n and Sp_{2m} in weight 2m+2, over fields with an algebraically closed subfield: [`motivic-groups-next-weight.md`](../proofs/motivic-groups-next-weight.md).
- **Done, lower weights**: π_n(SL_n) in all weights ≤ n, π_3(SL_2) = π_3(S^{3,2}) in weights ≤ 3, and π_{n+1}(SL_n) in weights n−1 and n−2; π_{2m+1}(Sp_{2m}) in weights 2m+3 to 2m−2 and π_{2m+2}(Sp_{2m}) in weights 2m+1 to 2m−1: [`motivic-groups-lower-weights.md`](../proofs/motivic-groups-lower-weights.md).
- **Done, small rank**: π_4(SL_3) and π_4(S^{3,2}) in all weights ≥ 1, as the 2-stem of S^{7,4} is stable: [`motivic-groups-small-rank.md`](../proofs/motivic-groups-small-rank.md).
- **Done, spheres**: π_4 of S^{5,3}, π_5 of S^{6,3} and the first two stems of S^{p,2} and S^{p,3} in all weights, by the EHP sequence: the same note.
- **Done, E_8 to degree 7 (the last in positive weights), E_7 to degree 5, E_6 to degree 4** ([`motivic-groups-grassmannian.md`](../proofs/motivic-groups-grassmannian.md)): the low cells of the affine Grassmannian form a projective space, so these groups agree with K(Z(2),3) in low degrees.
- **Done, weight 0**: the sheaves themselves for SL_3, SL_2 and the exceptional groups, π_{n+1}(SL_n) in all weights, and π_4(Spin_10) ([`motivic-groups-exceptional-lower.md`](../proofs/motivic-groups-exceptional-lower.md) §6, §7).
- **Done**: the first unstable sheaf of Spin_n for all n ≥ 9 ([`motivic-groups-spin.md`](../proofs/motivic-groups-spin.md)); π_5, π_6 of Sp_4 and π_7, π_8 of Sp_6 in all weights.
- **Done**: the second unstable sheaf of Spin_n for all n ≥ 10 ([`motivic-groups-spin-second.md`](../proofs/motivic-groups-spin-second.md)). The extensions by GW in the first and the second one split, in all weights ([`motivic-groups-spin.md`](../proofs/motivic-groups-spin.md) §7, [`motivic-groups-spin-second.md`](../proofs/motivic-groups-spin-second.md) §9).
- **Done**: π_{2m+1} and π_{2m+2} of Sp_{2m} in all lower weights for every m ≥ 2 ([`motivic-groups-sp-all-weights.md`](../proofs/motivic-groups-sp-all-weights.md)).
- **Done with 2 inverted**: the third unstable sheaf of Spin_n ([`motivic-groups-spin-third-odd.md`](../proofs/motivic-groups-spin-third-odd.md)). **Next**: its 2-primary part, which needs the cells of Spin/Spin_n through level m+3 and the 2-stem on them.
- **Done, in the weights ≥ 1**: π_6(E_6) and π_5(F_4), and the divisible layers of π_5(E_6) and π_6(E_7), which split off ([`motivic-groups-e6-f4-next.md`](../proofs/motivic-groups-e6-f4-next.md)). Next would be π_7(E_6) and π_6(F_4), which need the 3-stem, and weight 0.
- **Ends** where the 3-stem is needed, and for small n where the spheres are not stable.

## 4. Programme 2: the rank-one spaces and the exceptional ladder

| Quotient | Cells (3 inverted where marked) | Use |
|---|---|---|
| Spin_7/G_2, Spin_9/Spin_7 | S^{7,4}; S^{15,8} | in the atlas already |
| F_4/Spin_9 = OP² | S^{8,4}, S^{16,8} | π_4 and π_5 of F_4 |
| F_4/G_2 (3 inverted) | S^{15,8}, S^{23,12} | π_i(G_2) = π_i(F_4) for i ≤ 5 |
| E_6/F_4 = {N = 1} ⊂ A^27 | S^{9,5}, S^{17,9}, S^{26,14} | π_i(F_4) = π_i(E_6) for i ≤ 2, and a boundary K^MW_5 → π_3(F_4) |
| SL_{2n}/Sp_{2n}, SL_n/SO_n | S^{4j−3,2j−1}; mixed | unstable Bott periodicity |

The cells of F_4/G_2 and E_6/F_4 are carried over from the compact groups and need a proof. **Done:** the unsuspended cells of OP², a conjecture in 1805.04338, over fields of characteristic 0 ([`motivic-op2-cells.md`](../proofs/motivic-op2-cells.md)). The attaching map is the octonionic Hopf map up to a unit (§9 there), and π_i(OP²) ≅ π_{i−1}(S^{7,4}) for i ≤ 9 (§7, §8 there). Next: the same over Spec(ℤ), with a conditional Lean proof, then whether ΩOP² ≃ S^{7,4} × ΩS^{23,12}. An atlas "homogeneous spaces" with Pⁿ, HPⁿ, OP², Stiefel varieties and E_6/F_4 would hold the results; that is Konrad's decision. **Done meanwhile**, from E_6/F_4 and G_2/SL_3: π_4 of F_4, G_2, Spin_7 and Spin_9 and π_3(G_2) in the weights ≥ 1 that were open: [`motivic-groups-exceptional-lower.md`](../proofs/motivic-groups-exceptional-lower.md).

## 5. Programme 3: the affine Grassmannian

π_i(Gr_G) = π_i(G)_{−1}, and Gr_G is filtered by projective Schubert varieties with cells S^{2i,i} only.

- For SL_2 this is a filtration of Ω^{1,1}S^{3,2} with one cell S^{2i,i} for each i. π_3 and π_4 of S^{3,2} are now known by another route ([`motivic-groups-small-rank.md`](../proofs/motivic-groups-small-rank.md)), so the filtration can be tested against them.
- The map Gr_{SL_n} → BGL and its Thom spectrum, see programme 4.
- A guess: in our rule at odd primes a degree d is linked to d+p−1. In geometric Satake the cohomology of Gr_G is described by the centralizer of a principal nilpotent, and the link may be the (p−1)-st power of that nilpotent.

## 6. Programme 4: back to spheres

- **Unstable**: A^n∖0 = SL_n/SL_{n−1}. Every new sheaf of SL_n bounds one of A^n∖0, and the other way round; the map rules of the atlas can test this for all cells at once.
- **Stable**: Thom spectra X(n) of Gr_{SL_n} → BGL would interpolate between the sphere, X(1), and algebraic cobordism. Classically this tower proves the nilpotence theorem. First question: is X(2) → MGL an isomorphism in a range, and what is π_{*,*}X(2) over C?

## 7. Spherical varieties

The common frame: G/H with an open Borel orbit has finitely many Borel orbits, so its homotopy is governed by combinatorial data. In rank one these are, up to small exceptions, quadrics, Pⁿ, HPⁿ and OP². Each G/H degenerates to a horospherical variety, whose homotopy is close to that of a Levi quotient. That the degeneration says something about homotopy groups is a guess with no evidence.

## 8. Order

1. Programme 1, as above. 2. OP² and E_6/F_4, because they test the values of F_4 and E_6 we have. 3. Gr_{SL_2} as an experiment over C, where the answer is known in many weights. 4. X(n), if 3 works.

## π_7(OP²), and F_4 against Spin_9 (2026-12-30)

Characteristic 0, with the cells of [`motivic-op2-cells.md`](../proofs/motivic-op2-cells.md).

**π_7(OP²) ≅ π_6(S^{7,4})**, the third stem of S^{7,4}. The atlas has no value for that stem, so there is none to enter for π_7.

**The fibre sequence Spin_9 → F_4 → OP²**, with π_i(OP²) ≅ π_{i−1}(S^{7,4}), against the values of the atlas, weight by weight:

| i | what the sequence asks | the values |
|---|---|---|
| 3 | π_3(Spin_9) ≅ π_3(F_4) ⊕ K^MW_{4−b}, the second summand from π_4(OP²) | agree in every weight that has a value: b = 0 (I^5 ⊕ K^MW_4 ⊕ H^{0,2}), 1 to 4 (I^{5−b} ⊕ K^MW_{4−b}), b ≥ 5 (W ⊕ W) |
| 4 | π_4(Spin_9) maps onto π_4(F_4), with kernel a quotient of π_4(S^{7,4}) | agree: the kernel in the values is π_4(S^{7,4}) modulo K_{6−b}/3; b = 6 gives Z/8 out of Z/24, b ≥ 8 gives 0 |
| 5 | π_5(F_4) maps onto the K_{6−b}/3 that is left over | each value of π_5(F_4) in the weights 1 to 6 has a K^M_{6−b} or Z that could map onto it; in the weights 7 and more K_{6−b}/3 = 0. The map itself is not checked |

No disagreement. The first two lines are not independent tests: the values for Spin_9 were derived from those of F_4 and of the sphere. π_5(Spin_9) would need the map π_6(F_4) → π_5(S^{7,4}), and π_6(F_4) is not in the atlas.

