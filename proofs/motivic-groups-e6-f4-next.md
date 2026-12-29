# π_6(E_6) and π_5(F_4)

**Ours, and not refereed.** Written in one session of Claude on 2026-12-28 and gone through by a second one, which had not seen the first. It derived every value again and confirmed them all, found one wrong formula and one gap (the cells in §2), and supplied the steps marked (*); the first has read these. No mathematician has read it.

Notation of [`motivic-groups-exceptional-lower.md`](motivic-groups-exceptional-lower.md) (EL) and [`motivic-groups-grassmannian.md`](motivic-groups-grassmannian.md) (Gr). Everything is under (Q̄): k has characteristic 0 and contains an algebraically closed field, over which the groups and generators are defined. All weights are b ≥ 1. π_i(G)_{−b} = π_{i+b,b}(G). A *constant* of a sheaf M in weight a is an element of M_{−a}(Q̄).

## 1. The result

**Theorem.** For b ≥ 1

(a) π_6(E_6)_{−b} = K_{6−b}/12 ⊕ H^{5−b,6−b} ⊕ H^{3−b,5−b};

(b) π_5(F_4)_{−b} = K_{9−b}/2 ⊕ K_{6−b}/2 ⊕ [K_{6−b} ǀ K_{4−b}/2 ǀ K_{3−b}/2]. The last summand has the generators λ in weight 6 and κ in weight 3 with ηλ = 0, 2κ = 0, η²κ = {−1}λ. It is the pushout of K_{6−b} ← K_{5−b}/2 → I^{3−b}/I^{6−b}, where the first map is multiplication by {−1};

(c) π_5(E_6)_{−b} = [K_{7−b}/12 ǀ K_{6−b}] ⊕ H^{4−b,5−b} and π_6(E_7)_{−b} = K^MW_{6−b}/(2,η²) ⊕ H^{5−b,6−b}. How the divisible layers are attached was open in Gr §7: they split off.

| b | π_6(E_6)_{−b} | over C | π_5(F_4)_{−b} | over C |
|---|---|---|---|---|
| 1 | K_5/12 ⊕ H^{4,5} ⊕ H^{2,4} | π_7 = 0 | K_8/2 ⊕ K_5/2 ⊕ [K_5 ǀ K_3/2 ǀ K_2/2] | π_6 = 0 |
| 2 | K_4/12 ⊕ H^{3,4} ⊕ H^{1,3} | π_8 = 0 | K_7/2 ⊕ K_4/2 ⊕ [K_4 ǀ K_2/2 ǀ K_1/2] | π_7 = 0 |
| 3 | K_3/12 ⊕ H^{2,3} ⊕ H^{0,2} | π_9 = Z | K_6/2 ⊕ K_3/2 ⊕ [K_3 ǀ K_1/2] ⊕ Z/2 | π_8 = Z/2 |
| 4 | K_2/12 ⊕ K_3^ind | π_10 = 0 | K_5/2 ⊕ K_2/2 ⊕ K_2 ⊕ Z/2 | π_9 = Z/2 |
| 5 | K_1/12 | π_11 = Z | K_4/2 ⊕ K_1/2 ⊕ K_1 | π_10 = 0 |
| 6 | Z/12 | π_12 = Z/12 | K_3/2 ⊕ Z/2 ⊕ Z | π_11 = Z ⊕ Z/2 |
| 7 | 0 | π_13 = 0 | K_2/2 | π_12 = 0 |
| 8 | 0 | π_14 = 0 | K_1/2 | π_13 = 0 |
| 9 | 0 | | Z/2 | π_14 = Z/2 |
| ≥ 10 | 0 | | 0 | |

As usual a top layer that is a constant sheaf splits off as a sheaf, not as a module over η.

## 2. Tools

**The lemma on divisible layers** ([`motivic-groups-spin.md`](motivic-groups-spin.md) §7 (ii)). For i < j the sheaf H = H^{i,j} is divisible, with H[n] = H^{i−1,j}(Z/n) = K_{i−1}/n. If M has bounded exponent, Hom(H,M) = 0 and Ext¹(H,M) embeds in Hom(K_{i−1}/n, M), n the exponent. So *it is 0 if M has no constant in weight i−1*.

**The stems.** S_n, R_n are those of Gr §7: S_n has the layers K_{n+2}/24·ν, K_{n+1}/2·ηη_top, K_n/2·η_top and H^{n−1,n}, with η²η_top = 12ν, ην = 0, 2η_top = 0. Let D_n be the second stem in weight n: π_{p−q+2}(S^{p,q}) = D_q in the stable range. By [`motivic-groups-lower-weights.md`](motivic-groups-lower-weights.md) §1, item 5, it has the layers K_{n+4}/2·ν², K_{n+1}/24·ζν, K_n/2·η_top², K_{n−1}/2·θ, H^{n−2,n}, with ηθ = η_top², ηη_top² = 12ζν, ην² = 0, ηζν = 0. By the lemma both divisible layers split off: S_n has constants only in the weights n, n+1, n+2, and i−1 = n−2; D_n has them in n−1, n, n+1, n+4, and i−1 = n−3. The part ν² splits off too (*): D_n has only Z/2·θ, Z/24·ζν and 0 as constants in the weights n−1, n+1 and n+2, so the relations 2θ = 0, 24ζν = 0, ηζν = 0 and η³θ = 12ζν hold exactly, and they present the quotient by ν² and H^{n−2,n}; so it has a section. So D_n = K_{n+4}/2·ν² ⊕ [K_{n+1}/24 ǀ K_n/2 ǀ K_{n−1}/2] ⊕ H^{n−2,n}.

**The quotients.** Y = E_7/E_6 and X = E_8/E_7. S^{10,5} → Y has an 8-connected cofibre, S^{12,6} → X a 9-connected one.
*Proof.* Up to an affine bundle Y and X are orbits of highest weight vectors (*proofs* §8): the complement of the zero section of a line bundle on G/P. A Schubert cell of codimension j gives the cells S^{2j,j} and S^{2j+1,j+1}, both of degree p − q = j. The cellular complex is made of K^MW_j and K^MW_{j+1}, with matrices over GW(Q) between the parts of the same weight; modulo η they are the matrices of c_1 : H^{2j−2}(G/P) → H^{2j}(G/P). By the Chevalley formula (computed from the root systems; Betti numbers 1,1,1,1,1,2,2,2,2,3 for E_7/P_7 and 1,1,1,1,1,1,2,2,2,2,3 for the orbit in E_8) these are unimodular or split injective up to codimension 8, resp. 9, except for one free cokernel, in codimension 5, resp. 6. The next one is in codimension 9, resp. 10. All multiplicities are 0 or 1 (*): 0 is no incidence, and 1 a transversal one, so the entries over GW(Q) are 0 or units. And the matrices are triangular after a permutation, or contain such a block. So they are invertible, resp. split, over GW(Q) too, and up to these degrees the complex is that of S^{10,5}, resp. S^{12,6}. ∎ *Check:* the real points are SU(8)/Sp(4) and Spin(16)/SU(8) up to coverings, with the integral homology of S^5 up to degree 8 and of S^6 up to degree 9.
So π_i(Y) = π_i(S^{10,5}) for i ≤ 7 and π_i(X) = π_i(S^{12,6}) for i ≤ 8. These are stable (Asok–Bachmann–Hopkins, Theorem 6.3.3: the fibre of S^{p,q} → QS^{p,q} is in O(S^{2p−1,2q})). So π_6(Y) = S_5, π_7(Y) = D_5, π_7(X) = S_6, π_8(X) = D_6.

**Comparison with the complex points.** For a stable sphere the map from the p-complete C-motivic group to the topological one is an isomorphism in weights ≤ 0 (Levine, Theorem 7.1, on effective torsion spectra, as in *proofs* §13). Below it is used for V = E_6/F_4, Y and X only in stable weights ≤ 0, and carried to E_7, E_6, F_4 by the five lemma. The bidegrees (a,b) that occur (*):

| for | V, weight b−5 | E_6 | Y, weight b−5 | E_7 | X, weight b−6 |
|---|---|---|---|---|---|
| π_{10,4}(E_6) | | | (11,4), (10,4) | (10,4), onto in (11,4) | (12,4), (11,4), (10,4) |
| π_{10,5}(F_4) | (11,5), (10,5) | (10,5), onto in (11,5) | (12,5), (11,5), (10,5) | (10,5), onto in (11,5) | (12,5), (11,5), (10,5) |
| π_{8,3}(F_4) | (9,3), (8,3) | (8,3), onto in (9,3) | (10,3), (9,3), (8,3) | (8,3), onto in (9,3) | (10,3), (9,3), (8,3) |

E_8 makes no trouble: π_i(E_8)_{−b} = 0 for i ≤ 6 and b ≥ 3, π_i(E_8) = 0 classically for 4 ≤ i ≤ 14, and for π_{11,4}(E_8), where i = 7, only the surjection onto π_11(E_8) = 0 is needed.

## 3. π_6(E_7) and π_5(E_6): the divisible layers

*E_7.* π_6(E_7)_{−b} = R_{6−b} is an extension of H^{5−b,6−b} by A = K^MW_{6−b}/(2,η²)·η_top. A has constants in the weights 6 and 7 only, and i − 1 = 4. So it splits.
*E_6.* By Gr, Theorem 5, S_5/ηS_6 ⊂ π_5(E_6) with the quotient 2K_{6−b}. S_5 = B ⊕ H^{4,5} by §2, and ηS_6 ⊂ B: the image of H^{5,6} in S_5/B = H^{4,5} is 0, as η raises the slice filtration, and in B it is 0, as B has bounded exponent. So S_5/ηS_6 = B/ηS_6 ⊕ H^{4,5}. Let P be generated by ν and σ. P maps onto 2K_{6−b}, and the kernel is generated by constants in the weights 5 and 7 (multiples [−1]σ, ησ, ν), which lie in B/ηS_6, as H^{4,5} has no constants in these weights. So P ∩ H^{4,5} = 0. And P contains B/ηS_6, as η_top is [−1]σ modulo ν (Gr, Theorem 5), so P + H^{4,5} is everything. ∎

## 4. π_6(E_6)

π_7(E_7) → π_7(Y) → π_6(E_6) → π_6(E_7) → π_6(Y).

**The kernel on the right.** The map R_{6−b} → S_{5−b} is η (Gr §7). On A it is injective: η_top ↦ ηη_top, ηη_top ↦ 12ν. It is 0 on the complement H^{5,6}, as in §3; this complement is unique, as Hom(H^{5,6}, A) = 0 (*). So the kernel is H' = H^{5−b,6−b}.

**The cokernel on the left.** π_7(E_7) is an extension of N = ker(π_7(E_8) → π_7(X)) by the image of π_8(X) = D_6. π_7(E_8)_{−b} = K^MW_{8−b}, and 1 ↦ uν with a unit u; so N is generated by η (weight 9) and 24 (weight 8).
- The image of D_6 in D_5 is ηD_6. θ ↦ η_top², η_top² ↦ 12ζν, ζν ↦ 0, ν² ↦ 0; H^{4,6} ↦ 0 as before.
- A lift of 24 has a constant of weight 8 as its image, and D_5 has none.
- A lift ỹ of η: over C it realizes to the generator of π_16(E_7) = Z/2, since π_16(E_7) → π_16(E_8) = Z/2 is an isomorphism (π_17 and π_16 of X are π_17(S^12) = π_16(S^12) = 0) and the generator of π_16(E_8) is that of π_15(E_8) composed with η. And π_16(E_7) → π_16(Y) = π_16(S^10) = Z/2·ν² is onto, as π_15(E_6) = Z. So ỹ ↦ ν². (Weight 9 is outside the range of the comparison. Only naturality is used, and that Z/2·ν², which is not 0 over C, is the group of constants there (*).)
So the cokernel is C = K_{6−b}/12·ζν ⊕ K_{4−b}/2·θ ⊕ H^{3−b,5−b}: ηθ = 0 and 2θ = 0 there, as D_5/(…) has no other constants in the weights 5 and 4.

**The extension** 0 → C → π_6(E_6) → H' → 0. For H' = H^{5,6} we have i − 1 = 4.
- With K_6/12: no constants in weight 4. It splits.
- With H^{3,5}: c_5 of the 27-dimensional representation is a map π_6(E_6) → H^{3,5} which is an integer d ≠ 0 on H^{3,5} (on S^{9,5} → E_6 → SL it is a multiple of c_5 of the generator), and 0 on K_6/12 and K_4/2·θ, as H^{3,5} has no constants in the weights 6 and 4 (*). So the class is killed by d and comes from Ext¹(H', H^{3,5}[d]), H^{3,5}[d] = K_2/d, without constants in weight 4. It splits.
- With K_4/2·θ: Ext¹ = Z/2, seen on the constants in weight 4, an extension A_4 of K_3^ind(Q̄) by Z/2. By the comparison π_{10,4} of the 2-completion of E_6 over C is π_10(E_6) = 0. So Ext(Z/2^∞, A_4) = 0, A_4 has no summand Z/2, and the class is not 0. Multiplication by 2 on H^{5,6}, with the kernel K_4/2, is the extension with that class. So the middle term is again H^{5,6}, with θ as the element of order 2 in weight 4.
This is (a). ∎

## 5. π_5(F_4)

V = E_6/F_4. S^{9,5} → V is an isomorphism on π_i for i ≤ 6 (*proofs* §9), and S^{9,5} is 3-connected, so π_6(V) = π_7(S^{10,5}) = D_5 and π_5(V) = S_5.

π_6(E_6) –p→ D_5 → π_5(F_4) → π_5(E_6) –p→ S_5.

Let g : S^{9,5} → E_6 be the generator. It is the boundary of S^{10,5} → Y, up to a unit, so C = g∘D_5 and S_5/ηS_6 = g∘S_5. And p∘g has degree h (*proofs* §9), so **p(g∘z) = 2z**: −1 is a square in Q̄, so h = 2 in GW, and composition with z is additive in the stable range (*).

**The cokernel of the first p.** p(C) = 2D_5 = 2K_6·ζν ⊕ H^{3,5}. The rest of π_6(E_6) adds nothing: let K = ker(c_5 on π_6(E_6)). As c_5 is onto on the divisible H^{3,5}, π_6(E_6) = H^{3,5} + K. The map 1 − σ : E_6 → V → E_6 (EL §6; σ now the outer automorphism) and c_5σ = −c_5 give (c_5 on π_6(V))∘p = 2c_5, which is 0 on K; c_5 on π_6(V) is a non-zero integer on H^{3,5} and 0 on the bounded part. So p(K) has bounded exponent. K modulo its bounded part K_6/12 ⊕ K_4/2·θ + H^{3,5}[d] is H^{5,6}, divisible, so it adds nothing. So
D := coker = K_{9−b}/2·ν² ⊕ K_{6−b}/2·ζν ⊕ [K_{5−b}/2·η_top² ǀ K_{4−b}/2·θ], where now ηη_top² = 12ζν = 0.

**The kernel of the second p.** On P = [K_7/12·ν ǀ K_6·σ]: ν ↦ 2ν, σ ↦ ηη_top (*proofs* §11; over Q̄ exactly, as K_1(Q̄)/24 = 0). Let aν + xσ ↦ 2aν + xηη_top = 0 (*). Modulo ν this gives x = 2y + ηz with z ∈ K^MW_{7−b}. Then xηη_top = 12zν, so 2(a + 6z) ∈ 24K_{7−b}, and a + 6z ∈ 12K_{7−b} + {−1}K_{6−b} = 12K_{7−b}, as −1 is a 12th power. So aν = −6zν, and with ησ = 6ν: aν + xσ = y·2σ. As η·2σ = 12ν = 0, y ↦ y·2σ is defined on K_{6−b}. If it is 0, then 2y = 0, so y ∈ {−1}K_{5−b}; and {−1}·2σ = 0, being twice {−1} times σ in K_1(Q̄). So the kernel is K_{6−b}·2σ ≅ 2K_{6−b}. On H^{4,5} it is multiplication by 2, with the kernel H^{4,5}[2] = K_{3−b}/2. The two images lie in different summands of S_5. So the kernel is 2K_{6−b} ⊕ K_{3−b}/2.

**Constants.** In weight 6: Z·λ ⊕ Z/2·ζν, λ a lift of 2σ. In weight 7: none, as K_2(Q̄)/2 = 0; so ηλ = 0, and λ·K_{6−b} is defined. In weight 3: D has none, so there is a unique κ over the generator of K_3/2 with 2κ = 0.
- *{−1}λ = η_top².* {−1}λ goes to {−1}2σ = 0, so it is 0 or η_top², the only constant of D in weight 5. If it is 0, the group in weight 5 has the summand Z/2·η_top². But the 2-completion over C has π_{10,5}(F_4) = π_10(F_4) = 0, by the comparison: all stable weights that occur are ≤ 0.
- *ηκ = θ.* It lies in D, where Z/2·θ is the group of constants in weight 4. In the same way π_{8,3} of the 2-completion is π_8(F_4) = Z/2, to which only κ contributes; so κ realizes to z_8, and ηκ to z_8η = z_9 ≠ 0 (EL §2 (iii)).
So λ·K_{6−b} is an extension of 2K_{6−b} by {−1}K_{5−b}·λ = K_{5−b}/2·η_top², that is K_{6−b}; and κ generates K^MW_{3−b}/(2,η³) = I^{3−b}/I^{6−b}, with the layers κ, θ, η_top². They meet in K_{5−b}/2·η_top². (K^MW/h = I^n, and h = 2.) The relations hold exactly and do not involve ν² and ζν. The pushout they present maps isomorphically onto π_5(F_4) modulo ν² and ζν, as the layers agree; so it is a section, and K_{9−b}/2 and K_{6−b}/2 split off (*). For b ≤ 2 the steps do not split, as η acts: changing θ or κ by multiples of λ, ζν or ν² does not change ηθ and ηκ modulo such multiples. This is (b). ∎

## 6. Tests

- **Over C.** The torsion of the constants is that of π_{6+b}(E_6) for b ≤ 10 and of π_{5+b}(F_4) for b ≤ 9 (`tests/test_exceptional_next_sheaves.py`). For b ≥ 6 this is an observation, as the comparison of §2 does not reach so far. Inputs of the proof were π_10, π_11, π_15 of E_6; π_10, π_11, π_14, π_16 of E_7; π_4 to π_16 of E_8; and π_8, π_9, π_10 of F_4; some of them through Gr and *proofs*. *Not* inputs: π_12(E_6) = Z/12, π_13 = π_14 = 0; π_11(F_4) = Z ⊕ Z/2, π_12 = π_13 = 0, π_14(F_4) = Z/2.
- **Rationally** the degrees 2, 5, 6, 8, 9, 12 of E_6 give H^{2d−1−i,d}: in π_6 H^{3,5} and H^{5,6}, in weight b as in (a). The degrees 2, 6, 8, 12 of F_4 give K_6 in π_5.
- **Away from 6** the rule of [`motivic-groups-odd-primes.md`](motivic-groups-odd-primes.md), whose proof is different, gives no layers beside these (*).
- **The C_2 atlas** has no value for E_6 and F_4 in these degrees. Over ℝ the theorem says nothing, as ℝ contains no algebraically closed field.

## 7. What is open

- Weight 0. For π_6(E_6) one needs π_7(E_8) and π_7(E_7) as sheaves, not only their contractions, and the parts H^{−3,2}, H^{−2,2} of weight 2.
- Fields without an algebraically closed subfield. Then ρ = {−1} enters the relations, as for π_4(F_4) in *proofs* §12.
- The next sheaves, π_7(E_6) and π_6(F_4): they need the 3-stem.
