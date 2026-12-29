# G_2, F_4 and E_6 in lower weights

**Ours, and not refereed.** Written in one session of Claude on 2026-12-27 and gone through by a second one. It found one error (the extension in weight 4 of §2 splits), now corrected, and supplied the steps marked (*); the first has read these. No mathematician has read any of it.

Programme 2 of [`homogeneous-spaces-plan.md`](../research/homogeneous-spaces-plan.md), first step. The open point of [`motivic-groups-proofs.md`](motivic-groups-proofs.md) §12 (the middle layers of π_4(F_4) for b ≤ 3) and the part of π_3(G_2) at the prime 3.

**Notation** as there: K_j is Milnor K-theory, π_i(G)_{−b} = π_{i+b,b}(G), char k = 0. (Q̄) means that k contains an algebraically closed field; the groups and maps below are then defined over Q̄, where GW = Z. [A ǀ B] is a non-split extension of B by A. *Divisibility* is the lemma of [`motivic-groups-next-weight.md`](motivic-groups-next-weight.md) §5: under (Q̄), H^{i,j}(F;Z) is divisible for i < j.

## 1. π_4(E_6) in weight 1

Under (Q̄), **π_4(E_6)_{−1} = K_4**.
*Proof.* As in *proofs* §8, π_4(E_6)_{−b} is a quotient of K_{5−b} for b ≥ 1, and the composite K_{5−b} → π_4(E_6)_{−b} → K^Q_{5−b} is ± the natural map. That map was used for 5−b ≤ 3, where it is injective over every field. Under (Q̄) it is injective in every degree: the differentials of the motivic spectral sequence into H^{j,j} have finite order and start at divisible groups. A differential of finite order out of a divisible group is 0, so the sources stay divisible from page to page (*). ∎

## 2. π_4(F_4) in weights 1 to 4

Under (Q̄) and for 1 ≤ b ≤ 4: **π_4(F_4)_{−b} = K_{7−b}/2 ⊕ [K_{5−b}/2 ǀ K_{4−b}/2]** for b ≤ 3, and **K_3/2 ⊕ K_1/2 ⊕ Z/2** for b = 4. The second summand is I^{4−b}/I^{6−b} for all these b (*).

*Proof.* Let E = π_5(S^{9,5})_{−b} = π_5(E_6/F_4)_{−b}. Exactness: 0 → coker(π_5(E_6)_{−b} → E) → π_4(F_4)_{−b} → ker(π_4(E_6)_{−b} → K^MW_{5−b}) → 0.

(i) *The cokernel.* E is the first stem of A⁵∖0, which is stable (Asok–Bachmann–Hopkins, Theorem 7.2.1). For b = 1, where the map to GW is not known to be onto, the layers are those of π_1 of kq (Röndigs–Spitzweck–Østvær, Lemmas 2.30, 2.31) (*). It has the layers K_{7−b}/24 (ν), K_{6−b}/2 (ηη_top), K_{5−b}/2 (η_top) and H^{4−b,5−b}. Let g ∈ π_{9,5}(E_6)(Q̄) be the generator. Its image in π_{9,5}(E_6/F_4)(Q̄) = Z is ±2 (*proofs* §9). So the image of π_5(E_6) contains g∘E = 2E, and the cokernel is a quotient of E/2. H^{4−b,5−b} is divisible, so E/2 is a quotient of the lower part modulo 2. The element ũ of *proofs* §12 kills the layer K_{6−b}/2, up to the lower layer. So the cokernel is a quotient of an extension of K_{5−b}/2 by K_{7−b}/2. By *proofs* §11 (b = 4) and §12 (b ≤ 3; √−1 ∈ k) both inject into π_4(F_4)_{−b}. Under (Q̄) the class ι in §12 there comes from Q̄, a field without higher cohomology, so it is a permanent cycle with all its products (*).

(ii) *The kernel.* π_4(E_6)_{−b} = K_{5−b} (§1), and the map to K^MW_{5−b} is the multiplication by h, K_j = K^MW_j/η → K^MW_j, whose composite with K^MW_j → K_j is 2. As hK^MW_j → K_j is injective under (Q̄) (h[−1] = [(−1)²] = 0), the kernel is the 2-torsion of K_{5−b}, that is {−1}K_{4−b} by the Bockstein sequence, H^{j−1}(F;Z/2) → H^j(F;Z(j)). The Bockstein is injective on H^{j−1}(F;Z/2) = K_{j−1}/2, since H^{j−1,j}(F;Z) is divisible. So the kernel is K_{4−b}/2.

(iii) *The extensions.* Let x ∈ π_{8,4}(F_4)(Q̄) be the element of *proofs* §11 that lifts {−1}. The value over Q̄ in weight 4 is Z/2, so 2x = 0. xη realizes to z_8∘η, the generator of π_9(F_4) = Z/2, so xη is not 0; the value over Q̄ in weight 5 is Z/2·z_9, so xη = z_9. The value over Q̄ in weight 6 is 0, so xη² = 0. So the products of x with symbols form a sheaf with the layers K_{5−b}/2·z_9 and K_{4−b}/2·x. It meets the sum of the lower layer K_{7−b}/2 in 0, as it maps isomorphically onto the quotient by that layer; so it is a complement. For b ≤ 3 its extension does not split: a section would contract to a lift of x killed by η, and lifts of x differ by products of units with z_9 and with the class of the bottom layer, which η cannot turn into z_9. For b = 4 the top layer is the constant sheaf Z/2, and 1 ↦ x is a section, as 2x = 0; it is not compatible with η (*). ∎

*Tests.* Over C: Z/2, 0, 0, 0 for b = 4, 3, 2, 1, that is π_8, π_7, π_6, π_5 of F_4. One contraction takes each value to the next, and b = 4 to K_2/2 ⊕ Z/2 (`mexc_f4_pi4_weight_5`). Away from 6 the rule of [`motivic-groups-odd-primes.md`](motivic-groups-odd-primes.md), whose proof is different, gives 0, and K_4 for §1.

*G_2.* π_4(G_2)[1/3] = π_4(F_4)[1/3] (*proofs* §9), so the same value.

## 3. π_3(G_2)

Under (Q̄):

| b | π_3(G_2)_{−b} |
|---|---|
| 1, 2 | I^{5−b} ⊕ K_{6−b}/3 ⊕ K_{3−b}/3 |
| 3 | I² ⊕ K_3/3 ⊕ μ_3 |
| 4 | I ⊕ K_2/3 |
| 5 | W ⊕ K_1/3 |
| 6 | W ⊕ Z/3 |
| ≥ 7 | W |

*Proof.* (i) Away from 2. The torsor SL_3 → G_2 → Q_6 = S^{6,3} (Asok–Hoyois–Wendt II, arXiv 1704.03657v1, Theorem 2.3.5) gives ∂: ΩS^{6,3} → SL_3. The composite S^{5,3} → ΩS^{6,3} → SL_3 → SL_3/SL_2 = S^{5,3} is defined over Q̄, so an integer. Over C: π_6(S⁶) = π_5(SU(3)) as π_6(G_2) is finite and π_5(G_2) = 0, and π_5(SU(3)) → π_5(S⁵) has index 2 as π_4(S³) = Z/2 and π_4(SU(3)) = 0. So the integer is ±2, and the composite is an equivalence away from 2. Hence, with 2 inverted, SL_3 → S^{5,3} has a section on homotopy sheaves with image im(π_i(S^{5,3}) → π_i(SL_3)), and π_i(SL_3) = im ⊕ π_i(SL_2). By Morel's theorem on the simplicial suspension π_3(S^{5,3}) → π_4(S^{6,3}) is onto, as S^{5,3} is 1-connected, and π_2(S^{5,3}) = π_3(S^{6,3}). So the cokernel of π_4(S^{6,3}) → π_3(SL_3) is π_3(SL_2), the kernel of π_3(S^{6,3}) → π_2(SL_3) is 0, and **π_3(G_2)[1/2] = π_3(SL_2)[1/2]** in every weight b ≥ 0.
(ii) Away from 3 it is I^{5−b} for b ≥ 1, W for b ≥ 5 (*proofs* §9). Under (Q̄) these are killed by 2, as 2 = h = 0 in W.
(iii) By [`motivic-groups-lower-weights.md`](motivic-groups-lower-weights.md) §6 and *proofs* §7, π_3(SL_2)_{−b}[1/2] is killed by 3 for b ≥ 1. So π_3(G_2)_{−b} is torsion, the sum of its parts at 2 and at 3. The layer K_{3−b}/3 is a summand: its generator c in weight 3 has ηc ∈ K_2/3(Q̄) = 0 (*). ∎

*Tests.* Over C: Z/3, 0, Z/2, Z/6, Z/2 for b = 3 to 7: π_6 to π_9 of G_2 are Z/3, 0, Z/2, Z/6; the comparison theorem (*proofs* §13) covers b ≤ 4 only; the agreement for b = 5, 6 is an observation, and so are those for F_4 in §2. Away from 2 the rule at odd primes gives W and K_{6−b}/3 . H^{3−b,4−b}(Z/3), the same.

## 4. What is open

- The extension in the first stem of S^{7,4}, which π_4 of Spin_7 and Spin_9 inherits (§5).

## 5. At the prime 3: π_4(G_2), π_4(Spin_7) and π_4(Spin_9)

Written in one session on 2026-12-27 and gone through by a second one, which supplied the steps marked (*) and the value of Spin_7 in the weights 1 and 2; the first has read these. A third session went through the part on Spin_7 and Spin_9 and supplied the steps marked (**). Under (Q̄), so W[1/2] = 0, unless another field is named. π_4(S^{3,2}) and the second stem of S^{7,4} are those of [`motivic-groups-small-rank.md`](motivic-groups-small-rank.md).

**G_2 with 2 inverted.** Let V = G_2/SL_2; V → S^{6,3} has the fibre SL_3/SL_2 = S^{5,3}. The composite S^{5,3} → ΩS^{6,3} → SL_3 → S^{5,3} has degree ±2 (§3), so with 2 inverted ∂ : ΩS^{6,3} → S^{5,3} has a section s, and (x,v) ↦ s(x)·v is an equivalence S^{5,3} × ΩV → ΩS^{6,3}. All spaces are simply connected or groups, so localization inverts 2 on their homotopy sheaves (Asok–Bachmann–Hopkins, Theorem 2.1.25) (*). The cofibre of S^{5,3} → ΩS^{6,3} is 3-connected with the lowest sheaf K^MW_6, and it is S^{5,3}₊∧ΩV; so V[1/2] is 4-connected and π_5(V)[1/2] = K^MW_6[1/2] (*). From SL_2 → G_2 → V:

K^MW_{6−b}[1/2] –∂→ π_4(SL_2)_{−b}[1/2] → π_4(G_2)_{−b}[1/2] → 0.

π_4(SL_2)_{−b}[1/2] = K_{6−b}/15 ⊕ K_{5−b}/3 ⊕ K_{2−b}/3. ∂ is given by the image of 1, an element of the weight 6 contraction, which is Z/15 = π_10(S³). S^{11,6} → V[1/2] realizes to a generator of π_11(V(C))[1/2], which goes onto Z/15, as π_10(G_2) = 0. So

**π_4(G_2)_{−b}[1/2] = K_{5−b}/3 ⊕ K_{2−b}/3**, and with §2, since π_4(G_2)[1/3] is killed by a power of 2, integrally for b ≥ 1

| b | π_4(G_2)_{−b} | over C |
|---|---|---|
| 1 | K_6/2 ⊕ [K_4/2 ǀ K_3/2] ⊕ K_4/3 ⊕ K_1/3 | |
| 2 | K_5/2 ⊕ [K_3/2 ǀ K_2/2] ⊕ K_3/3 ⊕ Z/3 | π_6(G_2) = Z/3 |
| 3 | K_4/2 ⊕ [K_2/2 ǀ K_1/2] ⊕ K_2/3 | π_7 = 0 |
| 4 | K_3/2 ⊕ K_1/2 ⊕ Z/2 ⊕ K_1/3 | π_8 = Z/2 |
| 5 | K_2/2 ⊕ Z/2 ⊕ μ_3 | π_9 = Z/6 |
| 6 | K_1/2 | π_10 = 0 |
| 7 | Z/2 | torsion of π_11 = Z ⊕ Z/2 |
| ≥ 8 | 0 | |

The rows b ≥ 6 hold over every field of characteristic 0 (*): with 2 inverted the (−1)-part is W ⊗ (π_4(S³) ⊕ π_5(S^{11}))[1/2] = 0 ([`motivic-groups-odd-primes.md`](motivic-groups-odd-primes.md), §4), and the (+1)-part embeds in the value over k(i), where the argument above applies.

**Spin_7 and Spin_9.** Spin_9/Spin_7 = Q_15 = S^{15,8}, for the spin embedding of Spin_7, is 6-connected, so both have the same π_4. *With 2 inverted* (*): Spin_{2n+1}/Spin_{2n−1} fibres over Q_{2n} with the fibre Q_{2n−1}, and S^{2n−1,n} → ΩS^{2n,n} → S^{2n−1,n} has rank ±2, a unit; the suspension is onto on π_i for i ≤ 2n−3, so π_j of the quotient is 0 for j ≤ 2n−2, and 2n−2 ≥ 6 for n ≥ 4 (**). So, for b ≥ 1, π_4(Spin_7)_{−b}[1/2] = π_4(Spin_∞)_{−b}[1/2] = H^{3−b,4−b}[1/2], the layer of K^Q_5 of even weight; the other such layer, H^{−1−b,2−b}, is 0 for b ≥ 1 (**). So the 3-part is H = H^{3−b,4−b}, divisible, and 0 for b ≥ 3.
In G_2 → Spin_7 → S^{7,4} it is an extension 0 → K_{2−b}/3 → H → H → 0, not split, at the prime 3 (**): ∂ maps K_{6−b}/3 ⊂ π_4(S^{7,4})_{−b} isomorphically to the same layer of π_3(G_2)_{−b}, as π_3(Spin_7)_{−b} is K_{4−b} there, and the divisible part goes to 0. So π_4(Spin_7)_{−b} → H is onto. Its kernel is the cokernel of π_5(S^{7,4})_{−b} → π_4(G_2)_{−b} = K_{5−b}/3 ⊕ K_{2−b}/3 and lies in H[3] = K_{2−b}/3, so K_{5−b}/3 dies. The source has the layers K_{5−b}/3 and H^{2−b,4−b}, which have no map to K_{2−b}/3 but 0. A divisible sheaf has no summand K_{2−b}/3.
*Integrally* (*). Let P_b = π_4(S^{7,4})_{−b} modulo K_{6−b}/3, an extension of GW^{4−b}_{5−b} by K_{6−b}/8. The map φ : Q_7 → Spin_7 of `motivic-groups-proofs.md` §9 kills K_{6−b}/3, as H has no torsion constant in weight 6, and composed with Spin_7 → Q_7 it is ±3. With π_4(Spin_7)_{−b} = π_4(F_4)_{−b} ⊕ M, φ gives P_b → M. Away from 3 it is an isomorphism. At 3 it is a map H → M over ±3 on H; on H[3] = K_{2−b}/3 it is an endomorphism of K_{2−b}/3, so 0 or an isomorphism, and 0 would split M → H. So it is an isomorphism there, and P_b → M is one. Hence for all b ≥ 1

**π_4(Spin_7)_{−b} = π_4(Spin_9)_{−b} = (K_{6−b}/8 . GW^{4−b}_{5−b}) ⊕ π_4(F_4)_{−b}.**

Over C, b = 3 to 6: no torsion, (Z/2)², (Z/2)², Z/8, as π_7 to π_10 of Spin(7).

## 6. Weight 0

Written in one session and gone through by another, which confirmed every value, replaced a wrong citation for GW^4_4 by a proof and supplied the steps marked (*).

Under (Q̄). H^{0,2} and H^{−1,2} are uniquely divisible, as their torsion is the image of H^{−1,2}(Q/Z) = 0 and H^{−2,2}(Q/Z) = 0.

| G | π_3(G) | π_4(G) |
|---|---|---|
| E_7, E_8 | H^{0,2} | H^{−1,2} |
| E_6 | H^{0,2} | K_5 ⊕ H^{−1,2} |
| F_4 | I⁵ ⊕ H^{0,2} | K_7/2 ⊕ [K_5/2 ǀ K_4/2] ⊕ H^{−1,2} |
| G_2 | I⁵ ⊕ K_6/3 ⊕ K_3/3 ⊕ H^{0,2} | K_7/2 ⊕ [K_5/2 ǀ K_4/2] ⊕ K_5/3 ⊕ K_2/3 ⊕ H^{−1,2} |
| Spin_7, Spin_9 | I⁵ ⊕ K^MW_4 ⊕ H^{0,2} | (K_6/8 . GW^4_5) ⊕ K_7/2 ⊕ [K_5/2 ǀ K_4/2] |

*Proof.* **A remark on splittings** (S). Let 0 → A → U → D → 0 be exact with D uniquely divisible. (a) If eA = 0, then e : U → U factors through D, and φ/e is a section. (b) If there is c : U → A' whose restriction to A has a kernel of bounded exponent and an image with a cokernel of bounded exponent in A', then U = A + ker c, since c(U)/c(A) is divisible and bounded; ker c is an extension of D by a bounded sheaf and splits by (a). So U = A ⊕ D.
**E_n, π_3.** It is the cokernel M_3 of K^MW_4 → GW^4_4 (*proofs* §8). *That map is injective* (*): let x go to 0. Its image in I⁴ ⊂ W is 0, so x = hy, y ∈ K_4. The forgetful map to K^Q_4 gives 2y = 0, so y ∈ {−1}K_3 and x = 0, as h[−1] = 0. *Its cokernel is H^{0,2}* (*): let D be the cofibre of kq → KQ. Its slices are the Σ^{2i+q,q}HZ/2 with i < 0 and the Σ^{2q,q}HZ with q < 0 even. By Röndigs–Østvær (arXiv 1311.5833v2, Theorem 5.5) the first differential has the component τ from the summand i to i − 1 for i odd, and none for i even. So the summands with i < 0 cancel in pairs in the stems 0, 1, 2 of weight −4. What is left there is H^{0,2}, H^{−1,2}, H^{−2,2}, which support no differential, as they are divisible.
**E_7, E_8, π_4.** By *proofs* §8, and as π_4(X) = K^MW_4 → GW^4_4 is injective in weight 0 too, it is the cokernel M_4 of π_5(X) → GW^4_5, and M_4 has the contraction 0. On S^{8,4} the map is the unit map of KQ, whose image is that of π_1(kq) (Röndigs–Spitzweck–Østvær); the cokernel of π_1(kq) → π_1(KQ) in weight −4 is that part of D, H^{−1,2}, which goes to 0 in K^MW_4 by the injectivity above (*). As π_4(X) = K^MW_4, the 5-cells of X are attached trivially, so π_5(X) is generated by π_5(S^{8,4}) and copies of K^MW_5, and Hom(K^MW_5, M_4) = (M_4)_{−5} = 0 (*). So M_4 = H^{−1,2}.
**E_6, π_4.** E_7/E_6 is 4-connected with π_5 = K^MW_5, so π_4(E_6) is an extension of H^{−1,2} by a quotient of K^MW_5·g. As in §1 the latter is K_5: ηg = 0, and K_5 → K^Q_5 is injective. The projection c of K^Q_5 to K_5 by the Chern class is ±4! on K_5. So (S)(b) applies.
**F_4.** π_4(E_6) → π_4(E_6/F_4) = K^MW_5 is h on K_5 (§2). On H^{−1,2} it is 0: let σ be the outer automorphism of E_6 with the fixed group F_4. x ↦ xσ(x)^{−1} factors as E_6 → E_6/F_4 → E_6 and is 1 − σ on homotopy sheaves. σ preserves H^{−1,2}, the largest uniquely divisible part of ker c, as c∘σ = −c. It acts trivially on it, since H^{−1,2} → π_4(E_7) is an isomorphism and σ is induced by conjugation with a rational point of E_7, which is A¹-connected: a lift of w_0(E_7) = −1, corrected in E_6; the remaining torus element lifts, as the root lattice of E_6 is saturated in the weight lattice of E_7 (*). So the image of H^{−1,2} in K^MW_5 lies in the kernel of K^MW_5 → π_4(E_6), ι ↦ ±g, which is I⁶; this has exponent 2, and a divisible subsheaf of it is 0. So the cokernel is I⁵ and the kernel K_4/2 ⊕ H^{−1,2}. π_3(F_4) is an extension of H^{0,2} by I⁵, and 2I⁵ = 0, so (S)(a). For π_4 the cokernel of π_5(E_6) → π_5(S^{9,5}) is found as in §2 (i) with b = 0, H^{4,5} being divisible; the incoming differentials are those of *proofs* §12, as π_10 and π_4 to π_7 of F_4 are 0 and π_3 is too far away. Then §2 (iii) and (S)(a).
**G_2.** Away from 3 it is F_4 for i ≤ 5. Away from 2: π_3 by §3 (i) and π_3(SL_2) in weight 0; π_4 by §5 and π_4(SL_2) in weight 0 ([`motivic-groups-small-rank.md`](motivic-groups-small-rank.md) §9). So the torsion T is bounded. Q = π/T is torsion-free, and Q[1/2] and Q[1/3] are uniquely divisible, so Q = Q[1/3] is H^{0,2} or H^{−1,2}, and (S)(a) applies (*).
**Spin_7, Spin_9, π_3.** *Proofs* §2 gives an extension of GW^4_4 by I⁵; for b = 0 the vanishing of φ : GW^4_5 → I⁵ needs a word (*): φ kills every image of K^MW_j, j ≥ 1, as φ_{−j} = 0; the quotient of GW^4_5 by these images is divisible, and 2I⁵ = 0. S^{7,4} splits off the subsheaf K^MW_4 of GW^4_4. The quotient H^{0,2} splits off by (S)(b), with c the Chern class c_4 on K^Q_4, which is ±6 times the rank on K^MW_4.
**Spin_7, Spin_9, π_4.** As in §5, π_4(Spin_7) = P_0 ⊕ π_4(F_4), P_0 = π_4(S^{7,4})/(K_6/3), an extension of G' by K_6/8, where G' is the image of f_0KQ in GW^4_5. At the prime 3 the sheaf H of §5 is now H^{3,4} ⊕ H^{−1,2}, and the second summand is that of π_4(F_4). It injects, as c_2 of the 8-dimensional representation, restricted to SL_2, is a non-zero multiple on it, so π_5(S^{7,4}) does not hit it (*). There is one H^{−1,2} in the value; it comes from F_4, and the table writes it inside GW^4_5. And G' = π_1(kq) injects in GW^4_5, as the next term H^{−2,2} of D is uniquely divisible (*), and GW^4_5 = G' ⊕ H^{−1,2}: an integral polynomial in an Adams operation splits H^{−1,2} off K^Q_5, and hyperbolic after forgetful is 2 on it. ∎

*Tests.* Rationally G_2 has the degrees 2, 6, F_4 2, 6, 8, 12, E_6 2, 5, 6, …, E_7 2, 6, …, E_8 2, 8, …, Spin_7 2, 4, 6. The degree d gives H^{2d−1−i,d} in π_i: H^{0,2} and H^{−1,2} for d = 2, K_4 and H^{3,4} for d = 4, K_5 in π_4 for d = 5. All agree. One contraction gives the values in weight 1. SL_3 → G_2 → S^{6,3} with the values of SL_3 and S^{6,3} gives the same layers (*).

## 7. π_4(Spin_10)

Written in one session and gone through by another, which confirmed every step and supplied those marked (*).

Under (Q̄), for 0 ≤ b ≤ 5: **π_4(Spin_10)_{−b} is an extension of GW^{4−b}_{5−b} by D'_b, and D'_b is an extension of K_{5−b} by K_{6−b}/4.** D' has the generators g in weight 5 and δ in weight 6 with ηδ = 0, 4δ = 0 and ηg = 2δ; so the second extension does not split for b ≤ 4.

*Proof.* Spin_12/Spin_10 is 4-connected, so π_4(Spin_10) → π_4(Spin_12) = GW^4_5 is onto as a map of sheaves, hence in every weight (*). D' = ker(π_4(Spin_10) → GW^4_5) is generated by g and δ, with yηg = −2δ, y odd (*proofs* §3 with m = 5). It is 0 in weight 7 and Z/4 in weight 6 (the case m = 5 there), so ηδ = 0, and δ·K^MW_{6−b} is a quotient of K_{6−b}/4. In SL_6 ⊂ E_6 the class δ dies, and g·K^MW_{5−b} goes onto K_{5−b} ⊂ π_4(E_6)_{−b} (§1, §6). An element αg + βδ in the kernel has α ∈ ηK^MW_{6−b}, so it lies in δ·K_{6−b}/4. It remains to see that K_{6−b}/4 injects.
Spin_10/Spin_9 = Q_9 = S^{9,5}. The kernel of π_4(Spin_9)_{−b} → π_4(Spin_10)_{−b} is the image of ∂ on E = π_5(S^{9,5})_{−b}, the sheaf of §2. ∂ factors through E/2, as g goes to ±2 in π_{9,5}(S^{9,5})(Q̄) = Z; E/2 is generated by ν, ηη_top and η_top. By §5 and §6, π_4(Spin_9)_{−b} = (K_{6−b}/8·c . GW^{4−b}_{5−b}) ⊕ π_4(F_4)_{−b}, for b = 0 with G' of §6 in place of GW^4_5, as H^{−1,2} is in π_4(F_4) (*). Here c is the image of ν under φ : Q_7 → Spin_9, in weight 6. It goes to 0 in π_4(F_4), as Q_7 → Spin_9 → F_4 lies in π_3(F_4)_{−4}(Q̄) = I(Q̄) = 0 (*). Followed by the projection to π_4(F_4), ∂ is the boundary of E_6/F_4 (as Spin_9 = Spin_10 ∩ F_4 and Q_9 → E_6/F_4 is an isomorphism in this range); so it is injective on K_{7−b}/2·ν and, modulo it, on K_{5−b}/2·η_top, and 0 on ηη_top modulo K_{7−b}/2. In weight 6, over Q̄, c generates Z/8 = π_10(Spin(9)), which goes onto π_10(Spin(10)) = Z/4; so ∂(ηη_top) = 4c exactly, as π_4(F_4)_{−6}(Q̄) = 0 and GW^{−2}_{−1} = 0, and δ is ± the image of c. ∂ is linear over symbols. If ∂(αν + βηη_top + γη_top) is in K_{6−b}·c, the projection to π_4(F_4) puts γη_top into the layer of ηη_top, and then α ∈ 2K_{7−b}; so the element is in 4K_{6−b}·c (*). So K_{6−b}/4·c injects. ∎

*Tests.* Over C: b = 6: Z/4 = π_10(Spin(10)); b = 5: Z ⊕ Z/2 = π_9; b = 4: Z/2 = π_8, modulo K_1(C) = C^×. The image in π_4(E_6) is K_{5−b} ⊕ H^{−1−b,2−b}, the value of §6. Rationally Spin_10 has the degrees 2, 4, 5, 6, 8: H^{−1,2}, H^{3,4} (in GW^4_5) and K_5.
