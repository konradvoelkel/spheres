# G_2, F_4 and E_6 in lower weights

**Ours, and not refereed.** Written in one session of Claude on 2026-12-27 and gone through by a second one. It found one error (the extension in weight 4 of §2 splits), now corrected, and supplied the steps marked (*); the first has read these. No mathematician has read any of it.

Programme 2 of [`homogeneous-spaces-plan.md`](homogeneous-spaces-plan.md), first step. The open point of [`motivic-groups-proofs.md`](motivic-groups-proofs.md) §12 (the middle layers of π_4(F_4) for b ≤ 3) and the part of π_3(G_2) at the prime 3.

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

- π_4(F_4) and π_3(F_4) in weight 0.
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
