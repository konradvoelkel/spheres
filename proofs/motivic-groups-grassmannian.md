# E_6, E_7 and E_8 by the affine Grassmannian

**Ours, and not refereed.** Written in one session of Claude on 2026-12-27 and gone through step by step in another, which confirmed both theorems, replaced the argument for π_6(E_8/E_7) and supplied the steps marked (*). No mathematician has read it. Notation of [`motivic-groups-proofs.md`](motivic-groups-proofs.md). k is a perfect field (finite ones included: Bachmann asks for an infinite field only for affine representability, which Asok–Hoyois–Wendt III, Theorem 2.4, gives over every field), G a split, simple, simply connected group with a simply laced root system of rank ≥ 2. H^{i,2} = H^i(–; Z(2)).

## 1. The results

**Theorem 1.** For i ≤ 6: π_i(E_8) = H^{3−i,2}, over every perfect field. That is π_1 = K_2 (K^M_2), π_2 = K_3^ind, and H^{0,2}, H^{−1,2}, H^{−2,2}, H^{−3,2} for i = 3, …, 6. In weight 1 only K_1 in degree 1 is left, in weight 2 only Z, and all higher contractions are 0.

**Theorem 2.** π_i(E_7) = H^{3−i,2} for i ≤ 4, over the same fields, and π_5(E_7)_{−b} = K^MW_{6−b} for b ≥ 1. In characteristic 0 there is an exact sequence 0 → K^MW_6 → π_5(E_7) → H^{−2,2} → 0.

Both are the unstable motivic form of a classical fact: the map E_8 → K(Z,3) is an equivalence up to degree 14, and π_11(E_7) = Z is the first group after π_3.

## 2. Weight 0

*The class c (*).* K(Z(2),4) → K(K_2,2) has a 2-connected fibre with the homotopy sheaves H^{4−j,2}, j ≥ 3. Their contractions are 0, so by the first two steps of the next proof they have no cohomology on BG in positive degrees, and [BG, K(Z(2),4)] = H²(BG,K_2) = Hom(K_2,K_2). Let c : BG → K(Z(2),4) correspond to the identity, let BE be its fibre and E = ΩBE the fibre of G → K(Z(2),3). π_1(BE) = 0.

**Lemma A.** If the first sheaf π_i(E) that is not 0 is M, then M_{−1} ≠ 0. *Proof.* Suppose M_{−1} = 0. Then H^j(X,M) = 0 for j > 0 and X smooth, by the Rost–Schmid complex, and M(X) = M(U) for U ⊂ X open and dense. BG is the colimit of the G^n, which are rational, so H^0(G^n,M) = M(k), a constant cosimplicial group, and H^j(BG,M) = 0 for j > 0 (*). K(M,j) is null for S^{4,2}, as M_{−2} = 0, and K(Z(2),4) is in O(S^{4,2}), the class built from S^{4,2} by colimits and extensions (Asok–Bachmann–Hopkins, Remark 3.3.9, k perfect); so H^j(K(Z(2),4),M) = 0 for j > 0. The first stage of the Moore–Postnikov tower of c is a K(M,i+1)-fibration over the 1-connected K(Z(2),4), with a class in H^{i+2}(K(Z(2),4),M) = 0. So it is a product, and BG → K(M,i+1) is null, but on π_{i+1}(BE) it is the identity of M (*). So M = 0. ∎

So it is enough to know the first contraction of E.

## 3. Weight 1 and more

By Bachmann (arXiv 1801.08471v3, Theorem 20) Ω_{G_m}G ≃ Gr_G. And Ω_{G_m}K(Z(2),3) = K(Z(1),2) = P^∞. So T := Ω_{G_m}E is the fibre of Gr_G → P^∞, the G_m-torsor of a line bundle L on Gr_G, and π_i(E)_{−1} = π_i(T).

*L is the generator.* On π_1 the map is the contraction of the identity of K_2. So L generates Pic(Gr_G) = Hom(π_1(Gr_G),G_m) = Hom(K_1,G_m) = Z, and Pic(Gr_G) = Pic(P^1) for the Schubert curve P^1, as the other cells S^{2j,j}, j ≥ 2, have no cohomology with values in G_m in degrees 1 and 2 (*). So L has degree ±1 on P^1.

*Cells.* Gr_G is the union of the open sets U_j of the opposite (Birkhoff) strata S^v of codimension ≤ j, where v runs through the minimal representatives of W_aff/W. S^v ≅ U^− ∩ vL^{<0}Gv^{−1} for the unipotent radical U^− of the opposite Iwahori group, and the rotation t^{−1} ↦ λ^N t^{−1}, N large, combined with a regular cocharacter, contracts it (*). The translate V of the big cell by v is S^v × A^{ℓ(v)}; a torus contracts it to v, so it meets only the S^w with w ≤ v, and V ∩ U_{j−1} = S^v × (A^j∖0) (*). So by Zariski excision, which holds for presheaves on smooth schemes and needs no smoothness of Gr_G, U_j/U_{j−1} is the wedge of the S^{2j,j} over the v of length j; and T|U_j / T|U_{j−1} is the wedge of the (G_m)_+ ∧ S^{2j,j}.

*Projective spaces.* A path s_0, s_1, …, s_{r−1} of simple reflections in the affine Dynkin diagram, of r nodes, starting at the affine node, gives a subgroup of type A_r and P^r ⊂ Gr_G, on which L is O(±1). T restricted to P^r is A^{r+1}∖0. If there is one v of each length ≤ r, then P^r, a Schubert variety, meets only the S^w with w ≤ v_r, so P^r ⊂ U_r, and P^r ∩ V is the standard chart A^{r−j} × A^j. So P^r → U_r is an equivalence, step by step by the gluing lemma (*).

*Conclusion.* Let the lengths ≤ r have one v each, and let the path have an extension to r + 1 nodes. Then T|U_r = A^{r+1}∖0 is (r−1)-connected, T/T|U_r is r-connected, so, as T|U_j is simply connected for j ≥ r (r ≥ 2), T is (r−1)-connected and π_r(A^{r+1}∖0) → π_r(T) is onto. This map factors through A^{r+2}∖0, which is r-connected. So **T is r-connected**.

- E_8: the affine diagram is T_{2,3,6}, with the affine node at the end of the long arm. The number of v of length j is the coefficient of t^j in ∏ 1/(1 − t^e) over the exponents e = 1, 7, 11, 13, …: one for j ≤ 6, two for j = 7. So r = 6, and the path extends to 8 nodes.
- E_7: T_{2,4,4}, exponents 1, 5, 7, …: r = 4, and the path extends to 7 nodes.
- E_6: T_{3,3,3}, exponents 1, 4, 5, …: r = 3, and the path extends to 5 nodes.

So π_i(E)_{−1} = 0 for i ≤ r, and by Lemma A π_i(E) = 0 for i ≤ r: **π_i(G) = H^{3−i,2} for i ≤ r**, r = 6, 4, 3 for E_8, E_7, E_6. This is Theorem 1 and the first part of Theorem 2. ∎

## 4. π_5(E_7)

*E_8/E_7 is 5-connected and π_6 = K^MW_6 (*).* E_8/E_7 is, up to an affine bundle, the orbit X of the highest root vector. Its strata are indexed by the roots by height, with the edges given by simple roots, all of multiplicity 1: one in each codimension ≤ 5; b and a in codimension 6; a+b and a' in codimension 7, with the edges a → a', a → a+b, b → a+b. Let W be the union of the strata of codimension ≤ 5, a and a'. It is open, as a' covers only a, and W ≃ A^8∖0 (a path of type A_7), so W is 6-connected. The strata b and a+b form a closed smooth Z of codimension 6 in the open set of the strata of codimension ≤ 7, with Z ≃ A²∖0. Its normal bundle is trivial, after pulling back to an affine bundle over Z that is an affine scheme, which does not change the Thom space, as [S^{3,2}, BGL_6] = π_0(GL_6)_{−2} = (G_m)_{−2} = 0. So up to 7-connected quotients X/W is S^{12,6} ∧ (A²∖0)_+ = S^{12,6} ∨ S^{15,8}, and π_6(X) = K^MW_6.

The sequence is π_6(E_8) → π_6(E_8/E_7) → π_5(E_7) → π_5(E_8) → 0, that is H^{−3,2} → K^MW_6 → π_5(E_7) → H^{−2,2} → 0. As (H^{−3,2})_{−1} = 0, the values in weights b ≥ 1 follow.

*Weight 0, characteristic 0.* Let N be the image of the first map. H^{−3,2} is uniquely divisible, as H^{−4} and H^{−3} with coefficients in Z/n(2) are 0, so N is divisible. The representation E_7 → SL_56 and the Chern class c_6 give K^MW_6 → π_5(E_7) → K^Q_6 → K_6, a multiple d of the projection. d ≠ 0 (*): on SL_8 → E_7 (kernel μ_2) the representation is Λ² + Λ²*, whose ch_6 has the primitive coefficient 2(8 − 2^5) = −48, so tr x^6 is indecomposable; and the generator realizes to one of π_12(E_8/E_7(C)) = π_11(E_7(C)) = Z. Let N̄ be the image of N in K_6. N goes to 0 in π_5(E_7), so dN̄ = 0; N̄ is divisible, so N̄ = dN̄ = 0. So N ⊂ I^7, and it is divisible; as 2I^n ⊂ I^{n+1}, N ⊂ ∩I^n = 0. ∎

*Tests.* Over C: π_11(E_7) = Z in weight 6, π_10(E_7) = 0 in weight 5 modulo K_1(C). Weight 1 by the method of §3: T has for E_7 two cells of dimension 5, which leaves K^MW_5 in π_5(T), up to K^MW_6-terms that the cells of dimension 6 kill; that is the contraction of K^MW_6. π_3 and π_4 agree with `motivic-groups-proofs.md` §8 and `motivic-groups-exceptional-lower.md` §6, which used Spin groups, GW^4_4 and the slices of KQ, and needed (Q̄) for π_4. In particular coker(K^MW_4 → GW^4_4) = H^{0,2} over every perfect field of characteristic ≠ 2, where π_3(E_8) is this cokernel.

## 5. π_4(E_6)

**Corollary.** In characteristic 0, π_4(E_6) = K_5 ⊕ H^{−1,2}, and π_4(E_6)_{−b} = K_{5−b} for all b ≥ 1. (`motivic-groups-proofs.md` §8 has b ≥ 2; `motivic-groups-exceptional-lower.md` has b = 0, 1 under (Q̄).)

*Proof.* The argument of §4 for E_8/E_7 works for E_7/E_6: 56 weights, one stratum in each codimension ≤ 4, then a and b in codimension 5, a+b and a' in codimension 6, W ≃ A^7∖0 (a path of type A_6), X/W = S^{10,5} ∨ S^{13,7} up to 6-connected quotients. So E_7/E_6 is 4-connected with π_5 = K^MW_5·g (*). As π_4(E_7) = H^{−1,2} by §3, π_4(E_6) is an extension of H^{−1,2} by C = coker(π_5(E_7) → K^MW_5).

*ηg goes to 0 in C.* The composite K^MW_6 → π_5(E_7) → K^MW_5 is wη with w ∈ W(k), and w comes from W(Q). In weight 6 C is 0 (`motivic-groups-proofs.md` §8), so w is a unit. It can also be seen on the real points (*): Z = π_5(SU(8)) → π_5(SU(8)/Sp(4)) = Z has the cokernel π_4(Sp(4)) = Z/2, and η has degree ±2 there, so w has signature ±1.

So C is a quotient of K^MW_5/η = K_5. As (H^{−2,2})_{−1} = 0, C_{−b} = K_{5−b} for b ≥ 1. The kernel R of K_5 → C is the image of π_5(E_7), and Hom(K^MW_6,K^MW_5) = W·η, so it is a quotient of H^{−2,2}, hence divisible. The 27-dimensional representation, followed by c_5, is ±4! on K_5, so 4!R = 0 and R = 0.

*Splitting (*).* c_5 gives a map π_4(E_6) → K_5 that is ±4! on K_5, and H^{−1,2} is uniquely divisible; so the class of the extension is killed by 4! and multiplication by 4! is invertible on Ext(H^{−1,2}, K_5). So it is 0. ∎

## 6. π_7(E_8)

**Theorem 3.** Over a perfect field π_7(E_8)_{−b} = K^MW_{8−b} for b ≥ 1. Over C weight 8 is π_15(E_8) = Z.

*Proof.* Call the nodes of the affine diagram of E_8 along the long arm 0, 1, 2, 3, 4, then the branch node c, then b on the arm of length 1 and d, d' on the arm of length 2. In length 7 there are the two elements v_b and v_d, that end with b or d; in length 8 also two, v_{bd} and v_{dd'}. Let W be the union of the strata of length ≤ 6, of v_d and of v_{dd'}. Its complement in U_8 consists of the strata of v_b and v_{bd}; it is closed in U_8, since v_{bd} covers v_b and v_d and v_{dd'} covers only v_d. The path 0, …, c, d, d' has 8 nodes and gives P^8 ⊂ Gr, the Schubert variety of v_{dd'}, which meets only this chain, so P^8 ⊂ W, and as in §3 P^8 → W is an equivalence, so T|W ≃ A^9∖0 is 7-connected.

The two strata of the complement form Z, an orbit of the opposite parahoric subgroup of the node d. So Z ≃ P^1 (the d-curve through v_b), and L has degree ±1 on the curve, as v_{bd} covers v_b with multiplicity 1. So T|Z ≃ A²∖0. Let Y be the orbit of v_b under the parahoric subgroup of the node d (*). It is smooth of dimension 8, open in the Schubert variety of v_{bd}, and meets Z transversally in the d-curve P^1, with Y∖P^1 = Y ∩ W. In the charts V of v_b and v_{bd} it is the slice, so by the gluing lemma, stratum by stratum, T|Y / T|(Y ∩ W) → T|U_8 / T|W is an equivalence. The left side is, by purity for the smooth T|Y, the Thom space of a bundle of rank 7 on T|P^1 = A²∖0. The bundle is trivial, as [S^{3,2}, BGL_7] = 0 (after pulling back to an affine scheme, as in §4), so T|U_8 / T|W = S^{14,7} ∧ (A²∖0)_+ = S^{14,7} ∨ S^{17,9}. The strata of length ≥ 9 change nothing in degrees ≤ 7. As T|W is 7-connected and everything is simply connected, π_7(T) = π_7(S^{14,7} ∨ S^{17,9}) = K^MW_7.

So π_7(E)_{−1} = K^MW_7. In the sequence of E → E_8 → K(Z(2),3) the sheaves H^{−4,2} and H^{−5,2} have contraction 0, so π_7(E_8)_{−b} = π_7(E)_{−b} = K^MW_{8−b} for b ≥ 1. ∎

*Tests.* Over C: weight 7 is K_1(C), which is 0 modulo divisible groups, as π_14(E_8) = 0; weights 9 and 10 are W(C) = Z/2, as π_16 = π_17 = Z/2. Over R: π_7 of the maximal compact subgroup Spin(16)/μ_2 of E_8(R) is Z, the signature of GW in weight 8 and of W in weights ≥ 9. The same argument for E_7 (branch node after 0, a, a'; r = 4) gives π_5(T) = K^MW_5, which is §4. For E_6 (r = 3) there are three elements of length 5, not two. The third adds a relation S^{9,5} → S^{8,4}, which is η up to a unit, as the normal bundle has the degrees −4 and −3 on the two curves through the stratum that is left (*); and indeed π_4(E_6)_{−1} = K_4 = K^MW_4/η by §5.

## 7. π_6(E_7) and π_5(E_6) in positive weights

k has characteristic 0. S_n is the sheaf in weight n of the first stable stem: π_{p−q+1}(S^{p,q}) = S_q in the stable range. S_n = K_{2+n}/24·ν . R_n, where R_n is the first stem of kq (Röndigs–Spitzweck–Østvær, Theorem 1.1); for n < 4 it is GW^n_{n+1} (Theorem 2.32 there). The second session corrected the draft of this section: the layer H^{4−b,5−b} and the name of the extension in Theorem 5 are its work.

**Theorem 4.** π_6(E_7)_{−b} = R_{6−b} for b ≥ 1. So it is GW^{6−b}_{7−b} for 3 ≤ b ≤ 7, that is K_1/2 ⊕ Z/2 in weight 6 and Z/2 in weight 7, and 0 for b ≥ 8. Over fields that contain an algebraically closed subfield it is, for b = 1, 2, an extension of H^{5−b,6−b} by K^MW_{6−b}/(2,η²), with the layers K_{7−b}/2 and K_{6−b}/2.

*Proof.* X = E_8/E_7. As π_6(E_8)_{−b} = 0, π_6(E_7)_{−b} is the cokernel of π_7(E_8)_{−b} → π_7(X)_{−b}. By §4 the strata of X of codimension ≤ 7 give S^{12,6} and two spheres S^{15,8}, one from W (a') and one from Z (a+b). The two strata of codimension 8 give two relations S^{15,8}; the covers are a' → c, a+b → c, a+b → c', all of multiplicity 1, so the matrix is triangular with units, and both S^{15,8} cancel, whatever the components in S^{12,6} are. The other cells of codimension 8, S^{17,9}, give relations in (S_6)_{−9} = 0. S^{12,6} is stable in this degree (Asok–Bachmann–Hopkins, Theorem 6.3.3), so π_7(X) = S_6. π_7(E_8)_{−b} = K^MW_{8−b} is generated by a class of weight 8, which goes to uν in (S_6)_{−8} = Z/24·ν. As π_14(E_7) = 0 classically, u is a unit, and the image is K_{8−b}/24·ν. The layers of R_n are in Lemmas 2.30 and 2.31 of Röndigs–Spitzweck–Østvær; the differential into K_n/2 has its image in the multiples of {−1}², which are 0 if −1 is a square. ∎

**Theorem 5.** For b ≥ 1 there is an exact sequence 0 → S_{5−b}/ηS_{6−b} → π_5(E_6)_{−b} → 2K_{6−b} → 0. Over fields that contain an algebraically closed subfield π_5(E_6)_{−b} has the layers K_{7−b}/12·ν, K_{6−b}·σ and H^{4−b,5−b}; the first two form the pushout of K_{7−b}/2 → K^MW_{6−b}/η² → K_{6−b} along 6 : K_{7−b}/2 → K_{7−b}/12, so ησ = 6ν. In detail: K_1/12 ⊕ Z in weight 6 and Z/12 in weight 7, both over every k, 0 for b ≥ 8, and [K_{7−b}/12 ǀ K_{6−b}], not split, for b = 4, 5.

*Proof.* Y = E_7/E_6. By §5 π_5(E_7)_{−b} → π_5(Y)_{−b} is a unit times η : K^MW_{6−b} → K^MW_{5−b}, with the kernel hK^MW_{6−b} = 2K_{6−b}. As for X, π_6(Y) = π_6(S^{10,5}) = S_5. The generator S^{11,6} → E_7 → Y is a unit times η, and on π_6 the map S^{11,6} → E_7 is S_6 → R_6, which is onto in weights b ≥ 1. So π_6(E_7) has the image ηS_6. This is the exact sequence.

*S_5/ηS_6.* The generators are ν, η_top and lifts of H^{4,5}, with η²η_top = 12ν and ην = 0. So 12ν·K_7 and ηη_top·K_6 go to 0. The η_top-layer is K_{5−b}/2 modulo the x with {−1}x = 0, by the cofibre sequence kq → kgl → Σ^{2,1}kq (Röndigs–Spitzweck–Østvær, Theorem 2.1) and η_top ↦ {−1} (*); it is {−1}K_{5−b}, the 2-torsion of K_{6−b}.

*The extension (*).* Let σ in weight 6 lift h times the generator of π_5(E_7). Then σ[−1] ∈ ⟨η,h,[−1]⟩ is η_top modulo ν, so σ·K^MW_{6−b} modulo ν is K_{6−b}, with 0 → {−1}K_{5−b} → K_{6−b} → 2K_{6−b} → 0. And ησ ∈ ⟨η,h,η⟩ = 6ν modulo 12ν: these are constants in Z/24·ν, which the complex points detect, and there ⟨η,2,η⟩ = {2ν, 6ν} at the prime 2 (`web/content/essays/toda-brackets.md`). H^{4−b,5−b} = 0 for b ≥ 4. ∎

*Tests.* Over C: π_12(E_6) = Z/12 in weight 7; π_11(E_6) = Z, of index 2 in π_11(E_7), in weight 6; in weight 5 K_1(C), which is divisible, as π_10(E_6) = 0. π_12, π_13, π_14 of E_7 are Z/2, Z/2, 0 in weights 6, 7, 8. The degree 5 of E_6 gives the layer H^{4−b,5−b}. How this layer is attached in weights 1 to 3, and H^{5−b,6−b} in π_6(E_7), was open here; both split off ([`motivic-groups-e6-f4-next.md`](motivic-groups-e6-f4-next.md) §3).
