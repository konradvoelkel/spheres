# E_8 and E_7 by the affine Grassmannian

**Ours, and not refereed.** Written in one session of Claude on 2026-12-27 and gone through step by step in another, which confirmed both theorems, replaced the argument for π_6(E_8/E_7) and supplied the steps marked (*). No mathematician has read it. Notation of [`motivic-groups-proofs.md`](motivic-groups-proofs.md). k is an infinite perfect field, G a split, simple, simply connected group with a simply laced root system of rank ≥ 2. H^{i,2} = H^i(–; Z(2)).

## 1. The results

**Theorem 1.** For i ≤ 6: π_i(E_8) = H^{3−i,2}, over every infinite perfect field. That is π_1 = K_2 (K^M_2), π_2 = K_3^ind, and H^{0,2}, H^{−1,2}, H^{−2,2}, H^{−3,2} for i = 3, …, 6. In weight 1 only K_1 in degree 1 is left, in weight 2 only Z, and all higher contractions are 0.

**Theorem 2.** π_i(E_7) = H^{3−i,2} for i ≤ 4, over the same fields, and π_5(E_7)_{−b} = K^MW_{6−b} for b ≥ 1. In characteristic 0 there is an exact sequence 0 → K^MW_6 → π_5(E_7) → H^{−2,2} → 0.

Both are the unstable motivic form of a classical fact: the map E_8 → K(Z,3) is an equivalence up to degree 14, and π_11(E_7) = Z is the first group after π_3.

## 2. Weight 0

*The class c (*).* K(Z(2),4) → K(K_2,2) has a 2-connected fibre with the homotopy sheaves H^{4−j,2}, j ≥ 3. Their contractions are 0, so by the first two steps of the next proof they have no cohomology on BG in positive degrees, and [BG, K(Z(2),4)] = H²(BG,K_2) = Hom(K_2,K_2). Let c : BG → K(Z(2),4) correspond to the identity, let BE be its fibre and E = ΩBE the fibre of G → K(Z(2),3). π_1(BE) = 0.

**Lemma A.** If the first sheaf π_i(E) that is not 0 is M, then M_{−1} ≠ 0. *Proof.* Suppose M_{−1} = 0. Then H^j(X,M) = 0 for j > 0 and X smooth, by the Rost–Schmid complex, and M(X) = M(U) for U ⊂ X open and dense. BG is the colimit of the G^n, which are rational, so H^0(G^n,M) = M(k), a constant cosimplicial group, and H^j(BG,M) = 0 for j > 0 (*). K(M,j) is null for S^{4,2}, as M_{−2} = 0, and K(Z(2),4) is in O(S^{4,2}), the class built from S^{4,2} by colimits and extensions (Asok–Bachmann–Hopkins, Remark 3.3.9, k perfect); so H^j(K(Z(2),4),M) = 0 for j > 0. The first stage of the Moore–Postnikov tower of c is a K(M,i+1)-fibration over the 1-connected K(Z(2),4), with a class in H^{i+2}(K(Z(2),4),M) = 0. So it is a product, and BG → K(M,i+1) is null, but on π_{i+1}(BE) it is the identity of M (*). So M = 0. ∎

So it is enough to know the first contraction of E.

## 3. Weight 1 and more

By Bachmann (arXiv 1801.08471v3, Theorem 20) Ω_{G_m}G ≃ Gr_G. And Ω_{G_m}K(Z(2),3) = K(Z(1),2) = P^∞. So T := Ω_{G_m}E is the fibre of Gr_G → P^∞, the G_m-torsor of a line bundle L on Gr_G, and π_i(E)_{−1} = π_i(T).

*L is the generator.* On π_1 the map is the contraction of the identity of K_2. So L generates Pic(Gr_G) = Hom(π_1(Gr_G),G_m) = Hom(K_1,G_m) = Z, and Pic(Gr_G) = Pic(P^1) for the Schubert curve P^1, as the other cells S^{2j,j}, j ≥ 2, have no cohomology with values in G_m in degrees 1 and 2 (*). So L has degree ±1 on P^1.

*Cells.* Gr_G is the union of the open sets U_j of the opposite (Birkhoff) strata S^v of codimension ≤ j, where v runs through the minimal representatives of W_aff/W. S^v = U^− ∩ vL^{<0}Gv^{−1} for the unipotent radical U^− of the opposite Iwahori group, and the rotation t^{−1} ↦ λ^N t^{−1}, N large, combined with a regular cocharacter, contracts it (*). The translate V of the big cell by v is S^v × A^{ℓ(v)}; a torus contracts it to v, so it meets only the S^w with w ≤ v, and V ∩ U_{j−1} = S^v × (A^j∖0) (*). So by Zariski excision, which holds for presheaves on smooth schemes and needs no smoothness of Gr_G, U_j/U_{j−1} is the wedge of the S^{2j,j} over the v of length j; and T|U_j / T|U_{j−1} is the wedge of the (G_m)_+ ∧ S^{2j,j}.

*Projective spaces.* A path s_0, s_1, …, s_{r−1} of simple reflections in the affine Dynkin diagram, of r nodes, starting at the affine node, gives a subgroup of type A_r and P^r ⊂ Gr_G, on which L is O(±1). T restricted to P^r is A^{r+1}∖0. If there is one v of each length ≤ r, then P^r, a Schubert variety, meets only the S^w with w ≤ v_r, so P^r ⊂ U_r, and P^r ∩ V is the standard chart A^{r−j} × A^j. So P^r → U_r is an equivalence, step by step by the gluing lemma (*).

*Conclusion.* Let the lengths ≤ r have one v each, and let the path have an extension to r + 1 nodes. Then T|U_r = A^{r+1}∖0 is (r−1)-connected, T/T|U_r is r-connected, so, as all T|U_j are simply connected (r ≥ 2), T is (r−1)-connected and π_r(A^{r+1}∖0) → π_r(T) is onto. This map factors through A^{r+2}∖0, which is r-connected. So **T is r-connected**.

- E_8: the affine diagram is T_{2,3,6}, with the affine node at the end of the long arm. The number of v of length j is the coefficient of t^j in ∏ 1/(1 − t^e) over the exponents e = 1, 7, 11, 13, …: one for j ≤ 6, two for j = 7. So r = 6, and the path extends to 8 nodes.
- E_7: T_{2,4,4}, exponents 1, 5, 7, …: r = 4, and the path extends to 7 nodes.
- E_6: T_{3,3,3}, exponents 1, 4, 5, …: r = 3, and the path extends to 5 nodes.

So π_i(E)_{−1} = 0 for i ≤ r, and by Lemma A π_i(E) = 0 for i ≤ r: **π_i(G) = H^{3−i,2} for i ≤ r**, r = 6, 4, 3 for E_8, E_7, E_6. This is Theorem 1 and the first part of Theorem 2. ∎

## 4. π_5(E_7)

*E_8/E_7 is 5-connected and π_6 = K^MW_6 (*).* E_8/E_7 is, up to an affine bundle, the orbit X of the highest root vector. Its strata are indexed by the roots by height, with the edges given by simple roots, all of multiplicity 1: one in each codimension ≤ 5; b and a in codimension 6; a+b and a' in codimension 7, with the edges a → a', a → a+b, b → a+b. Let W be the union of the strata of codimension ≤ 5, a and a'. It is open, and W ≃ A^8∖0 (a path of type A_7), so W is 6-connected. The strata b and a+b form a closed smooth Z of codimension 6 in the open set of the strata of codimension ≤ 7, with Z ≃ A²∖0. Its normal bundle is trivial, as [S^{3,2}, BGL_6] = π_0(GL_6)_{−2} = (G_m)_{−2} = 0. So up to 7-connected quotients X/W is S^{12,6} ∧ (A²∖0)_+ = S^{12,6} ∨ S^{15,8}, and π_6(X) = K^MW_6.

The sequence is π_6(E_8) → π_6(E_8/E_7) → π_5(E_7) → π_5(E_8) → 0, that is H^{−3,2} → K^MW_6 → π_5(E_7) → H^{−2,2} → 0. As (H^{−3,2})_{−1} = 0, the values in weights b ≥ 1 follow.

*Weight 0, characteristic 0.* Let N be the image of the first map. H^{−3,2} is uniquely divisible, as H^{−4} and H^{−3} with coefficients in Z/n(2) are 0, so N is divisible. The representation E_7 → SL_56 and the Chern class c_6 give K^MW_6 → π_5(E_7) → K^Q_6 → K_6, a multiple d of the projection. d ≠ 0 (*): on SL_8 ⊂ E_7 the representation is Λ² + Λ²*, whose ch_6 has the primitive coefficient 2(8 − 2^5) = −48, so tr x^6 is indecomposable; and the generator realizes to one of π_12(E_8/E_7(C)) = π_11(E_7(C)) = Z. Let N̄ be the image of N in K_6. N goes to 0 in π_5(E_7), so dN̄ = 0; N̄ is divisible, so N̄ = dN̄ = 0. So N ⊂ I^7, and it is divisible; as 2I^n ⊂ I^{n+1}, N ⊂ ∩I^n = 0. ∎

*Tests.* Over C: π_11(E_7) = Z in weight 6, π_10(E_7) = 0 in weight 5 modulo K_1(C). Weight 1 by the method of §3: T has for E_7 two cells of dimension 5, which leaves K^MW_5 in π_5(T), up to K^MW_6-terms that the cells of dimension 6 kill; that is the contraction of K^MW_6. π_3 and π_4 agree with `motivic-groups-proofs.md` §8 and `motivic-groups-exceptional-lower.md` §6, which used Spin groups, GW^4_4 and the slices of KQ, and needed (Q̄) for π_4. In particular coker(K^MW_4 → GW^4_4) = H^{0,2} over every infinite perfect field of characteristic ≠ 2, where π_3(E_8) is this cokernel.

## 5. π_4(E_6)

**Corollary.** In characteristic 0, π_4(E_6)_{−b} = K_{5−b} for all b ≥ 1, and there is an exact sequence 0 → K_5 → π_4(E_6) → H^{−1,2} → 0. (`motivic-groups-proofs.md` §8 has b ≥ 2; `motivic-groups-exceptional-lower.md` has b = 0, 1 under (Q̄), where the sequence splits.)

*Proof.* E_7/E_6 is 4-connected with π_5 a quotient of K^MW_5·g, and π_4(E_7) = H^{−1,2} by §3. So π_4(E_6) is an extension of H^{−1,2} by C = coker(π_5(E_7) → π_5(E_7/E_6)), a quotient of K^MW_5. For b ≥ 2, C_{−b} = K_{5−b}. The composite K^MW_6 → π_5(E_7) → π_5(E_7/E_6) is a class in Hom(K^MW_6, π_5(E_7/E_6)) = π_5(E_7/E_6)_{−6}(k). In weight 6, C is 0, so this class generates π_5(E_7/E_6)_{−6} = W(k)·ηg modulo relations; hence ηg is a multiple of it, and ηg goes to 0 in C. So C is a quotient of K^MW_5/η = K_5. The 27-dimensional representation maps K_5 → C → K^Q_5 by ± the natural map (`motivic-groups-proofs.md` §8), whose kernel is torsion; followed by c_5 it is ±4! on K_5. It remains to see that K_5 → C is injective. Its kernel R is the image of π_5(E_7) in K_5 (if g has further relations, their image is in R too). R_{−b} = 0 for b ≥ 2. From §4, K^MW_6 goes to multiples of ηg, so R is a quotient of H^{−2,2} up to the relations of g; the relations of g come from cells S^{2j−1,j} and S^{2j,j}, j ≥ 6, so they are generated in weights ≥ 6, where K_5 is 0. So R is a quotient of the uniquely divisible sheaf H^{−2,2}, hence divisible, and it is killed by 4!; so R = 0. ∎
