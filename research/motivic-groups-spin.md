# The first unstable sheaf of Spin_n

**Ours, and not refereed.** Written in one session of Claude on 2026-12-27 and gone through step by step in another, which confirmed both tables, rewrote the lemma of §2 and supplied the steps marked (*). No mathematician has read it. Notation of [`motivic-groups-proofs.md`](motivic-groups-proofs.md): K_i = K^M_i, "A . B" and [A ǀ B] have the subsheaf A and the quotient B, weight b means b contractions. (Q̄): characteristic 0 and containing an algebraically closed subfield. Then −1 is a square, and 2 = 0 in W.

## 1. The result

Under (Q̄), in every weight b ≥ 0:

| group | m | sheaf | value in weight b |
|---|---|---|---|
| Spin_{2m−1} | even, ≥ 6 | π_{m−2} | K_{m−b}/2 . GW^{−b}_{m−1−b} |
| Spin_{2m−1} | odd, ≥ 5 | π_{m−2} | I^{m−b} . GW^{−b}_{m−1−b} |
| Spin_{2m} | even, ≥ 6 | π_{m−1} | (K^MW_{m−b} ⊕ I^{m+1−b}) . GW^{−b}_{m−b} |
| Spin_{2m} | odd, ≥ 5 | π_{m−1} | [K_{m+1−b}/4 ǀ K_{m−b}] . GW^{−b}_{m−b} |

So the maps that the sequences of Wendt leave open are 0 for odd rank, as he suspects, and the smallest possible ones for even rank. The chain in the last row does not split for b ≤ m − 1. **All extensions by GW split, in every weight** (§7, of 2026-12-28), so the last dot in each row is a direct sum. For example π_4(Spin_11) = K_6/2 ⊕ GW^4_5, and π_4 is stable from Spin_12 on. For m = 5 the last row is the value of [`motivic-groups-exceptional-lower.md`](motivic-groups-exceptional-lower.md) §7, found there by another way.

## 2. What GW^0_i is made of

Let x generate (GW^0_i)_{−i}(Q̄) = GW^{−i}_0(Q̄): GW, Z/2, Z, 0 for i ≡ 0, 1, 2, 3 mod 4.

*Lemma (*).* Under (Q̄), over fields finitely generated over Q̄, GW^0_i/(K^MW_i·x) has a finite filtration, compatible with field extensions, whose steps are quotients of divisible sheaves or of K_a/2·c, with 0 ≤ a < i and c a constant of weight a in the quotient by the steps below.

*Proof.* By Röndigs–Østvær, Theorems 4.18 and 5.5, the slices of KQ leave in stem i: H^{2q−i,q} for q even, q ≤ i, divisible for q < i, and for q = i the sheaf K_i (i ≡ 0) or 2K_i (i ≡ 2 mod 4); K_a/2 with a = 2q−1−i, 2q−2−i, 2q−3−i for q ≡ 1, 2, 3 mod 4; and K_q/2 for all q > i if i ≡ 0 mod 4. All a are < i, except a = i for i ≡ 1, which is x·K_i/2, and the tower for i ≡ 0. K^MW_i·x contains the whole tower I^{i+1} for i ≡ 0, and for i ≡ 2 it is K_i, that is 2K_i with a layer K_{i−1}/2. The fields have finite cohomological dimension, so I^N = 0 for large N and the filtration is finite. Factor out K^MW_i·x first, then the remaining slices from the highest q down. ∎

*Consequence.* A map f : GW^0_i → M of strictly A¹-invariant sheaves defined over Q̄ is 0 if M has bounded exponent, f(x) = 0, and M_{−a}(Q̄) = 0 for 0 ≤ a < i. One goes through the steps from the bottom: f factors through the quotient S by the steps done, and a step c·K_a/2 goes to f(c)·K_a, with f(c) ∈ Hom(K^MW_a, M)(Q̄) = M_{−a}(Q̄) = 0.

## 3. Odd rank

φ : GW^0_m → K_m/2 (m even) or I^m (m odd). M has exponent 2, and M_{−a}(Q̄) = 0 for a < m.
*m even:* φ(x) = 0 is `motivic-groups-proofs.md` §1. *m odd:* φ is 0 in all weights ≥ 1 (§2 there), so φ(x) = 0, as x has weight m. So φ = 0, in weight 0 too. ∎

## 4. Even rank

V = Spin_{2m+2}/Spin_{2m}, π_m(V) = K^MW_m g ⊕ K^MW_{m+1} δ, and D'_m is the cokernel of ψ : π_m(Spin_{2m+2}) → π_m(V). Let g', δ' be the same classes for m + 1, in the weights m + 1 and m + 2. π_m(Spin_{2m+2}) is an extension of GW^0_{m+1} by the sheaf that g', δ' generate.

(i) *The Milnor part of g injects.* The half-spin representation Δ gives Spin_{2m} → SL_N → K^Q_m on π_{m−1}. The class g is the clutching map of the tangent bundle T of Q_{2m}. Over C, Δ⁺(T) − Δ⁻(T) has the top class ± the Euler number 2 and Δ⁺(T) + Δ⁻(T) has none, so Δ(g) = ±1 in K_0 = Z. So Δ is ± the natural map K_m → K^Q_m on g·K^MW_m, and 0 on δ, as (K^Q_m)_{−(m+1)} = 0. The natural map is injective: a differential of the motivic spectral sequence into H^{m,m} starts at some H^{i,j} with i < j, which is divisible, and has finite order by the Adams operations, so it is 0; by induction the sources stay whole (*). As im ψ dies in π_{m−1}(Spin_{2m}), im ψ lies in ηK^MW_{m+1}g ⊕ K^MW_{m+1}δ.

The class g has values in K_0(k) = Z, so the module structure is automatic (*).

(ii) *The images of g' and δ'.* δ' comes from SL_{m+2}/SL_{m+1} over SL_{m+1}, so its image is that of K^MW_{m+2} → K^MW_{m+1} = π_m(SL_{m+1}/SL_m): η for m odd, 0 for m even (Asok–Fasel, Lemma 3.5). So δ' ↦ ηδ or 0. And g' ↦ yηg + dδ, with d = 2 for m odd and d = h for m even (Wendt, Proposition 3.3).
- *m odd:* y has odd rank (`motivic-groups-proofs.md` §3).
- *m even:* m + 1 is odd, so y'ηg' = −2δ' with y' of odd rank. Hence yy'η²g + y'ηhδ = −2ψ(δ') = 0, so yη²g = 0. (π_mV)_{−(m+2)} = W·η²g ⊕ W·ηδ is free, so yy' = 0 in W(k); I(k) is nil, as −1 is a square, so y' is a unit and y = 0 (*). The relation is hδ = 0.

(iii) *The quotient D'' by these images.*
- *m odd:* relations ηδ = 0 and yηg = −2δ. Then 4δ = 0, as hη = 0. An element a(yηg + 2δ) lies in the δ-part only if ηa = 0, so a ∈ hK_{m+1}, and it is 4a'δ. So D'' = [K_{m+1}/4 ǀ K_m]. For b ≤ m − 1 it does not split (*): a section contracts in weight m to g + uδ, u ∈ K_1/4, and is killed by η, but η(g + uδ) = ±2δ ≠ 0.
- *m even:* D'' = K^MW_m g ⊕ (K^MW_{m+1}/h)δ, and K^MW_{m+1}/h = I^{m+1}.

(iv) *The rest is 0.* ψ induces GW^0_{m+1} → D'', with values, by (i), in M = K_{m+1}/4·δ (m odd) or M = I^{m+1}ηg ⊕ I^{m+1}δ (m even). M has bounded exponent, and M_{−a}(Q̄) = 0 for a < m + 1. It remains to see f(x) = 0 for the constants x of weight m + 1.
- *m odd:* π_{m−1}(Spin_{2m})_{−(m+1)} = Z/4 (`motivic-groups-proofs.md` §3), which is M in this weight; so f(x) = 0.
- *m even:* f(x) = αηg + βδ with α, β ∈ W(Q̄) = Z/2. ηx is in (π_m(Spin_{2m+2}))_{−(m+2)} = Z/4·δ' (m + 1 is odd), and ψ(δ') = 0. So αη²g + βηδ = 0, and α = β = 0.

By the Lemma f = 0, and D'_m = D''. ∎

## 5. The extreme weights

The dots before GW and W are direct sums by §7.

K_j = 0 for j < 0, I^j = W for j ≤ 0, GW^{−b}_{−i} = W^{i−b} for i > 0. W^{1−m} is W for m ≡ 1 and 0 for m ≡ 3 mod 4; W^{−m} is W for m ≡ 0 and 0 for m ≡ 2 mod 4.

| b | Spin_{2m−1}, m even | m odd | Spin_{2m}, m even | m odd |
|---|---|---|---|---|
| m − 1 | K_1/2 . GW^{1−m}_0 | I . GW^{1−m}_0 | (K^MW_1 ⊕ I²) . GW^{1−m}_1 | [K_2/4 ǀ K_1] . GW^{1−m}_1 |
| m | Z/2 | W . W^{1−m} | (GW ⊕ I) . GW^{−m}_0 | (K_1/4 ⊕ Z) . GW^{−m}_0 |
| m + 1 | 0 | W . W^{1−m} | (W ⊕ W) . W^{−m} | Z/4 |
| ≥ m + 2 | 0 | W . W^{1−m} | (W ⊕ W) . W^{−m} | 0 |

## 6. Tests

- Over C, against π_i(SO(n)) in Kervaire's table and the later ones (the atlas has them), for 5 ≤ m ≤ 13. Weight m: π_{2m−1}(SO(2m)) = Z ⊕ Z for m even; Z ⊕ Z/2 for m ≡ 1, Z for m ≡ 3 mod 4. Weight m + 1: Z/4 for m odd; (Z/2)² for m ≡ 2, (Z/2)³ for m ≡ 0 mod 4. π_{2m−2}(SO(2m−1)): Z/2 for m ≢ 1, (Z/2)² for m ≡ 1 mod 4. All agree, up to the extensions. Of these only the Z/4 is an input. It is needed: for m = 3 (Spin_6 = SL_4) the group is π_6(SU(4)) = 0.
- The fibre sequence Spin_{2m−1} → Spin_{2m} → Q_{2m−1} (*): the image of D'_m in K^MW_m is 2K^MW_m + ηK^MW_{m+1} for m even and hK^MW_m for m odd. These are the kernels of K^MW_m → K_m/2 and → I^m, as §3 needs.
- m = 5, even rank: `motivic-groups-exceptional-lower.md` §7 has the same value by E_6 and F_4.
- For m = 8 and k = R the map φ is not 0 (`motivic-groups-proofs.md` §2). Its value is {−1}^8, which is 0 under (Q̄).
- Rationally: K_m is the Euler class of Spin_{2m}.

## 7. The extension by the stable sheaf splits

Written on 2026-12-28 and gone through step by step by another session, which confirmed the result, corrected (ii) for a = 0 and supplied the steps marked (*).

**Result.** Under (Q̄) every extension by a sheaf GW in §1 and §5 is a direct sum, in every weight b ≥ 0. The chain [K_{m+1−b}/4 ǀ K_{m−b}] stays as it is. For Spin_9, π_3, see `motivic-groups-exceptional-lower.md`; it splits too. Over larger classes of fields see (vi).

It is enough to split the sheaf itself (b = 0) over an algebraically closed field k0 of characteristic 0: the groups are split, contraction and the pull-back to k ⊃ k0 are exact. We work with strictly A¹-invariant sheaves over the perfect field k0. A *constant of M in weight a* is an element of M_{−a}(k0), which is Hom(K^MW_a, M) for a ≥ 1. As a map K^MW_a → B lifts along an epimorphism E → B, Ext¹(K^MW_a, −) = 0 for a ≥ 1. For a = 0 use the constant sheaf Z instead of K^MW_0: Hom(Z, M) = M(k0) and Ext¹(Z, M) = H¹(k0, M) = 0 (*). −1 is a square, so h = 2.

**(i) The steps of GW^0_s.** Let S = K^MW_s·x (S = 0 for s ≡ 3 mod 4). GW^0_s/S has a finite filtration with the steps
- H^{2q−s,q}, q even, q < s, divisible;
- K_a/2·c, with a = 2q−1−s, 2q−2−s, 2q−3−s for q ≡ 1, 2, 3 mod 4, a < s. The largest a is s−5, s−1, s−2, s−3 for s ≡ 0, 1, 2, 3; the next one is at most s−3.

This is the Lemma of §2, but now with the whole sheaves and not only quotients of them. (For s ≡ 1 there would be a = s+1 from q = s+2; d_1 from H^{s+1,s+1} kills it (*).) The differentials d_r, r ≥ 2, from the corresponding terms of stem s+1 are 0, by induction on r: a divisible source goes to 0 in sheaves of bounded exponent, and in H by the Adams operations, as in §4 (i). From K_{a'}/2·c' in the slice q' (stem s+1) to the slice q > q': the image of c' is a constant of weight a' = 2q'−e'−s−1. In K_a/2 with a = 2q−e−s this is an element of K_{a−a'}(k0)/2, and a − a' = 2(q−q') + 1 + e' − e ≥ 1, so it is 0. In H^{2q−s,q} it is an element of order 2 of H^{j,∗}(k0) with j = 2(q−q')+e'+1 ≥ 4, so it is 0, since H^{j−1,∗}(k0; Z/2) = 0. The terms of stem s+1 that belong to K^MW_{s+1}·x_{s+1} are permanent cycles, because x_{s+1} exists (*). The same count shows that S and the steps next to it are whole, which (iii) and (v) use for the presentation of P.

**(ii) Lemma.** Let M have bounded exponent N.
- Ext¹(K_a/2, M) = 0 if M has no constants in the weights a and a+1.
- Ext¹(H^{2q−s,q}, M) = 0 if M has none in weight 2q−s−1.

*Proof.* In an extension of K_a/2 by M lift the generator to c̃. Then 2c̃ and ηc̃ are constants of M in the weights a and a+1, so 0, and c̃ gives a section, as K_a/2 = K^MW_a/(2,η); for a = 0 it is Z/(2), and only 2c̃ = 0 is needed. For H = H^{2q−s,q}: multiplication by N is an epimorphism, since its cokernel is strictly A¹-invariant and 0 on fields. 0 → H[N] → H → H → 0 and N·Ext¹ = 0 show that Ext¹(H,M) is a quotient of Hom(H[N],M). H[N] is a quotient of H^{2q−s−1,q}(Z/N) = K_{2q−s−1}/N, so a map from it to M is given by a constant of weight 2q−s−1. ∎

*Consequence.* Suppose that all constants of M have weight ≥ t, and that the extension E of GW^0_s by M has a section over a P with S ⊂ P ⊂ GW^0_s, where GW^0_s/P has only steps with a ≤ t−2 and 2q−s−1 < t; the second holds always for t ≥ s−1, since q < s is even, so 2q−s−1 ≤ s−3 (*). Then E splits. Indeed the class of E goes to 0 in Ext¹(P,M), so it comes from Ext¹(GW^0_s/P, M) = 0.

**(iii) Spin_{2m−1}, m even.** s = m−1, M = K_m/2·α, with constants in weight m only (t = m).
- *m ≡ 0:* s ≡ 3, S = 0, all a ≤ s−3. So E splits, with P = 0.
- *m ≡ 2:* s ≡ 1. Let v̂ be a lift of the generator v of GW^0_{s−1} in weight s−1; π_{m−3}(Spin_{2m−1}) is stable. Then z = v∘η_top has weight s−1, ηz = x, and P = K^MW_{s−1}·z = K^MW_{s−1}/(2, η²) contains S and the step a = s−1. Put z̃ = v̂∘η_top. 2z̃ = 0, and η²z̃ = 12·v̂ν = 0, because v̂ν lies in E_{−m} = Z/2·α (the quotient there is W^{1−m} = 0). So z ↦ z̃ is a section over P. The other a are ≤ s−3. So E splits.

**(iv) Reduction.** For the other groups let G' ⊂ Spin_n be a smaller spin group for which the generator, and the whole stable sheaf GW^0_s, still lifts, and L the image of π_{s−1}(G'). By exactness L is the kernel of the map to π_{s−1}(Spin_n/G'). Let U be the unstable part of §1 and M = U ∩ L. L is an extension of GW^0_s by M. If L = M ⊕ G with G ≅ GW^0_s then U ∩ G = 0 and U + G is everything, so **π_{s−1}(Spin_n) = U ⊕ GW^0_s**.
- *Spin_{2m−1}, m ≥ 7 odd,* s = m−1, G' = Spin_{2m−3}. The stable sheaf lifts, since φ = 0 for m−1 (§3; even, ≥ 6). U = I^m·α, and α goes to ηα' (up to a unit) in π_{m−2}(Spin_{2m−1}/Spin_{2m−3}) = K^MW_{m−1}α'/h = I^{m−1}: this is ∂γ = ηα of [`motivic-groups-spin-second.md`](motivic-groups-spin-second.md) §2 for m−1. The map I^m → I^{m−1} is the inclusion. So M = 0, and we are done.
- *Spin_{2m}, m ≥ 5 odd,* s = m, G' = Spin_{2m−1}, where φ = 0 (§3). U → π_{m−1}(Q_{2m−1}) = K^MW_m sends g to h and δ to 0. ha = 0 for a ∈ K_m means 2a = 0, a ∈ {−1}K_{m−1}. So M is generated by K_{m+1}/4·δ and c·K_{m−1}/2, c = [−1]g. Exponent 4 or 8; constants only in the weights m+1 and m−1, as K_1(k0) and K_2(k0) are divisible.
- *Spin_{2m}, m ≥ 6 even,* s = m, G' = Spin_{2m−2}. The stable sheaf lifts by §4 (iv) for m−1. By §4 (ii) for m−1, g ↦ y'ηβ + 2γ and δ ↦ ηγ in K^MW_{m−1}β ⊕ K^MW_mγ, y' a unit. ag + bδ ↦ 0 means ηa = 0 and 2a + ηb = 0. So a = ha', and 2a ∈ hK^MW_m meets ηK^MW_{m+1} in 0. So b = 0 in I^{m+1}, 2a = 0, and M = c·K_{m−1}/2, c = [−1]g, with constants in weight m−1 only.

K_{m−1}/2 → K_m[2], z ↦ {−1}z, is an isomorphism, as H^{m−1,m} is divisible.

**(v) L = M ⊕ GW^0_m.** t = m−1.
- *m ≡ 3:* S = 0, a ≤ m−3 = t−2. Done.
- *m ≡ 1:* as in (iii), with z = v∘η_top, v ∈ GW^0_{m−1} of weight m−1, which lifts to π_{m−2}(Spin_{2m−1}), as the stable sheaf is a quotient there. 2z̃ = 0. η²z̃ = 12·v̂ν, and v̂ν ∈ π_{m−1}(Spin_{2m})_{−(m+1)} = Z/4 (§5). So it is 0. The other a are ≤ m−3. Done.
- *m ≡ 0:* P = S = K^MW_m·x, which K^MW_m maps to isomorphically (I^{m+1} is seen in W, K_m in K^Q_m), so any lift of x gives a section. a ≤ m−5. Done.
- *m ≡ 2:* S = K_m·x. Let x̃ ∈ L lift x; it is unique, as M has no constant in weight m, so it is defined over Q̄ and can be looked at over C (*). ηx̃ is a constant of L in weight m+1, where M and GW^0_m have none, so x̃ gives K_m → L. The step a = m−2 is generated by y = v∘η_top², v ∈ GW^0_{m−2} of weight m−2, which lifts, as π_{m−3}(Spin_{2m−2}) is stable. Let ỹ = v̂∘η_top²; 2ỹ = 0. In GW^0_m the class ηy is a constant of weight m−1 and order ≤ 2, so ηy = e{−1}x, e ∈ {0,1}. Then r = ηỹ − e{−1}x̃ lies in M_{−(m−1)}(k0) = Z/2·c. *r = 0:* the half-spin representation Δ : π_{m−1}(Spin_{2m}) → K^Q_m has Δ(c) = {−1} ≠ 0 (§4 (i)), Δ(ηỹ) = 0, as η is 0 on K^Q, and Δ({−1}x̃) = {−1}·Δ(x̃) = 0 if Δ(x̃) is even. By the Chern character, from ∏(e^{x_i/2}+e^{−x_i/2}), where the Euler class of x̃ is 0 because x̃ comes from Spin_{2m−2} (*; for x̃ + g the value would be odd), Δ(x̃) = ± 2^{m−1}(2^m−1)B_m/m, which has 2-adic valuation m−2−v_2(m) = m−3 > 0. So P = S + K^MW_{m−2}·y, given by the relations ηx = 0, 2y = 0, ηy = e{−1}x, has a section. The other a are ≤ m−3. Done. ∎

**(vi) Other fields.** For the splittings only the end of the exact sequence is used, so nothing has to be known about the boundary maps; they matter only for the value of U: π_{m−2}(Spin_{2m−1}) → GW^0_{m−1} and π_{m−1}(Spin_{2m}) → GW^0_m are epimorphisms over every perfect field of characteristic ≠ 2. If s ≡ 0 mod 4 a lift of the generator of weight s gives K^MW_{s−b} → GW^{−b}_{s−b}, an isomorphism for s−b ≤ 3 (Asok–Fasel, Theorem 2 of the paper on the KO-degree map). So over these fields, whatever U is:
- *Spin_{2m−1}, m ≡ 1 mod 4:* the extension splits for b ≥ m−4; for b ≥ m the sheaf is W ⊕ W (φ = 0 there by `motivic-groups-proofs.md` §2).
- *Spin_{2m}, m ≡ 0 mod 4:* it splits for b ≥ m−3; in characteristic 0 the sheaf is W ⊕ W ⊕ W for b ≥ m+3 (§3 there).
- *s ≡ 1 mod 4, b = s, characteristic 0 (*):* the quotient is the constant sheaf Z/2, generated by v∘ηη_top with v of weight s−1 in GW^0_{s−1}, as one sees over C. v lifts, since the group is stable there, and 2η_top = 0, as η_top comes from topology. So Z/2 splits off: Spin_{2m−1}, m ≡ 2, b = m−1, and Spin_{2m}, m ≡ 1, b = m.
- If s ≡ 2 mod 4 and b = s the quotient is Z, so it splits. If s ≢ 0 and b > s, or s ≡ 3 and b = s, the quotient is 0.
- *Open* without (Q̄): s ≡ 0 for b ≤ s−4; s ≡ 1 for b ≤ s−1 (b ≤ s in characteristic p); s ≡ 2, 3 for b ≤ s−1. No case is known in which it does not split for m ≥ 5.

**(vii) Tests.** Over C, the groups and not only their orders, for m ≤ 13 (`tests/test_spin_first_sheaf.py`): π_{2m−2}(SO(2m−1)) = (Z/2)² and not Z/4 for m ≡ 1; π_{2m}(SO(2m)) = (Z/2)³ for m ≡ 0; π_{2m−1}(SO(2m)) = Z ⊕ Z/2 and not Z for m ≡ 1. None is an input here.
A control: the argument must fail for small m, and does. For m = 3 the sheaf π_1(Spin_5) = π_1(Sp_4) = K^MW_2 is a non-split extension of K_2 by I³. There φ is not 0 for m−1 = 2, so (iv) does not start (and GW^0_2 is not the stable group; that identification needs π_i with i ≥ 2). Topologically: x∘η generates π_4(SO(5)) = Z/2, while for n = 8j+5 ≥ 13 it is 0, because x lifts to SO(n−2) and the generator of π_{n−1}(SO(n)), the tangent bundle of S^n, does not.
