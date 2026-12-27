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

So the maps that the sequences of Wendt leave open are 0 for odd rank, as he suspects, and the smallest possible ones for even rank. The chain in the last row does not split for b ≤ m − 1. Whether the extension by GW splits is open. For example π_4(Spin_11) = K_6/2 . GW^4_5, and π_4 is stable from Spin_12 on. For m = 5 the last row is the value of [`motivic-groups-exceptional-lower.md`](motivic-groups-exceptional-lower.md) §7, found there by another way.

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
