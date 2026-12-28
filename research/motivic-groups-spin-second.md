# The second unstable sheaf of Spin_n

Continues [`motivic-groups-spin.md`](motivic-groups-spin.md) (quoted as "S"), same notation. Programme 1 of [`homogeneous-spaces-plan.md`](homogeneous-spaces-plan.md).

**Ours, and not refereed.** Written in one session of Claude on 2026-12-28 and gone through step by step by another, which confirmed all layers and orders, found one error in the values (constants on top of a chain split off), corrected three justifications and supplied the steps marked (*). No mathematician has read it.

k satisfies (Q̄): characteristic 0, containing an algebraically closed subfield. K_i = K^M_i; [A ǀ B ǀ C] is a chain from the bottom in which no step splits; "A . B" has the subsheaf A and the quotient B, and we do not say whether it splits. H^{i,j} is integral motivic cohomology. "Level" of S^{a,b} means a − b. A *constant* is a class over Q̄.

## 1. The result

**Odd rank.** π_{m−1}(Spin_{2m−1})_{−b} = U . GW^{−b}_{m−b} with

| m | U |
|---|---|
| ≡ 0 mod 4, ≥ 8 | I^{m+1−b} ⊕ K_{m−1−b}/2 |
| ≡ 2 mod 4, ≥ 6 | K_{m+2−b}/2 ⊕ I^{m+1−b} ⊕ K_{m−1−b}/2 |
| ≡ 1 mod 4, ≥ 9 | K_{m+2−b}/2 ⊕ [K_{m+1−b}/8 ǀ K_{m−b}/2 ǀ K_{m−1−b}/2] |
| ≡ 3 mod 4, ≥ 7 | [K_{m+2−b}/2 ǀ K_{m+1−b}/8 ǀ K_{m−b}/2 ǀ K_{m−1−b}/2] |

**Even rank.** π_m(Spin_{2m})_{−b} = (T ⊕ H^{m−1−b,m−b}) . GW^{−b}_{m+1−b} with

| m | T |
|---|---|
| ≡ 1 mod 4, ≥ 5 | K_{m+3−b}/2 ⊕ K_{m+2−b}/12 ⊕ K_{m−b}/4 |
| ≡ 3 mod 4, ≥ 7 | K_{m+2−b}/12 ⊕ K_{m−b}/4 |
| ≡ 0 mod 4, ≥ 8 | K_{m+3−b}/2 ⊕ [K_{m+2−b}/24 ǀ K_{m+1−b}/2 ǀ K_{m−b}/2] ⊕ [K_{m+2−b}/8 ǀ K_{m+1−b}/2 ǀ K_{m−b}/2] |
| ≡ 2 mod 4, ≥ 10 | [K_{m+3−b}/2 ǀ K_{m+2−b}/48 ǀ K_{m+1−b}/2 ǀ K_{m−b}/2] ⊕ [K_{m+2−b}/4 ǀ K_{m+1−b}/2 ǀ K_{m−b}/2] |
| 6 | [K_{9−b}/2 ǀ K_{8−b}/24] ⊕ [K_{7−b}/2 ǀ K_{6−b}/2] ⊕ [K_{8−b}/4 ǀ K_{7−b}/2 ǀ K_{6−b}/2] |

All weights b ≥ 0. K_j = 0 for j < 0, I^j = W for j ≤ 0, H^{i,j} = 0 for j ≤ 1 and i < j; the values of GW in the extreme weights are in §6. In a weight where the last term of a chain is 0 the chain ends before it; **where it is a constant sheaf K_0/N, that term is a direct summand** (*): its generator lifts to a constant of order N, and 1 ↦ c is a section. (It is not split as a module over η.) Spin_9 (m = 5, odd rank) is in the atlas already; its layers are the same, and more is known on the extension by GW, see §7.

## 2. The cells

X_n = Spin/Spin_n is built from the quadrics Spin_{j+1}/Spin_j = Q_j, j ≥ n. In the range needed (level ≤ m + 2, the products of cells have level ≥ 2m − 1) its cells are

| cell | α | β | γ | ε | ζ | θ | κ |
|---|---|---|---|---|---|---|---|
| sphere | S^{2m−1,m} | S^{2m,m} | S^{2m+1,m+1} | S^{2m+2,m+1} | S^{2m+3,m+2} | S^{2m+4,m+2} | S^{2m+5,m+3} |
| level | m−1 | m | m | m+1 | m+1 | m+2 | m+2 |

X_{2m−1} has all of them, X_{2m} those from β on. Attaching maps, by the level of the target:

- *One level down* (S §4 (ii), Wendt, Proposition 3.3): ∂β = hα; ∂γ = 0 (m odd), ηα (m even); ∂ε = yηβ + 2γ with y a unit (m odd), hγ (m even); ∂ζ = ηγ (m odd), 0 (m even); ∂θ and ∂κ are ∂ε and ∂ζ for m + 1. −1 is a square, so h = 2 as a form, and h[−1] = η[−1] = 0.
- *Two levels down*, for weight reasons only ν and ηη_top occur: ζ → α and κ → γ by a multiple of ν, θ → β by a multiple of ν. Modulo 2 the multiple is seen by Sq⁴ over C: x^j ↦ C(j,4)x^{j+4}.
  - ζ → α, j = 2m − 1: odd for m ≡ 0, 3 mod 4, even for m ≡ 1, 2.
  - κ → γ, j = 2m + 1: odd for m ≡ 2, 3, even for m ≡ 0, 1.
  - θ → β, j = 2m: odd for m ≡ 2, even for m ≡ 0 (m even).
- *Other components (*).* ε → α and θ → γ may have a component u·ηη_top; it changes nothing: for ε, m odd, yβ̃ + 2γ + uηη_top = 0 gives 4γ = ηη_top all the same, and for m even γ kills ηη_top; for θ it is 0 (m odd) or drops out of 4ζ (m even). ζ → β and κ → ε are 0 because ζ and κ come from SL (S §4 (ii)). κ → β would be in the 1-stem in weight 3, which is 0.

*Stems.* In the range everything is stable (`motivic-groups-proofs.md` §13 and Asok–Bachmann–Hopkins, Theorem 6.3.3). On a cell S^{a,d} of level l, π_{l+1} in weight b is the 1-stem with w = b − d: the layers K_{2−w}/24·ν, K_{1−w}/2·ηη_top, K_{−w}/2·η_top, H^{−1−w,−w}, with η²η_top = 12ν.

*Brackets used:* ⟨h,η,h⟩ ∋ ηη_top; ⟨η,h,η⟩ = ±6ν; ⟨η,h,[−1]⟩ and ⟨η,[−1],2⟩ and ⟨h,[−1],η⟩ contain η_top (as in `motivic-groups-next-weight.md` §2 and §4). The first two are seen over C, where η and η_top both go to η. Those with [−1] are not, as [−1] goes to 0; they follow from KQ∧Cη = KGL (*): η_top is {−1} ∈ K_1 there, a class over h times [−1] gives {−1}, and [−1] = h[i] lifts to {i}, with 2{i} = {−1}. The indeterminacy over Q̄ is 0.

*Two rules.* (R1) If c is a constant with ηc = 0 and Nc = 0 then [x] ↦ c[x] gives K_j/N → sheaf. (R2) A product of a symbol of positive length with a constant of finite order is 0 over Q̄.

## 3. The stable groups go to 0

π_i(Spin) = GW^0_{i+1}. The value is (P/im f) . ker f', P = π_{i+1}(X_n), f : GW^0_{i+2} → P, f' : GW^0_{i+1} → π_i(X_n).

*f' = 0.* Odd rank: φ = 0 (S §3). Even rank: S §4 (iv).

*f, the method.* By the Lemma of S §2 with j = i + 2, f is 0 if f(x_j) = 0, f vanishes on the divisible steps, and f(c) = 0 for the constants c of the steps c·K_a/2, a < j. These steps come from the slices q ≡ 1, 2, 3 mod 4, a = 2q−1−j, 2q−2−j, 2q−3−j.

*Odd rank, j = m + 1.* The composite to π_m(X_{2m}) is 0 (S §4 (iv)), so f lands in the image B of the 1-stem of α. B has bounded exponent (§4). Constants of B occur in the weights m + 2, m + 1, m only. A step a = j − 1 = m belongs to K^MW_j·x_j for j ≡ 2; for j ≡ 1, that is m ≡ 0, there is one, but then B = 0 (*); otherwise there is none. So only f(x_j), in weight m + 1, is left.
- m even: B has no constant in weight m + 1 (§4).
- m odd: P has the constants Z/8 there (§4), and Z/8 maps isomorphically to π_{2m+1}(SO/SO(2m−1)), which has order 8. As π_{2m}(SO(2m−1)) = Z/8 (Kervaire, n ≡ 1, 5 mod 8, r = 1), the stable group goes to 0 over C. So f(x_j) = 0.

*Even rank, j = m + 2.* P = T' ⊕ H^{m−1,m} with T' of bounded exponent (§5). The reflection acts on X_{2m} by −1 on H^{m−1,m}, which is the part of the Euler class, and trivially on the stable group. So f has values in the 2-torsion there, and f = 0 on divisible steps. The steps K_a/2·c for which P has constants of finite order in weight a (a = m+1, m, and m−2 for the torsion Q/Z of H^{1,2}(Q̄)):
- a = m + 1 only for m ≡ 3, a = m only for m ≡ 0, a = m − 2 only for m ≡ 1. In each case c = v∘t, where v generates GW^0_{i'} in the weight where it is GW, and t is η_top on v of level m (m ≡ 3), η_top² on v of level m − 1 (m ≡ 0), η_top·θ with θ = η_top²/η on v of level m − 2 (m ≡ 1). v lifts to Spin_{2m}, because f' = 0 or because the group is stable. So c lifts, and f(c) = 0.
- x_j, in weight m + 2. m ≡ 1: the group is 0. m ≡ 3: x_j = v∘ηη_top with the same v, so f(x_j) = 0. m ≡ 0: the constants of P in weight m + 2 are Z/24 ⊕ Z/8, of order 192, as is π_{2m+2}(SO(2m)) = Z/24 ⊕ Z/8 (Kervaire, n ≡ 0, r = 2), so f(x_j) = 0.
- **m ≡ 2 mod 4.** x_j realizes to the generator of π_{2m+3}(SO) = Z. For 2m ≥ 13 it lifts to SO(2m) by the theorem of Barratt and Mahowald (Mahowald, Theorem 2 of the paper of 1968, in the atlas as `mahowald_1967_so_metastable`), as 2m + 3 < 2(2m − 1). So f(x_j) = 0 for m ≥ 10. **For m = 6** the constants of P are Z/48 ⊕ Z/4, and π_14(SO(12)) = Z/4 ⊕ Z/24. So f(x_j) is an element z of order 2 with quotient Z/24 ⊕ Z/4. Of the three elements of order 2 only z = 24·(generator of Z/48) = 12ν_β has this quotient. As η·12ν = 0, im f = 12ν_β·K_8.

The comparison with C is used for constants in weights where they are generated by classes whose realizations generate the topological group; no comparison theorem is needed for upper bounds, as they come from the cells.

## 4. Odd rank

P = π_m(X_{2m−1}); S gives the image in π_m(X_{2m}), and with ∂ : it is

- m even: I^{m+1}·ηβ ⊕ K_{m−1}/2·c, c = [−1]β;
- m odd: K_{m+1}/4·γ ⊕ K_{m−1}/2·c, with ηβ = ∓2γ.

*Proof.* The kernel of ∂ on K^MW_mβ ⊕ K^MW_{m+1}γ, modulo ∂ε, ∂ζ. h kills a ∈ K^MW_m exactly for a ∈ I^{m+1} + [−1]K^MW_{m−1}, as K_m[2] = {−1}K_{m−1}. h[−1] = η[−1] = 0 gives K_{m−1}/2·c. For m even hK^MW ∩ ηK^MW = 0, so γ contributes hK^MW_{m+1}γ, which ∂ε kills. ∎

*The bottom B.* β kills h·(1-stem): this leaves K_{m+2}/2·ν, K_{m+1}/2·ηη_top, K_m/2·η_top; the divisible part dies.
- *m even.* γ kills ηη_top·K. ε kills η_top·K: ∂ε = γ', the lift of hγ, and ∂ε∘[−1] = γ'[−1] = η_top. ζ kills ν for m ≡ 0. For m ≡ 2 nothing kills ν: ∂ε∘η ∈ ⟨η,h,η⟩ = ±6ν = 0 mod 2, and ζ has an even multiple. So B = K_{m+2}/2·ν for m ≡ 2 and 0 for m ≡ 0. There are no constants in B(Q̄) in the weights m+1, m, m−1, so the lifts of ηβ and c have the same orders and products as in the quotient, and U is a direct sum.
- *m odd.* Let β̃ be a lift of ηβ. hβ̃ = ηη_top. From ∂ε: yβ̃ + 2γ = 0, so **4γ = ηη_top**, up to a unit. From ∂ζ: **ηγ = aν**, a odd for m ≡ 3 and even for m ≡ 1; replacing γ by γ + ηη_top does not matter, as η²η_top = 12ν = 0 mod 2. For the lift of c: 2c is a constant of weight m − 1 in B, so 0, and **ηc = η_top**: ηc ∈ α∘⟨h,[−1],η⟩. ν, ηη_top and η_top are not 0: over C the torsion of π_{2m+1}, π_{2m}, π_{2m−1} of SO(2m−1) is Z/2, Z/8, and (Z/2)² or Z/2 for m ≡ 1 or 3, and the last contains the stable Z/2 for m ≡ 1.

This gives the table. The steps do not split because η c = η_top, η·η_top = 4γ, and ηγ = ν for m ≡ 3; for m ≡ 1, K_{m+2}/2·ν is a summand, as ηγ = 0. ∎

## 5. Even rank

P = π_{m+1}(X_{2m}). β and γ form a wedge.

### m odd

- *Relations on the 1-stems of β and γ*, from ε∘z and ζ∘z, z in the 1-stem: 2νγ = 0; 12νβ = 0 (z = ηη_top); ηη_topβ = 0 (z = η_top); ηη_topγ = 0; the divisible part of γ dies. Left: K_{m+2}/12·νβ, K_m/2·η_topβ, H^{m−1,m}β; K_{m+3}/2·νγ, K_{m+1}/2·η_topγ.
- *The kernel of ∂ on K^MW_{m+1}ε ⊕ K^MW_{m+2}ζ:* (a,b) with ηa = 0, so a = ha', and 4a' = 0, hence ha' ∈ {−1}K_m; and ηb = 0, so b ∈ hK^MW_{m+2}. It is generated by d = [−1]ε and ζ' over hζ.
- *∂θ = hζ + eνβ* kills ζ' (up to νβ), and ζ'[−1] = η_topγ, so it kills η_topγ·K_{m+1}. Its other products give nothing: ηζ' = 6νγ = 0. *∂κ* kills νγ·K_{m+3} exactly for m ≡ 3.
- *d.* 2d ∈ β∘⟨yη,[−1],2⟩ + γ∘⟨2,[−1],2⟩. The second is a constant of the 1-stem in w = −1, so 0; the first contains η_top. So **2d = η_topβ**. ηd is a constant of weight m + 1, so 0. So K_m/4·d.

### m even

- *Relations on the 1-stems:* from ε∘z: 2νγ = 0 and the divisible part of γ dies. Nothing on β. Left: the whole 1-stem of β; K_{m+3}/2·νγ, K_{m+2}/2·ηη_topγ, K_{m+1}/2·η_topγ.
- *The kernel of ∂:* I^{m+2}·ηε ⊕ [−1]K_mε, and K^MW_{m+2}ζ.
- As in §4 (with γ, ε in place of α, β): d = [−1]ε has 2d = 0, ηd = η_topγ; the lift ε̃ of ηε has hε̃ = ηη_topγ. ε has no component on β, so β does not enter.
- *∂θ:* y'ε̃ + 2ζ + eνβ = 0, y' a unit. Hence **4ζ = ηη_topγ + 2eνβ** and 8ζ = 4eνβ, up to signs and units; we choose the sign of νβ so that it is this one. *∂κ:* **ηζ = f·νγ**, f odd exactly for m ≡ 2.
- *m ≡ 0:* e = 2e'. ζ − e'νβ has order 8, and 4 times it is ηη_topγ. This gives the two chains and the summand K_{m+3}/2·νγ.
- *m ≡ 2:* e is odd. At 2: νβ of order 8 and ζ with 8ζ = 4νβ, so ζ has order 16, 24ζ = 12νβ = η²η_topβ, and μ = 2ζ − eνβ has order 4 with 2μ = ηη_topγ. With the 3-part of νβ, added to ζ if 3 | e, the constants of weight m + 2 are Z/48·ζ ⊕ Z/4·μ. ημ = 0. This gives the two chains.
- *m = 6:* P modulo 12νβ·K_8: ηη_topβ is now killed by η, and K_8/48 becomes K_8/24.

### The divisible part splits off

H^{m−1,m}[e] = K_{m−2}/e, and maps from it to T are the constants of T in weight m − 2 (R2), of which there are none. So as in `motivic-groups-lower-weights.md` §6 (iv) P = T ⊕ H^{m−1,m}. ∎

## 6. The extreme weights, and where the stable sheaf splits off

GW^{−m}_0 = GW, Z/2, Z, 0 for m ≡ 0, 1, 2, 3 mod 4; below that W^{−m}, which is W for m ≡ 0 and 0 otherwise. An extension by Z splits.

*The stable quotient in high weights.* Let v be a generator of the stable sheaf in the weight where it is GW.
- *The quotient is GW^0_s with s ≡ 0 mod 4* (odd rank, s = m; even rank, s = m + 1, m ≡ 3). v has weight s and lifts to a map S^{2s−1,s} → Spin_n, as f' = 0. It gives K^MW_s → π_{s−1}(Spin_n) over K^MW_s·v → GW^0_s. In weight b this is K^MW_{s−b} → GW^{s−b}_{s−b}, an isomorphism for s − b ≤ 3 (Asok–Fasel, as in `motivic-groups-proofs.md` §8). So **the extension splits for b ≥ s − 3**.
- *The quotient is Z/2 = GW^{−s}_0, s ≡ 1 mod 4, b = s* (odd rank, s = m; even rank, s = m + 1, m ≡ 0). The generator is v∘ηη_top, v of weight s − 1, which lifts. Its lift has order 2, as 2η_top = 0. So **Z/2 splits off**.

| b | odd rank, m ≡ 0 | ≡ 1 (m ≥ 9) | ≡ 2 | ≡ 3 |
|---|---|---|---|---|
| m | I ⊕ GW | K_2/2 ⊕ K_1/8 ⊕ (Z/2)² | K_2/2 ⊕ I ⊕ Z | [K_2/2 ǀ K_1/8] ⊕ Z/2 |
| m+1 | W ⊕ W | K_1/2 ⊕ Z/8 | K_1/2 ⊕ W | K_1/2 ⊕ Z/8 |
| m+2 | W ⊕ W | Z/2 | Z/2 ⊕ W | Z/2 |
| ≥ m+3 | W ⊕ W | 0 | W | 0 |

| b | even rank, m ≡ 0 | ≡ 1 | ≡ 2 (m ≥ 10) | ≡ 3 |
|---|---|---|---|---|
| m+1 | K_2/2 ⊕ K_1/24 ⊕ K_1/8 ⊕ (Z/2)³ | K_2/2 ⊕ K_1/12 ⊕ Z | [K_2/2 ǀ K_1/48] ⊕ K_1/4 ⊕ (Z/2)² | K_1/12 ⊕ GW |
| m+2 | K_1/2 ⊕ Z/24 ⊕ Z/8 | K_1/2 ⊕ Z/12 | K_1/2 ⊕ Z/48 ⊕ Z/4 | Z/12 ⊕ W |
| m+3 | Z/2 | Z/2 | Z/2 | W |
| ≥ m+4 | 0 | 0 | 0 | W |

m = 6: b = 7: [K_2/2 ǀ K_1/24] ⊕ K_1/4 ⊕ (Z/2)²; b = 8: K_1/2 ⊕ Z/24 ⊕ Z/4; b ≥ 9 as in the column ≡ 2.

## 7. Tests

- *Over C.* The constants of finite order in weight b against the torsion of π_{i+b}(SO(n)) in Kervaire's table and the later ones, for i + b ≥ 2b − 3 (`tests/test_spin_second_sheaf.py`). Below that the two need not agree and often do not. The test sees constants only, nothing of the layers K_j, j ≥ 1. Inputs were, for odd rank, the groups for m odd; for even rank n ≡ 0 and n = 12, r = 2. **No input:** π_22(SO(20)) = Z/48 ⊕ Z/4 (Hirato–Kachi–Mukai), found from the attaching maps before the value was looked up; Z/12 and Z/12 ⊕ Z/2 for n ≡ 2 and 6, r = 2; Z/4 for r = 0; the odd rank for m even; r = 0, 1, 3 for n ≡ 0, 4.
- *The λ-algebra* gives for π_{n+2}, π_{n+3}, π_{n+4} of the stunted projective space P_n, 16 ≤ n ≤ 23, the 2-orders that the cells give here, for example 64 in π_{n+3} for n ≡ 0, 4 mod 8.
- *Real points.* For large b only copies of W are left: 2, 0, 1, 0 for odd rank and 0, 0, 0, 1 for even rank, m ≡ 0, 1, 2, 3. For 5 ≤ m ≤ 8 this is the rank of π_i of the fibre of Spin_n(R) → Spin_n(C)^{hC_2} (`motivic-groups-odd-primes.md` §4). It is a comparison and no proof, since R does not satisfy (Q̄). The C_2-atlas of Spin_n has no value in these degrees, so it tests nothing here.
- *The fibre sequence of Q_{2m}.* For m even, T is the 1-stem of Q_{2m} (without 12ν for m = 6) plus the U of m + 1. For m odd, U of m + 1 without I^{m+2} remains, and I^{m+2} = {a : aη²g = 0} is the kernel that the first unstable sheaf of S needs.
- *Spin_9*, m = 5, found in `motivic-groups-exceptional-lower.md` by F_4: K_7/2 ⊕ (K_6/8 . GW^4_5) ⊕ [K_5/2 ǀ K_4/2]. The layers are those of §1. There η_top can be corrected by the class u of GW^4_5 in weight 5, because ηu = 4γ. In general u = v∘ηη_top and ηu = 12vν, and vν generates Z/8 for m = 5. For m ≥ 9 the class v lifts to Spin_{2m−3}, so vν is in the image of π_3(P_{−1}) in π_3(P_1) = Z/8, which is 2·Z/8 (*); so 12vν = 0 and the chain stays.
- *Rationally* Spin_{2m} has the Euler class of degree m, which gives H^{m−1,m} in π_m.

## 8. What is open

- Whether the extensions by GW split in the weights that §6 does not cover.
- For the first unstable sheaf all these extensions split, in every weight (S §7). The lemma there (S §7 (ii)) may settle more of them here; this is not carried out.
- All of this without (Q̄), and Spin_7, Spin_8, Spin_9 are special cases of other notes.
- The third unstable sheaf: it needs the 2-stem on β and γ.
