# Spin_n with 2 inverted: the third unstable sheaf, and symplectic stability

**Ours, and not refereed.** Written by Claude, 2026-12-30. No source with this statement was found (no wide search). It settles the third unstable homotopy sheaf of Spin_n **with 2 inverted** only; at the prime 2 it is open. Notation of [`motivic-groups-odd-primes.md`](motivic-groups-odd-primes.md) ("O"): π_i(G)_{−b} = π_{i+b,b}(G), H^{s,w} the sheaf of H^s(−;Z(w)).

## 1. Results

k perfect, nonreal, char k ≠ 2; all sheaves with 2 inverted; every b ≥ 0.

**A.** For m ≥ 3 the map π_i(Spin_{2m−1}) → π_i(Spin) = GW^0_{i+1} is an isomorphism for i ≤ 2m−3. So away from 2 the odd spin groups are stable twice as far as integrally (classically: Harris's Spin(2m−1) ≃ Sp(m−1) at odd primes).

**B.** For m ≥ 3 and i ≤ 2m−3, π_i(Spin_{2m}) = GW^0_{i+1} ⊕ π_i(𝔸^m∖0).

**C. The third unstable sheaf.** The first unstable sheaves of Spin_{2m−1} and Spin_{2m} are π_{m−2} and π_{m−1}; the third are π_m and π_{m+1}.

- π_m(Spin_{2m−1})_{−b} = GW^{−b}_{m+1−b}, for m ≥ 3.
- π_{m+1}(Spin_{2m})_{−b} = GW^{−b}_{m+2−b} ⊕ E, for m ≥ 4 and char k = 0 (or char k = l > 0, l ≠ 2, 3, after inverting l too), with
  0 → H^{m+1−b,m+2−b}/3 → E → H^{m−2−b,m−b} → 0.

If k contains μ_3, then H^{n,n+1}/3 ≅ K^M_n/3.

**Over formally real fields** of characteristic 0, for b ≥ 1, ⟨−1⟩ splits each sheaf. The part on which it is 1 is the invariants of the value above over k(i); the part on which it is −1 is W ⊗ A_i of O §4, computed from real and complex points. (The terms GW have parts of both kinds, so W ⊗ A_i is not to be added to the value as written.)

## 2. Proof

Work over nonreal k first, with R = Z[1/2].

**The pieces.** V_j := Spin_{2j+1}/Spin_{2j−1}, j ≥ 3. It fibres over Q_{2j} = S^{2j,j} with fibre Q_{2j−1} = 𝔸^j∖0, and the boundary S^{2j−1,j} → S^{2j−1,j} is the hyperbolic form h (Wendt, Proposition 3.3; [`motivic-groups-spin-second.md`](motivic-groups-spin-second.md) §2). h has rank 2, so in DM with Z[1/2] the two middle Tate motives cancel: M(V_j) = Z ⊕ Z(2j)[4j−1].

**Effectivity.** The reduced S¹-suspension spectrum of V_j lies in SH^{S¹}(k)(2): Spin_{2j+1}(K) is transitive on Q_{2j}(K) (Witt, and spinor norms from the isotropic complement), so V_j → Q_{2j} is Zariski-locally trivial with fibre 𝔸^j∖0. The fibre is a point modulo (2), as j ≥ 2; by Mayer–Vietoris V_{j+} agrees with Q_{2j+} modulo (2), and Q_{2j} is a point there too.

**Connectivity.** So HZ_R ∧ (pt → V_j) has a (2j−1)-connective cofibre, S^{4j−1,2j} having level 2j−1. V_j is A¹-simply connected. By O, Theorem 4 (the "more precisely"), the reduced R-localized S¹-suspension spectrum of V_j is (2j−1)-connective, and by the A¹-Hurewicz theorem V_j is A¹-(2j−2)-connected away from 2.

**A.** By the fibre sequences Spin_{2j−1}/Spin_{2m−1} → Spin_{2j+1}/Spin_{2m−1} → V_j, j ≥ m, every Spin_{2j+1}/Spin_{2m−1} is (2m−2)-connected away from 2, hence so is their colimit X. The sequence Spin_{2m−1} → Spin → X gives A. ∎

**B.** In Spin_{2m−1} → Spin_{2m} → 𝔸^m∖0 the composite Spin_{2m−1} → Spin_{2m} → Spin is an isomorphism on π_i, i ≤ 2m−3, by A. So π_i(Spin_{2m−1}) → π_i(Spin_{2m}) is split injective there, the boundary maps vanish, and the sequence splits into B. (For surjectivity onto π_i(𝔸^m∖0) injectivity at i−1 is used.) ∎

**C.** The odd rank is A at i = m ≤ 2m−3. The even rank is B at i = m+1 ≤ 2m−3, and π_{m+1}(𝔸^m∖0) with 2 inverted is O §3, step 6, with d = m: for p = 3 its range is j ≤ min(m+1, 3m−4) = m+1 and e = m+2; for p ≥ 5 the range is larger and the lower layer has e = m+p−1 > m+2, H^{2e−2−j,e} = H^{m+2p−5, m+p−1}, which is 0 as its degree exceeds its weight. So only p = 3 contributes the lower layer. ∎

*Real fields.* As in the proof of O, Theorem R (b): ⟨−1⟩ splits the sheaf; the part −1 is O §4; the part +1 is the invariants of the value over k(i).

## 3. Tests

- *Against the second unstable sheaf* ([`motivic-groups-spin-second.md`](motivic-groups-spin-second.md) §1, found by cells at all primes). B at i = m−1 says π_{m−1}(Spin_{2m−1}) is stable away from 2: there U is 2-primary ✓. B at i = m says π_m(Spin_{2m}) = GW^0 ⊕ π_m(𝔸^m∖0), with 3-part K_{m+2−b}/3 ⊕ H^{m−1−b,m−b}: the table has K/12, K/24, K/48 and K/24 with exactly one factor 3 in every row, m = 6 too ✓.
- *Over ℂ.* In weight b = m+1 the constant of C is Z/3, the 3-part of π_{2m+2}(S^{2m−1}) = Z/24.

## 4. What stays open

- The prime 2 of the third sheaf: it needs the cells of Spin/Spin_n through level m+3 and the 2-stem on them.
- Whether π_{m+1}(Spin_{2m}) has the H-part split integrally.
- The even rank over nonreal fields of positive characteristic, at the characteristic and in characteristic 3: the lower layer comes from O §3, step 5, which needs char k ≠ p.

**Second reading** (2026-12-30, a separate session of Claude, asked to refute it): the argument over nonreal fields held; it found the sentence on real fields wrong (now replaced), the hypothesis on the characteristic in C too weak (now char 0), and asked for a better reason for local triviality. Not checked by the reader: the cited theorems and O §4.
