# Proofs of our values away from small primes

The tables `*_away_from_*` of the motivic groups and of $S^{3,2}$, and three families that sharpen the first unstable sheaves, are ours and marked "concluded here". This note has the proofs. The integral values are in [`motivic-groups-proofs.md`](motivic-groups-proofs.md).

**Ours, and not refereed.** Written in one session of Claude on 2026-12-26 and gone through step by step in another. No mathematician has read them. **The values are localized, not the groups.** Over nonreal fields §1 rests on one preprint of November 2026, Bachmann–Hopkins; we read
the statements that are used, not all of their proofs.

**Notation.** S^{2d−1,d} = 𝔸^d∖0; π_i(G)_{−b} = π_{i+b,b}(G). H^{s,w} is the sheaf of H^s(−;Z(w)), H^{s,w}/p that of H^s(−;Z/p(w)); both are 0 for s > w, and contraction takes (s,w) to (s−1,w−1). "Nonreal" means that −1 is a sum of squares; every field of positive characteristic is.
G is split, simple and simply connected, with degrees d. Its torsion primes are 2 (not for SL and Sp), 3 (for F₄ and E) and 5 (for E₈).
ABH = Asok–Bachmann–Hopkins, arXiv 2306.04631v3; AFH = Asok–Fasel–Hopkins, arXiv 1909.05185v3; AFH2 = arXiv 2008.03363v3; AFW = Asok–Fasel–Williams, arXiv 1804.05030v2.

## 1. The rule

Let e = d+p−1. For a degree d of G call (d,p) *free* if e is not a degree of G. For Spin_{2m} the degree m of the Pfaffian counts separately: it is always free, and it is no target.

**Theorem R.** Let k be perfect and N be the product of 2, the torsion primes of G and the odd primes p < (i+3)/2, and i ≥ 1. Suppose
(a) k is nonreal, any characteristic, b ≥ 0; or (b) char k = 0 and b ≥ 1. Then π_i(G)_{−b}[1/N] is the direct sum of W ⊗ A_i in case (b) (0 if k is not formally real), A_i = π_i fib(K → U^{hC₂})[1/N], and of a sheaf with a finite filtration whose layers are
- **H^{2d−1−i−b, d−b}[1/N], one for each degree d of G**, and
- **H^{2e−2−i−b, e−b}/p, one for each free (d,p), p ∤ N** (only d ≤ i+3−p ≤ p contribute).
A layer belonging to d or e lies below those of smaller degree. For p with i = 2p−3 (the end of the range) we need char k ≠ p, and not E₆ at p = 5, i = 7, where the link of the degrees 5 and 9 was not computed; there is then one more layer K^M_{2p−b}/p at the bottom, if p+1 is not a degree of G (two for Spin₄).
So for given i everything is read off from the list of degrees and from rank data of compact groups.

*Proof.* Work with Z[1/N]. Let Y be the fibre of ∏_d K(Z(d),2d−1) → ∏_{(d,p), d≤p} K(Z/p(e),2e−1), with components P¹x_d if (d,p) is free and P¹x_d − c·red(x_e), c a unit, if not (for Spin_{2m} in a basis adapted to the Pfaffian). By §3, step 7 (p-locally for every p ∤ N) G → Y is an isomorphism on π_i. (The pairs must be restricted to d ≤ p: c = ±(d−1) is 0 mod p for d = p+1. Nothing is lost, since a pair contributes to π_i only for d ≤ i+3−p ≤ p.) Filter Y by degree: Y_{≥e} is the part with x_d = 0 for d < e and with the targets of degree ≥ e. The layer of a degree e is fib(K(Z(e),2e−1) → ∏K(Z/p(e),2e−1)), the product over the p for which e is a target; the map is reduction, so the fibre is K(Z(e),2e−1) again, included by the product of these p. The layer of a free target is K(Z/p(e),2e−2). The connecting maps factor through P¹ on the classes x_d over fields. P¹ = 0 on H^\*(F;Z/p(*)): for char F = p source or target is 0; else adjoin ζ_p (degree prime to p), write a class as τ^a·(symbol); P¹(symbol) = 0 for reasons of degree, P¹τ ∈ H^{2p−2,p}(F) = 0, and P¹ is a derivation. A map of strictly 𝔸¹-invariant sheaves that is 0 on fields is 0. So every step is a short exact sequence. Contraction is exact.
In case (b), away from 2, ⟨−1⟩ splits the sheaf. The part −1 is the Witt theorem (§4). The part +1 of F is the C₂-invariants over F(i), where (a) holds; the filtration comes from G → Y, defined over k, and H^{s,w}(F(i))^{C₂} = H^{s,w}(F) by transfer. The last clause is §3, step 8. ∎
**Which (d,p) are free, for p ∤ N.** SL_n: d+p−1 > n. Sp_{2m}, Spin_{2m+1}: d+p−1 > 2m, d even. Spin_{2m}: d+p−1 > 2m−2, d even; and d = m (Pfaffian). Exceptional groups: whenever e is no degree. For this one needs c ≠ 0 whenever d ≤ p−1 and e are degrees; classical groups: P¹c_d = ±(d−1)c_e modulo products; exceptional groups: computed, 31 pairs, all linked: P¹s_d = d·s_e for the power sums over the weights of the smallest representation, and s_e is indecomposable if it is not 0 at an eigenvector, for a primitive e-th root of unity, of an element of the Weyl group. The program is not kept.
**Positive characteristic:** (a) applies to every perfect field and all b ≥ 0, for the primes p ≠ char k; W is 2-primary torsion, so no Witt term. For p = char k the proof below does not run (steps 5 to 7 use P¹); §3a covers π_3 of S^{3,2} and SL_3.
**Where it ends:** the primes 2, the torsion primes and 3 ≤ p < (i+3)/2. For i ≤ 3 only 2 is lost, for i ≤ 7 only 2 and 3, apart from the torsion primes.

*Examples* (b ≥ 1, char 0, away from 6; from `scripts/odd_prime_rule.py`):
π_4(SL_3)_{−b} = K^M_{6−b}/5 for b ≥ 2; π_6(SL_4)_{−b} = W ⊕ (K^M_{8−b}/5 and K^M_{8−b}/7) for b ≥ 7; π_3(F_4)_{−b} = W; π_4(E_6)_{−b} = K^M_{5−b}; π_2, π_3 and π_4 of E_7 are 0.
Away from 2: π_3(SL_3)_{−b} has the layers K^M_{6−b}/3, K^M_{5−b}/3, H^{3−b,4−b}/3, H^{2−b,3−b}.

The tables are the output of `scripts/odd_prime_rule.py`; `tests/test_odd_prime_rule.py` compares them.

## 2. A Whitehead theorem at odd primes

**Lemma 3.** For $G$ split simply connected, the reduced suspension spectrum $\Sigma^\infty_{S^1}G$ lies in $SH^{S^1}(k)(2)$.
*Proof.* For $\operatorname{SL}_n,\operatorname{Sp}_{2n},\operatorname{Spin}_n,G_2$ this is Asok–Bachmann–Hopkins (ABH), arXiv 2306.04631v3, Prop. 3.3.10. In general use the Bruhat cells. Those of codimension $c\ge2$ contribute Thom spaces in $SH^{S^1}(k)(c)$. The open cell is $T$ up to $\mathbb{A}^1$, and modulo $SH^{S^1}(k)(2)$ its reduced part is $\mathbb{G}_m^{\oplus r}$. The $r$ cells of codimension 1 give $(S^{2,1})^{\oplus r}$ modulo $SH^{S^1}(k)(2)$. So modulo $SH^{S^1}(k)(2)$ the spectrum is the cofibre of a map $(S^{1,1})^r\to(S^{1,1})^r$. A unit $u$ acts on $\mathbb{G}_m$ there by $\langle u\rangle=1+\eta[u]=1$, because $\eta[u]$ factors over $\mathbb{G}_m^{\wedge2}$. So the map is the integer matrix of the orders of the characters of $T$, as units of the big cell, along the $r$ divisors. From $0\to X(T)\to\bigoplus\mathbb{Z}D_i\to\operatorname{Pic}G=0$ (units of $G$ are constant) this matrix is invertible. ∎

**Theorem 4.** $k$ perfect and nonreal, $\frac12\in R$. Let $f:X\to Y$ be a map of connected $\mathbb{A}^1$-simple spaces whose reduced $S^1$-suspension spectra lie in $SH^{S^1}(k)(2)$, after $R$-localization, and suppose $H\mathbb{Z}_R\wedge f$ is an equivalence. Then $f$ is an equivalence after $R$-localization.
More precisely: if $H\mathbb{Z}_R\wedge\operatorname{cof}(f)$ is $n$-connective, so is the $R$-localized $\operatorname{cof}(\Sigma^\infty_{S^1}f)$.
*Proof.* Let $C$ be this cofibre, bounded below, and $\pi_m(C)\ne0$ its lowest sheaf, $m<n$. By ABH Theorem 2.2.30 ( $\epsilon(k)\le2$ for every perfect field) $\pi_m(C)=\pi_m(\omega^\infty\sigma^\infty C)$, so $\sigma^\infty C\in SH(k)$ has a nonzero lowest homotopy module $M$. Over every field $F\supset k$, $GW(F)\otimes R=R$, so $h=2$ is a unit, and $\eta h=0$ gives $\eta=0$ on $M$. The lowest homotopy module of $\sigma^\infty C\wedge H\mathbb{Z}$ is $M/\eta=M$, as $\underline\pi_0(H\mathbb{Z})_*=\mathbf K^M_*=\mathbf K^{MW}_*/\eta$. It is not 0, a contradiction. So $f$ is an equivalence on $R$-local $\mathbb{A}^1$-homology, and the Whitehead theorem for simple spaces (AFH Thm 4.2.2, with 4.3.9 and 4.3.10) finishes the proof. ∎

## 3. The p-local tower

*Inputs:* [BaH] = Bachmann–Hopkins, arXiv 2611.02320v1: Lemma 2.7 (k nonreal, p odd: a map of nilpotent limit-determined p-local spaces that is an equivalence on HZ_(p) is one); Cor. 2.17 (HZ of a fibre is the cobar construction); Cor. 2.35 (HZ_{\*\*}Ω^{1,1}S^{2n−1,n} = HZ_{\*\*}[b], b primitive of bidegree (2n−2,n−1)). [ABH] 2306.04631v3, Thm 2.2.30. AFH2 2008.03363v3, Lemma 2.2.10. For char k ≠ p the motivic Steenrod algebra (Hoyois–Kelly–Østvær) with Adem relations; for these no source was opened.
1. *H-spaces.* Away from 2, k nonreal, S^{2m−1,m} × ΩS^{4m−1,2m} → ΩS^{2m,m} (bottom cell, loops on the Whitehead square) is an equivalence, as [x,x] = 2x² in the tensor algebra. So 𝔸^m∖0 is an H-space, m ≥ 2.
2. *Exchange of a circle.* So the unit S^{2n,n} → Ω^{1,1}S^{2n+1,n+1} extends to g: JS^{2n,n} → Ω^{1,1}S^{2n+1,n+1}. Both sides have one cell S^{2ni,ni} for each i ≥ 0 and the divided power algebra as cohomology in Chow degree 0, and g preserves the generator up to a unit. So g is an equivalence.
3. *First unstable cell.* HZ[ΩJS^{2n,n}] is the cobar construction of C = HZ_(p)[JS^{2n,n}] = ⊕S^{2nm,nm}. The filtration by effective covers is multiplicative on cellular Tate modules. Its graded object lies in ⊕ of Tate twists, where after the even shear S^{2w,w} ↦ weight w the coalgebra is discrete and flat over Z_(p), hence formal: Z_(p)[t], t primitive. Cotor over it is dual to Tor over Γ[x]. In internal degree m it is Z_(p) in degree 1 for m = 1, 0 for 1 < m < p, Z/p in cobar degree 2 for m = p, and for m > p it sits in cobar degree ≤ 1+2⌊m/p⌋. A class of cobar degree r in S^{2nm−r,nm} has connectivity nm−r. So the cofibre of S^{2n−1,n} → ΩJS^{2n,n} has HZ-homology beginning with HZ/p in degree pn−2 and twist pn.
4. *Range.* Compose with Ωg: S^{2d−1,d} → Ω^{2,1}S^{2d+1,d+1} is an isomorphism on π_j for j ≤ pd−4, onto for pd−3. The later stages Ω^{2i,i} begin in degree ≥ pd−3+(p−1)i. So π_j(𝔸^d∖0)_(p) is the P¹-stable sheaf for j ≤ pd−4.
5. *Stable sheaf (Lemma S, char k ≠ p).* Let Y = fib(P¹: HZ_(p) → Σ^{2p−2,p−1}HZ/p), E = cof(1_(p) → Y). Rationally 1 = HQ, so E is torsion. By the Adem relations P¹P¹ = 2P², P¹β, βP¹, … the lowest class of H^\*(E;Z/p) is 2P¹β − βP¹, in simplicial degree 2p−2 and twist 2p−2. So E is (2p−2)-connective (integrality: the class has a non-zero Bockstein, and π_{2p−3}(E) would be p-divisible torsion).
6. *Spheres.* By 4 and 5, 𝔸^d∖0 → Y_d = fib(P¹: K(Z_(p)(d),2d−1) → K(Z/p(e),2e−1)) is an isomorphism on π_j for j ≤ min(d+2p−5, pd−4), onto one degree further. P¹ = 0 on fields (§1). This gives 0 → H^{2e−2−j,e}/p → π_j → H^{2d−1−j,d} → 0.
7. *Groups.* H^{\*,\*}(G;Z_(p)) = H^{\*,\*}(k) ⊗ Λ(x_d). P¹x_d = c_dx_e by primitivity. Let Y_G be the fibre Y in §1, for d ≤ p−1 (enough for i ≤ 2p−4; for i = 2p−3 the pair d = p is added, with the layer K^M_{2p−1−b}/p, a unit multiple c = ±(p−1) in the classical groups). A pull-back of Y_{d,e} → K_e along S^{2e−1,e} → K_e is a fibration over a suspension, so below degree 2p−2 the homology of Y_{d,e} has the cells 1, x_d, x_e, x_dx_e; the same for the product. So G → Y_G is an HZ-isomorphism below degree 2p−2, and by [BaH] 2.7 in the relative form of Theorem 4 (§2) an isomorphism on π_j, j ≤ 2p−4.
8. *α₁².* In degree 2p−2 the cofibre of G → Y_G has at most the cell of 5, reached from SL_2. It gives K^M_{2p}/p → π_{2p−3}(G), generated by α₁². If p+1 is a degree, α₁ dies in G. If not, SL_2 is a p-local factor (p ≥ h), or G = G_2, p = 3, where G_2/SL_2 ≃ S^{11,6} away from 2 and π_4(S^{11,6}) = 0. In SL_2 the map from π_{2p−2} of the stable sphere to K^M_{2p}/p is 0: on the relation cell because α₁² ≠ 0 on S^{3,2} (AFH2) and = 0 stably; on H^{2,p+1}/p because K^M_{2p−2} of a cyclotomic field mod p is 0; the rest is p-divisible. ∎

## 3a. The characteristic itself, in degrees up to 3

Let k be perfect of characteristic p ≥ 5.

**Lemma C.** The unit 1_(p) → HZ_(p) is an isomorphism on the homotopy sheaves π_s for s ≤ 2, in all weights.
*Proof.* It is enough to look at fields F finitely generated over k, and p-locally W(F) = 0. By Bachmann–Hopkins (2611.02320v1), Theorem 7.8 (stated for every field of characteristic p; we use it for F, which need not be perfect, and did not check the convergence results its proof cites), π_{\*\*}1^∧_p ≅ Ext(BP_\*BP) ⊗ K^M_\*(F)^∧_p (derived; K^M_\* has no p-torsion). The lowest p-primary class, α₁, lies in simplicial degree p−2 ≥ 3, so π_s(1^∧_p) = 0 for s = 1, 2, and π_3 is α₁ ⊗ K^M/p for p = 5 and 0 for p ≥ 7. By Geisser–Levine π_s(HZ^∧_p) = 0 for s ≠ 0. So for s = 1, 2 a homotopy group A of 1_(p) has derived p-completion 0 in degree 0, hence A is p-divisible, and its Tate module, which is torsion-free, is a quotient of π_{s+1}(1^∧_p): that is 0 for s = 1 and killed by p for s = 2. So A is uniquely p-divisible, a ℚ-vector space. The same holds for π_s(HZ_(p)), s ≥ 1, as H^{q,w}(F;Z/p) = 0 for q ≠ w. Rationally 1 = HQ, so the map is an isomorphism for s = 1, 2; for s = 0 both sides are K^M_(p), and below 0 both are 0. ∎

**Spheres and SL_3.** Steps 1 to 4 of §3 use no reduced power operation. So π_j(𝔸^d∖0)_(p) = H^{2d−1−j,d} for j − d + 1 ≤ 2 and j ≤ pd−4. For d = 2 this gives π_3(S^{3,2})_(p) = H^{0,2}, whose contractions H^{−b,2−b} are 0 or have s ≤ 0 < w. For SL_3 the fibre sequence SL_2 → SL_3 → 𝔸³∖0 gives, p-locally, the exact sequence H^{1,3} → H^{0,2} → π_3(SL_3) → H^{2,3} → H^{1,2}; contracting b ≥ 1 times, π_3(SL_3)_{−1} = K^ind_3 (the last map goes to H^{0,1} = 0) and π_3(SL_3)_{−b} = 0 for b ≥ 2.

**The exceptional groups.** The π_2 cells of F₄, E₆, E₇, E₈ involve no pair (d,p), and for E₆, E₇, E₈ they are also the integral values of [`motivic-groups-grassmannian.md`](motivic-groups-grassmannian.md), for F₄ (char k ≠ 2) those of [`motivic-groups-proofs.md`](motivic-groups-proofs.md) §8. π_3 of G₂ and F₄ in characteristic p ≥ 5 is **not** proved here, and the tables do not claim it.

## 4. The Witt part away from 2

**Theorem.** Let k be a field of characteristic 0, G split, semisimple, simply connected, U its compact form, K ⊂ U the maximal compact subgroup of the real split form, C₂ acting on U by complex conjugation, i ≥ 1, b ≥ 1. On π_i(G)_{−b}[1/2] the class ⟨−1⟩ ∈ GW(k) acts as an involution, and its (−1)-part is **W ⊗ π_i(fib(K → U^{hC₂}))[1/2]**. If −1 lies in the Weyl group, this is W ⊗ π_{i+1}(U/K)[1/2].
*Inputs:* Asok–Bachmann–Elmanto–Hopkins 2501.15651v1 (real étale sheaves are ρ-local; over ℝ: real points); Levine math/0510334 (E ∈ D(1) iff E(Δ^\*_{0,K}) = 0 for all function fields K); ABH 2.1.6, 2.2.5, 2.2.6, 3.2.9, 3.2.12; AFH 1909.05185 4.3.9, 4.3.11; Blomquist–Harper 1612.08623 Thm 3.20.
*Proof.* Invert 2. For a space or S¹-spectrum X let LX(V) = X(V⊗k(i))^{hC₂}, FX = fib(X → LX).
(1) Stable. Let E ∈ D(1) (generated by the 𝔾_m∧V₊) be bounded below. FE ∈ D(1), since the semi-localized simplices are compatible with the finite extension. (π_jFE)_{−1} vanishes on k(i)-schemes; there transfer∘restriction is ⟨2⟩+⟨−2⟩, a unit times h, so h = 0 and ⟨−1⟩ = −1, and ρη = −2 is invertible. So Ω_{𝔾_m}FE is ρ-local, hence real étale; the cofibre of ρ: Ω_{𝔾_m}FE → FE lies in D(1) and is orthogonal to it, so it is 0. Thus FE is real étale, and FE = fib(L_rét E → L_rét LE). L_rét LE = E(ℂ)^{hC₂}: both sides commute with colimits, as 2 is inverted, and for E = Σ^∞V₊ the real points of the Weil restriction of V_{k(i)} are V(ℂ). So FE = fib(E(ℝ) → E(ℂ)^{hC₂}), constant.
(2) Unstable. For X simply connected with Σ^∞X built from 𝔾_m∧V₊ (no desuspension), X = Tot (Ω^∞Σ^∞)^{•+1}X: the connectivity of the total fibres grows by one with each cube, stalkwise, and survives 𝔸¹-localization. F commutes with limits and Ω^∞, realization commutes with Ω^∞Σ^∞, and Tot converges for X(ℝ), X(ℂ). So FX is the constant real étale sheaf fib(X(ℝ) → X(ℂ)^{hC₂}).
(3) X = BG qualifies: the big cell of G contributes 𝔾_m^{∧j}, j ≥ 1, the other Bruhat cells of codimension c the spheres S^{c}∧𝔾_m^{∧c}∧(𝔾_m^r)₊. On LX the class ⟨−1⟩ acts as 1, on FX as −1. For general k compare with Q and ℝ: Sper Q is one point.
(4) If −1 ∈ W(G), the involution is inner, so U^{hC₂} = U away from 2. ∎
*Closed forms*, [1/2]: SL_n, n odd: 0. SL_{2m}: π_i(S^{2m−1}) ⊕ π_{i+1}(S^{4m−1}). Sp₄ = Spin₅: Z for i = 1, π_{i+1}(S⁷) for i ≥ 2. Sp₆: Z, then π_{i+1}(S⁶) ⊕ π_{i+1}(S⁷). Spin₇: π_i(S³)² ⊕ π_{i+1}(S⁷) ⊕ π_{i+1}(S^{11}). Spin₈: that ⊕ π_i(S³) ⊕ π_{i+1}(S⁷). G₂: π_i(S³) ⊕ π_{i+1}(S^{11}). F₄: π_i(S³) ⊕ π_{i+1}(F₄/Sp(3)). Sp_{2n}: π_{i+1}(Sp(n)/U(n)). For SL_n: V_{odd} = SU(2m+1)/SU(2m−1) has C₂-invariant part S^{4m−1}, equal to SO(2m+1)/SO(2m−1) away from 2 (c_{2m} restricts to ±p_m); induct.

*Spheres.* The proof covers S^{p,q} with p−q ≥ 2 and q ≥ 1, as it is simply connected and Σ^∞S^{p,q} is built from 𝔾_m∧V₊. C₂ acts on S^{p,q}(ℂ) = S^p with degree (−1)^q, and S^{p−q} → S^p is null. So the (−1)-part of π_i(S^{p,q})_{−b}[1/2] is W ⊗ (π_i(S^{p−q}) ⊕ π_{i+1}(S^p)^+)[1/2], where π_\*(S^p)^+ is all of π_\*(S^p) for q even, 0 for p and q odd, and the part from ΩS^{2p−1} for p even and q odd.

*A test of the integral values.* `tests/test_real_points.py` counts the free summands W, I^j, GW, K^MW (and GW^j_i with j ≡ i mod 4) in every value of the atlas for the split groups and for S^{p,q} that holds over formally real fields and has a closed form, in the weights b ≥ 1, and compares with this theorem: 129 rows, no difference. Among them are π_5 and π_6 of E_7, π_7 and the zeros of E_8, π_4 and π_5 of E_6, F_4, Spin_n (for 8 | n without the sheaf π_{n/2−1}, which has no closed form over these fields), the three unstable sheaves of Sp_{2m}, and the first stem of S^{p,2}. The torsion agrees too, away from 2: W/2^m m! in degree 2m (m even) and W/2^{m+1}(m+1)! in degree 2m+2 (m odd) belong to π_{2m}(U(m)) = Z/m! and π_{2m+2}(U(m)) = Z/((m+1)!/2). The proofs of these values do not use the theorem, but some of them take a signature from real points.
What the test does not see: everything at the prime 2, the layers on which ⟨−1⟩ acts as 1, and the values that need an algebraically closed subfield. There is no shorter rule "K^MW gives Z, K^M/2 gives Z/2" for the single sheaves: π_2(S^{3,2}) contains W in high weights, but S^{3,2}(ℝ) = S¹ has π_2 = 0. The real points of K(Z(2),3) have a π_3 = Z that cancels it (Asok–Bachmann–Elmanto–Hopkins, Theorem 7.15).

*A consequence.* The first stem of S^{p,2}, p ≥ 5, contains a W of rank 1 in all weights b ≥ 1 over formally real fields, since π_p(S^p) = Z and q = 2 is even; for q ≥ 3 and p−q ≥ 3 there is none. The stable first stem has none. This is the layer I^{5−b} of [`motivic-groups-small-rank.md`](motivic-groups-small-rank.md) §8, found without the EHP sequence.

## 5. The first unstable extension splits at odd primes

**Theorem.** k perfect (finite fields by [`motivic-groups-proofs.md`](motivic-groups-proofs.md) §17), char ≠ 2, l odd, n ≥ 3, m the l-part of n!, A = K^M_{n+1}/m. The push-out of 0 → S_{n+1} or T_{n+1} → π_{n−1}(SL_n) → K^Q_n → 0 to A splits.
*Proof.* (0) S_{n+1}/m = A by Suslin's conjecture at l (AFW, Thm 2.3.8, and Feng–Yang–Yin or our second proof). For B strictly 𝔸¹-invariant and a ≥ 1, Ext¹(K^MW_a,B) = 0, as H^{i+1}(S^i∧𝔾_m^a,B) = H¹(k,B_{−a}) = 0; hence, if η = 0 and 2 is invertible on B, Ext¹(K^M_a,B) = 0 and Ext¹(K^M_a/m,B) is a quotient of a subgroup of B_{−a}(k).
(1) Let c = c_{n+1}: BSL → K(A,n+1), X its fibre. Homotopy with coefficients Z/m gives 0 → A → π_n(X;Z/m) → P_n → 0, P_n = K_n(−;Z/m), since c_{n+1} is divisible by n! on K_{n+1}(−;Z/m). (Products of Chern classes vanish: on suspensions, and on P²(m) because x₁² = 0 for m odd; this also makes the group abelian for n = 3.) BSL_n → X shows that the extension of the theorem is the pull-back of this class c̃ ∈ Ext¹(P_n,A). ψ^κ, κ a generator of (Z/l²)^×, acts on c_{n+1} by κ^{n+1} up to products, so ψ^{κ*}c̃ = κ^{n+1}c̃.
(2) If μ_m ⊂ k₁, k₁ algebraic over its prime field, P_n = ⊕_jβ^jK^M_{n−2j}/m, and Ext¹ of the j-th summand is a quotient of a subgroup of K^M_{2j+1}(k₁)/m = 0 for j ≥ 1 (cd_l ≤ 2). On the summand j = 0 the operation is κ^n ≠ κ^{n+1} mod l. So c̃ = 0.
(3) Descent. k₀ = Q(ζ_l) or F_p(ζ_l); k·k₀/k has degree prime to l. E = k₀(μ_m), π: Spec E → Spec k₀. A → π_\*π^\*A is injective (Prop. B: K^M_n(F)/p^v → K^M_n(F(μ_{p^v}))/p^v is injective for ζ_p ∈ F, p odd), with cokernel B. As c̃ dies over E, it comes from Hom(P_n,B). P_n is generated by K^M_n/m and transfers of symbols times β_j, j ≥ 1, from k₀(μ_m^{⊗j}) (Kahn 1993, Thm 1, with the norm residue theorem and the motivic spectral sequence). A map from such a transfer to B is an element of a quotient of ∏K^M_{2j+1}(E)/m = 0. So Hom(P_n,B) ⊂ Hom(K^M_n/m,B), on which ψ^κ is κ^n. Hence c̃ = 0. If char k = l, K^Q_n/K^M_n is uniquely l-divisible and (0) suffices. ∎
*Sp.* π_{2n}(Sp_{2n}) → π_{2n}(SL_{2n+1}) → K^M_{2n+2}/(2n+1)!, restricted to K^MW_{2n+2}, is the unit multiple of the projection away from 2, as Sp_{2n+2}/Sp_{2n} = SL_{2n+2}/SL_{2n+1}. *Boundary.* The class of the extension is 2-primary, so H^i(X,K^Q_n) → H^{i+1}(X,S_{n+1}) is 2-primary torsion.

**Lemma P.** Let B be strictly 𝔸¹-invariant over a perfect field k₁, a ≥ 1.
(1) Ext¹(K^MW_a, B) = 0, and Hom(K^MW_a, B) = B_{−a}(k₁).
(2) Ext¹(K_a, B) is a quotient of Hom(I^{a+1}, B) ⊂ B_{−a−1}(k₁). It is 0 if 2 is invertible on B and η is 0 on B.
(3) If mB = 0, Ext¹(K_a/m, B) is an extension of a subgroup of Ext¹(K_a, B) by a quotient of Hom(mK_a, B) ⊂ B_{−a}(k₁).
For a = 0, with Z for K₀: Ext¹(Z, B) = 0 and (3) holds.
*Proof.* (1) X = S^i∧G_m^{∧a}, i ≥ 2, is (i−1)-connected with π_i = K^MW_a (Morel). So Hom = H^i(X,B) = B_{−a}(k₁), and Ext¹(K^MW_a,B) = H^{i+1}(K(K^MW_a,i),B) injects into H^{i+1}(X,B) = H¹(k₁,B_{−a}) = 0, as the cofibre of X → K(K^MW_a,i) is (i+1)-connected. (2) 0 → I^{a+1} → K^MW_a → K_a → 0, and I^{a+1} is a quotient of K^MW_{a+1}. If 2 is invertible on B and η acts as 0 on it, h = 2 is 0 on maps from I^{a+1} = K^MW_{a+1}/h, so there are none. (3) 0 → mK_a → K_a → K_a/m → 0, and mK_a is a quotient of K_a. For a = 0, H¹(k₁,B) = 0. ∎

**Proposition B and its proof** (F a field, char F ≠ p, p odd, ζ_p ∈ F; K_n = K^M_n; F_t = F(μ_{p^t})).

**Lemma 1.** E/F cyclic of p-power degree with character χ, w ≥ 0, H(F) = H^{w+1}_ét(F, Q_p/Z_p(w)). Then ker(H(F)→H(E)) = χ∪K_w(F), and χ∪t = 0 iff t ∈ N_{E/F}K_w(E) (p-locally).
Proof. H(F) = H^{w+2}_ét(F, Z_(p)(w)), since étale and Nisnevich cohomology agree rationally. Let G = Gal(E/F), J = Z[G]/Z·N; for G cyclic J ≅ ker(Z[G] → Z). Tensor 0→Z→Z[G]→J→0 and 0→J→Z[G]→Z→0 with Z_(p)(w).
As H^{w+1}_ét(E, Z_(p)(w)) = 0, the first gives H^{w+1}(F, J(w)) = ker(H(F)→H(E)), the second H^{w+1}(F, J(w)) = K_w(F)/N K_w(E). The composite is the cup product with the class of G in H²(G,Z) = H¹(G,Q/Z), which is ±χ. ∎

Let F_t = F(μ_{p^t}), m maximal with F_m = F, and v > m. F_v/F is cyclic of degree p^{v−m}.

**Lemma 2.** If d ∈ K_n(F) dies in K_n(F_v)/p, then d ∈ pK_n(F) + K_n(F)[p^{v−1}].
Proof. ζ_p ∈ F turns d mod p into d′ ∈ H^n(F, Z/p(n−1)). The map i to H(F), w = n−1, is injective: its kernel is the cokernel of p on K_{n−1}(F)⊗Q_p/Z_p, which is divisible.
By Lemma 1, i(d′) = χ_v∪t. As p·i(d′) = 0 and pχ_v is the character of L = F_{v−1}, t = N_{L/F}t′. So i(d′) = N_{L/F}(χ_v|_L ∪ t′). χ_v|_L has order p and is the Kummer character of α = ζ_{v−1}, up to a unit.
Hence d ≡ unit·N_{L/F}({α}t′) mod p, and p^{v−1}{α} = 0. ∎

**Proposition.** K_n(F)/p^v → K_n(F_v)/p^v is injective for all v, n.
Fact: K_n(F_v)[p^s] = {ζ_s}K_{n−1}(F_v) for s ≤ v (Bockstein of H^{n−1,n}(F_v; Z/p^s) = τK_{n−1}/p^s).
Induct on v; v ≤ m is trivial. Let c ∈ K_n(F), c = p^v w over F_v.
(i) *Over F′ = F_{v−1}, c ∈ p^{v−1}K_n(F′).* Lemma 2 for F′ (where L = F′) gives c = {ζ_{v−1}}z + pc′. Over F_v, p({ζ_v}z + c′ − p^{v−1}w) = 0, so {ζ_v}z + c′ ∈ p^{v−1}K_n(F_v), because {ζ_1} = p^{v−1}{ζ_v}. Take the norm to F′. For p odd Nζ_v = ζ_{v−1} and we get c ∈ p^{v−1}K_n(F′).
(ii) *Over F.* By induction c = p^{v−1}d, d ∈ K_n(F). Over F_v, d − pw is killed by p^{v−1}, so d ∈ pK_n(F_v) + {ζ_{v−1}}K_{n−1}(F_v) = pK_n(F_v). By Lemma 2, d ∈ pK_n(F) + K_n(F)[p^{v−1}], so c ∈ p^vK_n(F). ∎

## 6. The sheaves T′ of Sp_{2n}

**Theorem.** char k ≠ 2. T′_{2n+2} = coker(φ: K^Sp_{2n+2} → K^MW_{2n+2}).
(i) k ⊃ μ_{2^∞}, k perfect: T′ = K^MW/(2n+1)! for n even, K^MW/2(2n+1)! for n odd.
(ii) Every perfect k: in weights ≥ 2n+3, T′ is W/2ⁿn! for n even and W for n odd.
*Proof of (i) at 2.* Let E₀ = Q(μ_{2^∞}), F ⊃ E₀ finitely generated, q = 2^r large.
1. Σ^∞₊Bμ_{2^∞} → K(F) and Snaith's theorem (Bhatt–Clausen–Mathew 2001.11622v2, §3) give KU₂^ → L_{K(1)}K(F). Duality of lines is inversion on μ_{2^∞}, strictly on classifying spaces, so the map is C₂-equivariant for the *unshifted* duality; over ℂ the same map gives the usual C₂-action on KU.
   *The shifted dualities.* K^{[1]} is an invertible C₂-equivariant K-module with underlying module K. In GW^{[1]}_0(Z[1/2]) the class of the hyperbolic plane H(1) = H(F(1)) is 0, so the unit of K, a class on the underlying spectrum (C₂₊ → S^{1−σ}), extends to a class S^{1−σ} → K^{[1]} that is a unit on underlying modules. It is defined over Z[1/2], so K^{[m]} ≃ Σ^{m(1−σ)}K as Borel C₂-K-modules, naturally in the ring. Hence the equivariant map of constants exists for all m and commutes with F, H and η, which are the maps of the cofibre sequence C₂₊ → S⁰ → S^σ.
   With the homotopy fixed point theorem (Berrick–Karoubi–Schlichting–Østvær 1011.4977v3, Thm 2.2, 3.7) this gives GW^{[m]}(ℂ;Z/q) → GW^{[m]}(E₀;Z/q) for all m.
2. K_a(F)/q is free over Z/q. With lifts s_α ∈ K^MW_a(F) of bases, ⊕Σ^aGW^{[m−a]}(ℂ;Z/q) → GW^{[m]}(F;Z/q) is an equivalence: on K-theory by K_n(F;Z/q) = ⊕β^jK^M_{n−2j}(F)/q; for Witt groups by I^a/I^{a+1} = K^M_a/2; in between by the triangles GW^{[m]} → K → GW^{[m+1]} and 4-periodicity.
3. For fixed z, s ↦ φ(sz) is an element of K^MW_{N−a}(E₀)/q, N = 2n+2. It is 0 for N−a ≥ 2 (cd₂(E₀) = 1), and for N−a = 1 because the source or the Milnor component is 0 and the Witt component is killed by a power of η, on which I^N embeds. For a = N it is multiplication by the rank (2n+1)! (n even), 2(2n+1)! (n odd), as 2 = 0 in W(E₀). At odd primes use S_N. ∎
*Proof of (ii).* The N-fold contraction of φ is a GW-linear map GW^{−2n}_0 → GW. For n odd the source is Z, generated by the hyperbolic plane, with image (2n+1)!h, which is 0 after one more contraction. For n even it is GW, and φ(1) = e has rank ±(2n+1)! (complex points) and signature ±2ⁿn! (real points: the product of n+1 copies of β on HP¹(ℝ) = S² is ±2ⁿ times a generator of K̃(S^{2n+2}), and c_{n+1} on it is n!). e is defined over Z[1/2], W(Z[1/2]) = Z ⊕ Z/2, and the Z/2 does not occur (below). So e = ±2ⁿn! in W. ∎
For Sp_n this means π_n(Sp_n)_{−b} = W/2^{n/2}(n/2)! (4 | n) or W (n ≡ 2 mod 4) for b ≥ n+3, since the quotient W^{1−n} is 0.

**The class of e over every k of characteristic ≠ 2, n even: e = ±2ⁿn! + b·h up to a unit of GW(k).**
1. The Thom class of the universal rank-2m symplectic bundle restricts to a unit on the bottom cell, so the image of e under GW(k) ≅ KO_{0,0}(k) is, up to a unit, the top Borel class b_m of V = H_1⊠…⊠H_m in KO, m = n+1.
2. GW^±(X) is a λ-ring for every Z[1/2]-scheme X (Fasel–Haution, arXiv 2005.08871v3, Theorem 4.2.5), and λ²H_i = 1. So ψ^r(H_i) is the Dickson polynomial D_r(H_i), with integer coefficients, and ψ^r(V) = ∏ψ^r(H_i).
3. By the symplectic splitting principle and the Cartan formula (Panin–Walter 1011.0649v2, Theorems 10.2 and 10.5) V splits into rank-2 summands F_j, and b_m is the m-th elementary symmetric function of the F_j − p, with p the trivial symplectic plane (b_1(F) = F − p in KO^{4,2}: Panin–Walter 1011.0650v2, §9 before Proposition 9.9). On a smash product of suspensions decomposables vanish, so ±m·b_m = Σ_j(F_j−p)^m.
4. With H_i = p + x_i, x_i² = 0, the coefficient of x_1⋯x_m is Σ_k C(m,k)(−p)^{m−k}Σ_{i<k/2} C(k,i) D'_{k−2i}(p)^m, an element of Z[p], where p² = 2h. Its even part lies in Z ⊕ Z·h: the form ⟨2⟩ cannot occur.
5. In W put p = h = 0. D'_r(0) = ±r for r odd, 0 for r even, so the sum is ±½Σ_i(−1)^i C(m,i)(m−2i)^m = ±2^{m−1}m!. Divide by m, which is odd while the torsion of GW(k) is 2-primary: b_m = ±2ⁿn! in W(k). ∎

## 7. Splittings as spaces

These have no form in the data yet, so the atlas does not show them.

*Lemma.* A self-map of 𝔸^d∖0 defined over Z[1/2], of rank m and signature ±m (every ordering; no condition if k is nonreal), is an equivalence after inverting 2m; if both are equal to m, after inverting m. (α − m is torsion in W(k), and nilpotent.)
- Spin₇ ≃ G₂ × (𝔸⁴∖0) away from 3, char ≠ 2: x ↦ (y ↦ xyx^{−1}), x a split octonion of norm 1, is a morphism Q₇ → Spin₇ by the Moufang identities; its composite with Spin₇ → Spin₇/G₂ = Q₇ is x ↦ x³, of degree 3 on S⁷ and on S³ ≃ Q₇(ℝ).
- Spin_{2n} ≃ Spin_{2n−1} × Q_{2n−1} away from 2: x ↦ x·e in the Clifford algebra; the composite x ↦ 2⟨x,e⟩x − e has rank 2 and signature 1+(−1)ⁿ. So n even, or k nonreal.
- Spin_{2n+1} ≃ Sp_{2n} away from 2, k nonreal: in SL_{2n+1} the telescope of g·σ(g), σ(g) = g^{−T}, has the generators of even degree, and both groups map to it isomorphically on cohomology.
- p ≥ h: by §3, step 7, x_d lifts to S^{2d−1,d} → G_(p) for each degree (all d ≤ p), and the product of these maps is an isomorphism on cohomology.

## 8. What is open

- π_3 of G₂ and F₄ in positive characteristic, and every cell beyond degree 3 there: the prime p = char k is not covered (§3a stops before).
- T′_{2n+2} over fields that contain √−1 but not all roots of unity of 2-power order.
- The extensions between the layers of §1; only their order is known.
- The primes 3 ≤ p < (i+3)/2, and the torsion of the Witt part at 3 for F₄ and at 3 and 5 for E₆, E₇, E₈.
- The Witt part at the prime 2, that is the powers of I in place of W.
