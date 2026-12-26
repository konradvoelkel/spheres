# What can be proved about `cmot`, `algnov` and `oddnov`

The atlas's three programs compute Ext tables. This note says what each claim rests on, what Lean has checked, and how to go further. **Built:** a check on packed numbers, proved sound in Lean, and with it Ext over ℂ, classical Ext and Ext modulo τ for
$t\le30$ from an output of `cmot`. **Proposed:** the steps in §7. **Decided:** the label in §8.

Three things must not be confused. A theorem about Ext says that a table is right in a range. It says nothing about the program that wrote the table, not even for the next degree. And neither proves a stable stem: for that the spectral sequences, their
convergence and the differentials would have to be in Lean. Throughout, $t$ is the internal degree, stem $+$ filtration.

## 1. The answer in short

**Certificates, not verification of the code: the program finds, Lean checks.** The Rust programs use threads, SIMD, a graphics card and mapped files; no tool covers these together, and with evidence that is checked the program need not be trusted.

| | `cmot` | `algnov` | `oddnov` |
|---|---|---|---|
| Output in a small range, proved in Lean | done for $t\le30$; 40 is a small step, 60 a larger one | the dimensions of $E_2$ for $t\le30$, through `cmot`; the differentials need a definition of Ext over $BP_*BP$ first | as `algnov` |
| Whole table, by a proved checker that runs compiled | plausible for $t\le100$ | plausible, not measured | plausible, not measured |
| The algorithm itself in Lean | the plain one: weeks; Nassau's shortcut: months | in parts | in parts; simpler, one linear equation instead of two steps |

## 2. What the claims rest on

`cmot` claims, for $t\le T$, a free resolution of $\mathbb{F}_2[\tau]$ over the ℂ-motivic Steenrod algebra that is minimal modulo τ; Ext is read off it. `algnov` claims, at $p=2$ and for a precision $R$, the $E_2$ page of the algebraic Novikov spectral sequence, the ranks of $d_r$ for
$r\le R$, products and groups; longer differentials are not claimed. `oddnov` claims the same at an odd prime. The links that are **not** proved in print, not proved in Lean and not only standard:

| Program | Link | Rests on |
|---|---|---|
| `cmot` | the algebra with weights is the algebra of operations of motivic cohomology | in print (Voevodsky; Dugger–Isaksen, arXiv 0901.1632, §2); in Lean it is the definition |
| `cmot` | Nassau's algorithm (arXiv 1910.04063) modulo τ, with the subalgebras used here | our argument, unrefereed, and the comparisons below |
| `cmot` | the profiles used meet the hypotheses of the vanishing line | tests only |
| `cmot` | lifting from modulo τ to τ | Nassau's §7 is a proposal; the details are ours; $dd=0$ is asserted for each new generator |
| `cmot` | damage to a save file | nothing notices it |
| `algnov` | $BP_*BP$ through the ring of the logarithm; lifting a resolution step by step; the periodic pattern for large filtration | ours, unrefereed; $dd=0$ modulo $I^R$ is asserted. The filtration lemmas are in Lean (`NovikovFiltration.lean`) |
| `algnov` | names, maps to the sphere, groups, cofibres | ours, with assertions |
| `oddnov` | elimination with unit pivots modulo $p^R$ solves the one equation with values in $BP_*$ | ours; asserted |
| `oddnov` | products and group orders beyond the published theorems | assertions only |

**Comparisons.** `cmot` at τ = 1 agrees with the published ranks (Zenodo 8021736) in the whole common range, and with our Python program for $t\le60$. That comparison does not see weights or classes killed by τ; for these there are the Python table to $t=60$, `algnov` modulo τ to stem 150, and Lean to $t=30$. `algnov`
agrees with 2,436 published differentials (Zenodo 6987227). `oddnov` agrees with the theorems for lines 1 and 2, with `sseq` in smaller ranges, and with Belmont–Wang at 3 for $t\le39$.

## 3. What Lean has checked

`scripts/ext_certificate_cmot.py` reads a save file of `cmot`, computes a contraction $h$ with $dh+hd=1$, and writes both as numbers. The kernel checks $dd=0$, $dh+hd=1$ and that no negative power of τ occurs; `BitCertificate.valid_of_check` proves that this suffices, from Milnor's coproduct on.

- `nonempty_extC_table_cmot`: for $t\le30$ and every $s$, Ext over ℂ is a sum of $\mathbb{F}_2[\tau]$ at 96 places (with multiplicity) and $\mathbb{F}_2[\tau]/\tau$ at 35. The statement is about ungraded modules: the weights are in the checked data, not in the statement.
- `finrank_extA_cmot`: the dimension of classical Ext is the rank of the free part.
- `nonempty_extModτ_cmot`: Ext modulo τ has one dimension for each generator, 166 in all. This is the $E_2$ page of the cofibre of τ (not in Lean), and `algnov` finds the same numbers by another way.

The proofs use no `sorry` and no `native_decide`. Single errors planted in a matrix, a weight, a slot or the list of generators were each rejected. We found no other machine-checked computation of Ext over the Steenrod algebra (a search, not a proof of absence).

**Why the limit 30.** The encoding has room for $\xi_1$ to $\xi_4$, and $\xi_5$ has degree 31. What makes the check fast: a coproduct is one number, multiplication by a term is a shift, a matrix is one number, and the kernel is native on large numbers, so the number of steps counts and not the number of bits.

## 4. How large the evidence is

Measured on an output of `cmot`:

| $t\le$ | Generators | Terms of $d$ | Largest matrix | Contraction, dense | Contraction modulo τ, by weight |
|---|---|---|---|---|---|
| 30 | 166 | 902 | 181 | 80 kB | 29 kB |
| 40 | 358 | 3,768 | 428 | 0.7 MB | 0.2 MB |
| 60 | 1,104 | 32,631 | 1,935 | 26 MB | 7 MB |
| 80 | 3,008 | 319,725 | 6,396 | 450 MB | 100 MB |
| 100 | 6,564 | 1,630,000 | 18,565 | 5 GB | 1 GB |

The kernel takes 148 s for $t\le30$ in one piece (7.9 GB of memory), 72 s with one proof for each $s$ (3.5 GB). Estimates, not measured: $t=40$ five to ten minutes; $t=60$ several hours, less by weight and modulo τ; $t=100$ out of reach for the kernel, hours for a compiled checker.

Cheaper evidence that still proves everything: a contraction modulo τ only, by weight (exact modulo τ is enough; that lemma is to be proved), or a lower bound of the ranks by pivots, about half the size, since $dd=0$ gives $\operatorname{rank}d_s+\operatorname{rank}d_{s+1}\le\dim$ and equality is exactness.

## 5. Compiled runs

A compiled run trusts Lean's compiler and runtime as well. There are two ways. With `native_decide` the result carries an axiom of its own and needs a mark below "proved in Lean". Or only the *checker* is a theorem and the run is a log entry ("our proved checker accepted this file, hash …"), on which no statement of the library depends. The second needs
no axiom.

## 6. A check outside Lean, not built

$dd=0$ and $\operatorname{rank}+\operatorname{rank}=\dim$ together are the whole claim about the resolution. Beyond small degrees neither is checked by a program *outside* `cmot`: its assertions use its own product and its own elimination. **A separate checker for a whole save file is the step with the best relation of work and gain**, with or without Lean. The other tests exclude
less: the Euler characteristic finds one missing generator, not a pair of errors; `cmot` against `algnov` sees only what is visible modulo τ; two values of $R$ find too little precision and nothing else.

## 7. The steps proposed

| Step | Work | Range to expect |
|---|---|---|
| 1. $\xi_5$, `pairCheck` with $\tau^k$, one proof for each degree | days | $t\le40$ in the kernel. From $t=34$ on `cmot` has a generator with two units, one with $\tau^4$; the present pairing does not cover it |
| 2. Exactness modulo τ only, in blocks of one weight; the lemma behind it; weights in the statement | one to two weeks | $t\le50$, perhaps 60 |
| 3. The checker as a program that reads a save file and writes a log (§5, the second way) | one to two weeks after 2 | $t\le100$, to be measured |
| 4. $\Gamma=BP_*BP$, Ext over it, the lifting lemma for any $p$ | several weeks | a definition; no range yet |
| 5. Certificates from `oddnov`, then `algnov`: matrices modulo $p^R$, contraction modulo $I$, elementary divisors | several weeks after 4 | $p=3,5$ first; not estimated |
| 6. By the way: Miri on the mapped file, Kani on the index arithmetic | days | finds bugs, proves nothing about Ext |

Not recommended: Nassau's theorem in Lean before step 3 shows that size is the obstacle; a proof of the Rust code.

**The exact statements for step 5.** Let $p$ be a prime, $t>0$, $A=BP_*$, $I=(p,v_1,v_2,\dots)$, $P=\Gamma/I$, $L$ the ring of the logarithm, and $d_s$ matrices over $\mathbb{Z}/p^R$ given by the program, with $X_s$ its generators.

1. *(lift)* If the reduction modulo $I$ is a resolution of $\mathbb{F}_p$ over $P$ in degrees $\le T$, $d_{s+1}d_s=0$ modulo $p^R$ on $L\otimes X$, and the $d_s$ map $A\otimes X_s$ to $A\otimes X_{s+1}$ and respect the filtration, then there is a resolution $D$ of $A$ over $\Gamma$ in degrees $\le T$ whose maps on
   primitives agree with $d_s$ modulo $p^R$.
2. *(output)* Hence for $r\le R$ the rank of $d_r$ at $(s,k,t)$ is the number of pairs the program lists there, and if $p^{R-1}$ kills the groups, $\operatorname{Ext}_\Gamma^{s,t}(A,A)\cong H^s(A\otimes X_\bullet)_t$ is the sum of cyclic groups it prints.

Neither is proved, and $\Gamma$ is not defined in Lean. Proved is what is needed around 1: `mem_pow_iff`, `sub_mem_of_congr`, `lTensor_comp_eq_zero_iff`, for any commutative ring in which $p$ is not a zero divisor.

## 8. The label (Konrad, 2026-12-23)

A table from our programs is a **"computation by the atlas"**; one that Lean has checked is a **"Lean-verified computation by the atlas"**, with the range beside it (SPEC §13.46). The second label covers a check by the kernel and one by the compiled checker, and the page says which. "Proved in Lean" stays for the kernel. No compiled run exists yet.
