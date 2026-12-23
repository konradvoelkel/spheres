# What can be proved about `cmot`, `algnov` and `oddnov`

> 2026-12-23. A study with a working example. **Built:** a check on packed numbers, proved sound in Lean, and with it Ext over $\mathbb C$, classical Ext and Ext modulo τ for
> $t\le30$ and all $s$ from an output of `cmot` (`MotivicBitExt.lean`, `MotivicBitExtMore.lean`); three lemmas behind `algnov` and `oddnov` (`NovikovFiltration.lean`). No `sorry`, no `native_decide`,
> the three standard axioms. **Proposed:** the steps in §7. **Decided:** the label for a compiled run, §8.

Three different things must not be confused. A theorem about Ext says that a table is right in a range. It says nothing about the program that wrote the table, not even for the next degree.
And neither one proves a stable stem: for that the spectral sequences, their convergence and the differentials would have to be in Lean, and they are not.

Throughout, $t$ is the internal degree, so stem $+$ filtration.

## 1. The answer in short

| | `cmot` | `algnov` | `oddnov` |
|---|---|---|---|
| Its output in a small range, proved in Lean | **done for $t\le30$**; $t\le40$ is a small step, $t\le60$ a larger one | the dimensions of $E_2$ **done for $t\le30$**, through `cmot`; for the differentials Ext over $BP_*BP$ has to be defined first | the same, together with `algnov` |
| Its whole table, by a proved checker that runs compiled | plausible for $t\le100$ (§4); with a label of its own (§8) | plausible, size not measured | plausible, size not measured |
| The algorithm | the general algorithm yes; Nassau's shortcut is a research project of months | the lift and the reading of the differentials: yes, in parts | yes, in parts; simpler than `algnov`, because it has one step instead of two |
| The Rust program as it runs | **no**, not with today's tools (threads, SIMD, graphics card, mapped files) | no; single functions yes | not as a whole, but it is the best candidate: 2313 lines, no `unsafe` |

## 2. What each program claims, and what each link rests on

Marks: **P** proved in print; **L** proved in Lean here; **C** checked by computer against other tables; **A** asserted by the program while it runs; **O** argued by us, unrefereed; **–** not checked.

### 2.1 `cmot`

*Claim.* Let $A$ be the $\mathbb C$-motivic Steenrod algebra at 2 over $\mathbb F_2[\tau]$, in its Milnor basis. For $t\le T$ the output lists a basis of generators $(s,t,w)$ of a free resolution of
$\mathbb F_2[\tau]$ that is minimal modulo $\tau$, and the differentials $d$ with their powers of τ. Hence $\operatorname{Ext}_A^{s,t,w}(\mathbb F_2[\tau],\mathbb F_2[\tau])$ is a sum of copies of $\mathbb F_2[\tau]$ and
$\mathbb F_2[\tau]/\tau^k$, read off the entries of $d$ without operations. The published table has $T=231$.

| Link | Rests on |
|---|---|
| $A$ is the classical algebra with powers of τ given by weights | **P** (Voevodsky; Dugger–Isaksen, arXiv 0901.1632, §2). In Lean this description is the *definition* (`MotivicSteenrod.lean`); that it is the algebra of operations of motivic cohomology is not proved there |
| A complex is exact over $\mathbb F_2[\tau]$ if it is exact modulo τ (degreewise finite, bounded below) | standard; **L** only through the contraction |
| Nassau's algorithm: exactness needs to be repaired in signature zero only | **P** (arXiv 1910.04063) for the classical algebra; modulo τ with the subalgebras used here: **O**, and **C** below |
| The vanishing line beyond which a smaller subalgebra suffices | **P** for the statement; that the listed profiles meet its hypotheses is **–** beyond the tests |
| Lifting from $A/\tau$ to $A$ by solving for the error | **P** (Nassau, §7, a proposal), **O** in detail; $dd=0$ for each new generator over $A$: **A** |
| Milnor product, old and new, on processor and graphics card | **C** (tests: against another multiplication to degree 24, old against new) |
| Linear algebra modulo 2 (`fp`, SIMD, graphics card) | **C** (tests); a wrong rank would mostly violate $\operatorname{rows}\ge\operatorname{rank}+\operatorname{rank}$ or the count of new cycles, **A** |
| Save file: damage to the stored terms | **–**; the code says so itself |
| From $d$ to the table of Ext | **C** |
| The table | **C**: at $\tau=1$ equal numbers in all 26,565 bidegrees of positive stem of Zenodo 8021736; equal to our Python program for $t\le60$; **L** for $t\le30$ |

What the comparison at $\tau=1$ does not see: the weights and the classes killed by τ. For these there are the Python table to $t=60$, the comparison with `algnov` to stem 150 (modulo τ), and now Lean to $t=30$.

### 2.2 `algnov`

*Claim.* Let $p=2$, $A=BP_*$, $\Gamma=BP_*BP$, $I=(2,v_1,v_2,\dots)$, $P=\Gamma/I$. In the range, and for the chosen precision $R$: the dimension of
$E_2^{s,k,t}=\operatorname{Ext}_P^{s,t}(\mathbb F_2,I^k/I^{k+1})$; the rank of every $d_r$ with $r\le R$ of the spectral sequence of the $I$-adic filtration; the products with $h_i$; with `groups`, the groups
$\operatorname{Ext}_\Gamma^{s,t}(A,A)$. Differentials longer than $R$ are not claimed.

| Link | Rests on |
|---|---|
| $\Gamma$ becomes the trivial Hopf algebroid $L\otimes L$ over the ring $L$ of the logarithm | **P** (Ravenel, App. A2); the form used is an elementary lemma, **O** |
| $I^k=A\cap 2^kL$ | **L** (`mem_pow_iff`) |
| $D'D=0$ iff $d'd=0$ | **L** as algebra (`lTensor_comp_eq_zero_iff`); that $D$ is $L\otimes d$ is **O** |
| $R$ digits determine $d_r$, $r\le R$ | **L** (`sub_mem_of_congr`: $d$ modulo $2^R$ gives $I^k\to I^k/I^{k+R}$); that this determines $E_2,\dots,E_{R+1}$ is formal, **O** |
| A minimal resolution over $P$ lifts to one over $\Gamma$, by successive correction | **P** (Wang) for the statement; this way of lifting **O**; $dd=0$ modulo $I^R$, errors in $I^k$: **A** |
| Reading the differentials with leading terms | **P** (Curtis, Wang); the periodic pattern for large $k$ **O** |
| It is the Adams spectral sequence of $C\tau$ | **P** (Gheorghe–Wang–Xu) |
| The tables | **C**: $E_2$ to stem 150 against `cmot`; **L** for the dimensions of $E_2$ for $t\le30$, given the line above; 2,436 differentials against Zenodo 6987227 |
| Names, maps to the sphere, groups, cofibres (its note §§7–10) | **O**, with assertions |

### 2.3 `oddnov`

*Claim.* The same at an odd prime, for $t\le T$ in units of $2p-2$ and $t>0$: $E_2$, all $d_r$ with $r\le R$, the groups $\operatorname{Ext}_\Gamma^{s,t}(A,A)$, and the products with $p$, $\alpha_1$, $\beta_1$.

The three Lean lemmas are stated for any prime and cover it. The difference is that resolution, lift and matrices come from *one* linear equation $d_{s-1}(N_y+\delta_y)=0$. So two links of `algnov` become one:
"elimination with unit pivots modulo $p^R$ solves it with values in $A$" (**O**; **A**: each correction lies in $A$, $dd=0$ modulo $p^R$). Checked (**C**): lines 1 and 2 and a third range against theorems; ranks against `sseq` at every prime,
in ranges smaller than the tables; Belmont–Wang at 3 for $t\le39$; two values of $R$. **–**: products and group orders beyond the theorems, where only assertions speak.

## 3. The example: an output of `cmot`, checked by the kernel

`scripts/ext_certificate_cmot.py` reads a save file of `cmot` (generators, weights, differentials), computes a contraction $h$ with $dh+hd=1$, and writes both as numbers. Lean's kernel checks $dd=0$, $dh+hd=1$ and that no
negative power of τ occurs. `BitCertificate.valid_of_check` proves that this suffices, from Milnor's coproduct on. The result:

> `nonempty_extC_table_cmot`: for $t\le30$ and every $s$, $\operatorname{Ext}^{s,t}$ over $A$ is a sum of copies of $\mathbb F_2[\tau]$ at 96 places (counted with multiplicity) and of $\mathbb F_2[\tau]/\tau$ at 35.

It is a statement about ungraded $\mathbb F_2[\tau]$-modules: the weights are in the checked data but not in the statement. A test compares the places with the table of our Python program; they agree.

*Two more tables from the same data* (`MotivicBitExtMore.lean`), without another run of the check on the matrices:

> `finrank_extA_cmot`: for $t\le30$ the dimension of the classical $\operatorname{Ext}^{s,t}$ is the rank of the free part over $\mathbb C$.
>
> `nonempty_extModτ_cmot`: for $t\le30$, $\operatorname{Ext}^{s,t}(\mathbb F_2[\tau],\mathbb F_2[\tau]/\tau)$ has one dimension for each generator: 166 in all, 96 free ones, 35 that τ kills, and their 35 partners.

At $\tau=1$ the certificate is a resolution over the classical algebra that is not minimal; the pairs cancel with coefficient 1. Modulo τ the entry τ acts as zero, so nothing cancels. The second table is the $E_2$ page of the cofibre of τ (this
identification is not in Lean), which `algnov` computes by another way: a test finds the same numbers in its table in every place of positive stem. So its $E_2$ is confirmed there, not its differentials.

*It would notice an error.* One wrong bit in a matrix, in the contraction, in a weight or in a slot, a term of $d$ left out, a generator left out, a weight one too large: each was tried once, and each is rejected.

*What made it fast.* A coproduct is one number, and multiplication by a term of $\Delta\xi_k$ is a shift; the matrices of a degree are one number each; loops run over the bits that are set. The kernel computes with large numbers natively, so
what counts is the number of steps, about $10^{-4}$ s each, not the number of bits.

| $t\le$ | Kernel, before | Kernel, now | Memory | Size of the Lean data |
|---|---|---|---|---|
| 16 | 29 s (whole file `MotivicExt.lean`) | 9 s | 2.2 GB | |
| 20 | 50 s (classical check) | 7 s | 2.6 GB | |
| 24 | more than 2 min (classical check) | 27 s | 3.5 GB | 116 kB |
| 30 | – | 148 s in one piece, 72 s with one proof for each $s$ | 7.9 GB, 3.5 GB | 423 kB |

Measured on a machine with other work (so the row 16 is not faster than 20). The same check run by Lean's interpreter, not the kernel, takes 4 s at $t=30$. The limit 30 is the encoding: $\xi_5$ has degree 31.

## 4. How large the evidence is

Counted on a real output of `cmot`:

| $t\le$ | Generators | Terms of $d$ | Largest matrix | Largest block of one weight | Contraction, dense | Contraction, modulo τ by weight |
|---|---|---|---|---|---|---|
| 20 | 76 | 254 | 63 | 39 | 5 kB | 2 kB |
| 30 | 166 | 902 | 181 | 113 | 80 kB | 29 kB |
| 40 | 358 | 3,768 | 428 | 269 | 0.7 MB | 0.2 MB |
| 60 | 1,104 | 32,631 | 1,935 | 986 | 26 MB | 7 MB |
| 80 | 3,008 | 319,725 | 6,396 | 2,647 | 450 MB | 100 MB |
| 100 | 6,564 | 1,630,000 | 18,565 | 6,685 | 5 GB | 1 GB |

So the differentials alone stay small (5 MB at 100) and the proof of exactness is what grows. The cost in the kernel follows the entries that are not zero: 36,000 in the differentials and 22,000 in the contraction at 30, 192,000 and 129,000 at 40.
*Estimates, not measured:* $t=40$ five to ten minutes; $t=60$ several hours of kernel time, unless the work is done by weight modulo τ; $t=100$ out of reach for the kernel, and hours for a compiled checker.

**Cheaper evidence.**

| Evidence | Size | What it proves |
|---|---|---|
| Contraction modulo τ, by weight | table above | everything, because exact modulo τ is enough; the lemma has to be proved. A factor 3 to 5 |
| Only a lower bound of the ranks: a set of pivots and a triangular transformation | about half of the contraction | everything: $dd=0$ gives $\operatorname{rank}d_s+\operatorname{rank}d_{s+1}\le\dim$, equality is exactness |
| Nassau's pieces by signature | the largest matrix becomes much smaller | everything, *if* Nassau's theorem is in Lean |
| Euler characteristic: $\sum(-1)^s\dim C_{s,t}$ | nothing | only a necessary condition; it finds a missing generator, not a wrong differential; two errors can cancel |
| Random vectors over a field with $2^{64}$ elements | nothing; needs $dd=0$ and $dh+hd=1$ applied to a vector only | not a proof: a wrong identity passes with probability at most $2^{-64}$ per trial, if the random source is good. The kernel cannot use it. As a test of a whole run it is the cheapest one |

## 5. The routes

| Route | `cmot` | `algnov` | `oddnov` | Trust |
|---|---|---|---|---|
| **a. Certificates, kernel** | built to 30; to 40 days, to 60 perhaps weeks | needs a definition of $\operatorname{Ext}_\Gamma$ and the lifting lemma; then integer matrices modulo $p^R$ in the same way | as `algnov`; at $p\ge5$ the matrices are sparse and small, so the ranges could be long | the kernel, as every proof of the atlas |
| **b. Proved checker, compiled** | the checker of §3 exists and is proved; it needs $\xi_5,\xi_6$, a reader for files and a faster loop | after a | after a | also Lean's compiler and runtime |
| **c. The algorithm in Lean** | the plain algorithm: weeks. Nassau's theorem: months | successive correction: weeks after the definitions | the one linear equation: weeks after the definitions | the kernel, about the Lean program, not the Rust one |
| **d. The Rust code** | single functions | single functions | most functions, perhaps | the translation from Rust and the model of its library |
| **e. Partial constraints** | §6 | §6 | §6 | as stated there |

On **b**: since Lean 4.29 each use of `native_decide` leaves its own axiom in the proof, so it cannot hide, and `Lean.trustCompiler` no longer exists in the version used here (4.38). Two ways are possible. Either the result carries that
axiom and gets a mark of its own, below "proved in Lean". Or only the *checker* is a theorem, the run is a log entry ("our proved checker accepted this file, hash …"), and no statement in the library depends on it. The second
needs no axiom at all.

On **d** (from the documentation of the tools; none was tried here):

| Tool | Proves in | Fits here |
|---|---|---|
| [Aeneas](https://github.com/AeneasVerif/aeneas) with [Charon](https://github.com/AeneasVerif/charon) | Lean | safe sequential Rust; the Milnor product, a row reduction, the arithmetic of `oddnov`. It was used for 16,700 lines of cryptography, with [237,000 lines of Lean](https://arxiv.org/html/2609.15648v1) |
| [hax](https://github.com/cryspen/hax) | F*, Lean | the same kind of code |
| [Verus](https://verus-lang.github.io/verus/guide/), [Creusot](https://github.com/creusot-rs/creusot), [Prusti](https://github.com/viperproject/prusti-dev) | an SMT solver | row reduction and index arithmetic; no link to the theorem about Ext in Lean |
| [Kani](https://model-checking.github.io/kani/) | bounded model checking | overflows and indices for small sizes; quick to try |
| [Miri](https://github.com/rust-lang/miri) | testing | undefined behaviour in the one `unsafe` block of the motivic code (the mapped file) |
| [GPUVerify](https://github.com/mc-imperial/gpuverify) | – | races only, seems unmaintained |

No tool covers threads, SIMD, mapped files and the graphics card together, so `cmot` as it runs is out of reach. It is also not needed: with evidence that is checked, the program does not have to be trusted.

## 6. Partial constraints: what each one excludes

| Constraint | Excludes | Does not exclude |
|---|---|---|
| $dd=0$, checked by a separate program | most wrong Milnor products, damaged stored terms, wrong τ powers, if they reach a product | a missing generator or a superfluous one; a resolution of something else |
| $\operatorname{rank}+\operatorname{rank}=\dim$, checked separately | a missing generator, a wrong rank in the elimination, a wrong signature | together with $dd=0$ nothing is left for the resolution; reading off Ext remains |
| Minimality modulo τ (no unit in $d$) | a superfluous generator | everything else |
| Euler characteristic | one missing generator | a pair of errors; wrong differentials |
| Ext at $\tau=1$ is the classical one | errors in the number of classes | weights, torsion |
| Modulo τ: `cmot` against `algnov` | errors in either, since they share no code | an error in the theorem or a convention they share; anything not visible modulo τ |
| `algnov`, `oddnov`: $d$ preserves $A$ and the filtration, $dd=0$ modulo $p^R$ | wrong $\eta_R$, wrong corrections | a missing generator of the resolution modulo $I$; a wrong reading of $d_r$ |
| Two values of $R$ | too little precision | everything that does not depend on $R$ |
| Elementary divisors a second time (`oddnov`) | errors in the reading of $d_r$ and its extensions | errors in the matrices |

The first two rows together are the whole claim about the resolution. Neither is done today by a program *outside* `cmot` beyond small degrees: the assertions of `cmot` use its own product and its own elimination.
A separate checker for a whole save file is therefore the step with the best relation of work and gain, with or without Lean.

## 7. Recommendation and steps

Certificates, not verification of the code. The program finds, Lean checks. For large ranges the same checker, already proved, runs compiled.

| Step | Work | Range to expect |
|---|---|---|
| 1. $\xi_5$, `pairCheck` with $\tau^k$, one proof for each degree | days | $t\le40$ in the kernel. From $t=34$ on `cmot` has a generator with two units, one with $\tau^4$; the present pairing does not cover it |
| 2. Exactness modulo τ only, in blocks of one weight; the lemma behind it; weights in the statement | one to two weeks | $t\le50$, perhaps 60 |
| 3. The checker as a program: reads a save file, writes a log. Its correctness is the theorem, the run is not | one to two weeks after 2; labelled as in §8 | $t\le100$, to be measured |
| 4. $\Gamma=BP_*BP$ through $L\otimes L$, Ext over it, the lifting lemma for any $p$ | several weeks | a definition; no range yet |
| 5. Certificates from `oddnov`, then `algnov`: matrices modulo $p^R$, contraction modulo $I$, elementary divisors | several weeks after 4 | $p=3,5$ first; range not estimated |
| 6. By the way: Miri on the mapped file, Kani on the index arithmetic | days | finds bugs, proves nothing about Ext |

Not recommended: Nassau's theorem in Lean before 3 shows that size is really the obstacle; a proof of the Rust code.

**The exact statements for step 5.** For a prime $p$, $t>0$, and matrices $d_s$ over $\mathbb Z/p^R$ given by the program, with $X_s$ its generators:

1. *(lift)* If the reduction modulo $I$ is a resolution of $\mathbb F_p$ over $P$ in degrees $\le T$, $d_{s+1}d_s=0$ modulo $p^R$ on $L\otimes X$, and the $d_s$ map $A\otimes X_s$ to $A\otimes X_{s+1}$ and respect the filtration, then there is a resolution
   $D$ of $A$ over $\Gamma$ in degrees $\le T$ whose maps on primitives agree with $d_s$ modulo $p^R$.
2. *(output)* Hence for $r\le R$ the rank of $d_r$ at $(s,k,t)$ is the number of pairs the program lists there, and if $p^{R-1}$ kills the groups, $\operatorname{Ext}_\Gamma^{s,t}(A,A)\cong H^s(A\otimes X_\bullet)_t$ is the sum of cyclic groups it prints.

Proved so far is what is needed around 1: `mem_pow_iff`, `sub_mem_of_congr`, `lTensor_comp_eq_zero_iff`, for any commutative ring in which $p$ is not a zero divisor. Neither 1 nor 2 is proved, and $\Gamma$ is not defined in Lean.

## 8. Decided: the label (Konrad, 2026-12-23)

The question was whether a result may count that rests on our proved checker running as a compiled program. It may, with a label of its own: a table from our programs is a **"computation by the atlas"**, and one that Lean has checked
a **"Lean-verified computation by the atlas"**, with the range beside it (`SPEC.md` §13.46; on the Ext pages since the same day). We read this so: the second label covers a check by the kernel and one by the compiled checker, the page
says which, and "proved in Lean" stays for the kernel. No compiled run exists yet.

## 9. What others have done

What was read is said in brackets.

- **Checks of machine computations of Ext.** Bruner–Rognes, [arXiv 2109.13117](https://arxiv.org/abs/2109.13117), §10: $d^2=0$ in a separate run, kernel against image at each step (read). Nassau, [arXiv 1910.04063](https://arxiv.org/abs/1910.04063) (read).
  [sseq](https://github.com/SpectralSequences/sseq) tests Nassau's algorithm against the standard one in small degrees. Lin, [arXiv 2304.00506](https://arxiv.org/abs/2304.00506), proves his algorithm on paper; Lin–Wang–Xu,
  [arXiv 2412.10879](https://arxiv.org/abs/2412.10879), publish their data (descriptions read).
- **In proof assistants.** We found no other machine-checked computation of Ext over the Steenrod algebra beyond ours, and none over $BP_*BP$ (a search, not a proof of absence). [Kervaire126](https://github.com/GAIR-NLP/Kervaire126) (Lean 4) says itself
  that its computational certificates still contain `sorry` (README read). [Spectral](https://github.com/cmu-phil/Spectral) (Lean 2) has the Serre spectral sequence; Steenrod squares exist in [Cubical Agda](https://arxiv.org/abs/2504.08664).
- **Verified homology and linear algebra.** Persistent homology in Coq, [arXiv 1209.1905](https://arxiv.org/abs/1209.1905); [CoqEAL](https://github.com/coq-community/coqeal), fast algorithms proved by refinement; the
  [Smith normal form](https://www.isa-afp.org/entries/Smith_Normal_Form.html) in Isabelle (abstracts).
- **Certificates in linear algebra.** Dumas–Kaltofen, [arXiv 1401.4567](https://arxiv.org/abs/1401.4567) (abstract): small randomized certificates for the rank. Lean's own model for route b is its checker for SAT proofs, `Std.Tactic.BVDecide.LRAT`:
  a proved checker, run compiled. On the axioms: Lean's [reference](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) and the [notes to 4.29](https://lean-lang.org/doc/reference/latest/releases/v4.29.0/).
