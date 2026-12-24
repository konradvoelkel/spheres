# Two pilots: homotopy of the classical groups, and Ext over the Steenrod algebra in Lean

> **Plan, 2026-12-16; Konrad started both pilots on 2026-12-17, with the proposals of §6. Built: N1 (§2; SPEC §13.33), G1–G5 (§3;
> SPEC §13.34), X1–X6 (§4; result in §4.7).** G7 for SLₙ, Spₙ and the exceptional groups (SPEC §13.54). Open: G6 and the choice in §4.6. Konrad asked which further pages would make sense because they have maps to the
> present ones, and then for this plan. How sure each statement is: **read** = read at the
> locator given; **tested** = run in Lean or in a script on 2026-12-16; **from memory** = standard, but to be looked up before
> it enters the data; **ours** = an argument of this plan, not checked in Lean.

## 1. Why these two

A new page is worth its upkeep when (1) maps between it and a present page carry constraints in at least one direction,
(2) it has open cells or a literature that nobody has put into one table, and (3) some of it can be proved in Lean with
what mathlib and TauCeti have.

| | Maps to the atlas | Open cells | Lean |
|---|---|---|---|
| **Classical groups** SU(n), SO(n), Sp(n); motivic SLₙ, Sp₂ₙ | projections to spheres, boundary maps from spheres, J | yes: π₂₈(SO(11)) has two candidates left | first cells proved in a test (§3.5) |
| **Ext over the Steenrod algebra** | E₂-page: upper bounds for 2-primary stems; over ℂ, the cofibre of τ | no (it is an algorithm) | a finite certificate; the method is the gain |

The classical groups are an atlas. Ext is first a Lean test; it becomes a page only if the test works (§4.6).

## 2. What both need first: exact sequences as data (N1)

Map rules today speak about one map at a time (`iso`, `surjective`, `nonzero`, `image_in`, …; SPEC §13.12). A fibre sequence
says more: three maps in a row are exact. The classical groups need this, and present pages would use it at once: the EHP
sequence between the columns of the classical unstable atlas, and the cofibre of η or τ in the motivic stable ones.

- **Data:** a list `sequences`; each names three maps that follow one another (the third shifts the degree), the region where
  the sequence is exact, a localization if it needs one (EHP at 2), and its citation.
- **Derived, per place in the sequence:** a neighbour is 0 ⇒ the map is injective or surjective; both neighbours are 0 ⇒
  it is an isomorphism, and values are transported as today.
- **Checked:** for A → B → C exact at B with finite groups, |B| divides |A|·|C|; for ranks, rk B ≤ rk A + rk C. A violation is
  an error like E085.
- **Not derived:** extensions. Where the sequence leaves one, the page says so.
- **Done when:** EHP on the present classical unstable table raises no violation, the derived constraints are shown with their
  chain, and a test with a deliberately wrong value fails.

## 3. Pilot 1: the classical groups

### 3.1 Pages and indices

Three pages SU(n), SO(n), Sp(n): row n, column i, the group π_i(G(n)) at the identity. Indices in `scripts/atlas/kinds.py` are integers
and `sphere_tex` sees only the indices, so the family cannot be an index without changing types. Proposal: three kinds
`classical_su`, `classical_so`, `classical_sp` made by one function. `target` is then the group's n and no longer "the target
sphere"; the docstring, SPEC §13.1 and the texts on the page that say "sphere" need that change.

First window: 1 ≤ i ≤ 15; SU(n) for n = 2…8, SO(n) for n = 3…17, Sp(n) for n = 1…4. From the last row on, each column is stable.
That is 105 + 225 + 60 = 390 cells, many of them stable or equal to a sphere's.

### 3.2 Maps

| Map | From → to | Says |
|---|---|---|
| inclusion | π_i(SU(n)) → π_i(SU(n+1)) | iso for i < 2n, onto for i = 2n |
| | π_i(SO(n)) → π_i(SO(n+1)) | iso for i < n−1, onto for i = n−1 |
| | π_i(Sp(n)) → π_i(Sp(n+1)) | iso for i < 4n+2, onto for i = 4n+2 |
| projection | SU(n) → S²ⁿ⁻¹, SO(n) → Sⁿ⁻¹, Sp(n) → S⁴ⁿ⁻¹ | exact with the inclusion and the boundary (§2) |
| boundary | π_{i+1}(Sⁿ) → π_i(SO(n)), and the same for SU, Sp | |
| J | π_i(SO(n)) → π_{i+n}(Sⁿ) | joins these pages to the sphere table; stably onto the image of J (Adams) |
| low rank | SU(2) = Sp(1) = S³; Spin(3), Spin(5), Spin(6) = S³, Sp(2), SU(4) | iso on π_i for i ≥ 2: whole rows are already in the atlas or given twice |

The ranges follow from the fibre sequences. For SO(n) the range is also **read** (Yang et al., arXiv 2610.28447v4, §1.3), for Sp(n) it is a
theorem in TauCeti (§3.5); the SU range, J and the low-rank row are **from memory**.

### 3.3 Sources

The history of the SO(n) tables is **read** in Yang et al., Tables 1.1–1.3 (pp. 2–5); the papers named there are not read yet.

| Range | Source (as that book reports it) |
|---|---|
| SO, SU, Sp stable, all i | Bott 1959 |
| SO(n), all n: i ≤ 5; 6–8; 9 (10, 11 in part) | G. W. Whitehead 1942; Sugawara 1953; 1954 (which corrects degree 7) |
| π_{n+r}(SO(n)), −1 ≤ r ≤ 4 | Kervaire 1960, with one stated ambiguity |
| SU(3), SU(4), Sp(2), i ≤ 23 | Mimura–Toda 1964 |
| Sp(n), i ≤ 23 | Mimura–Toda 1964 |
| SU(n), Sp(n), i ≤ 22, generators and relations | Ôguchi 1964 |
| Spin(7), Spin(9), i ≤ 23 | Mimura 1967, with extensions left open |
| SO(n), all n: i = 15, 16; 17, 18; 19, 20; 21, 22 | Kachi 1968; Kachi–Mukai 1999, 2000; Hirato–Kachi–Mukai 2006 |
| SO(n), all n: i = 23…28, part of 29 (2-primary) | Yang–Hirato–Lee–Miyauchi–Mukai–Ohara 2026 |
| π_{n−2+k}(SO(n)), n > 9, 1 ≤ k ≤ 14 | Lundell's tables (1992) |

For i = 10…14 no single paper is named. Together they should suffice (**ours**): Kervaire covers n ≥ i − 4; below that, n = 3…6 is
S³, S³ × S³, Sp(2), SU(4), n = 7 and 9 are in Mimura 1967, and SO(8) ≃ SO(7) × S⁷.
Already in the atlas's bibliography: Mimura–Toda, *Topology of Lie Groups* (1991; Ch. IV §6, pp. 211–224, treats the homotopy of the
classical groups), Toda 1960, and Yang et al. **The first reading is that section of the 1991 book**: if it has the table for i ≤ 15,
the other papers serve as original sources and as checks. Papers Claude cannot open go to the list of PDFs to fetch.

### 3.4 The motivic half: SLₙ and Sp₂ₙ

Continued in `motivic-groups.md` (2026-12-23), which replaces this section.

Same shape over a field: π_{a,b}(SLₙ) and π_{a,b}(Sp₂ₙ), with the contraction b as in the unstable atlas. **Read** in Asok–Fasel, arXiv
1204.0770v5:

- Corollary 2.4: π_i(SLₙ) → π_i(SLₙ₊₁) is onto for i ≤ n−1 and an isomorphism for i ≤ n−2; π_i(Sp₂ₙ) → π_i(Sp₂ₙ₊₂) is onto for
  i ≤ 2n and an isomorphism for i ≤ 2n−1.
- Theorem 2.6: π_i(Sp₂ₙ) ≅ K^Sp_{i+1} for 0 ≤ i ≤ 2n−1, characteristic not 2.
- Theorem 3.3: 0 → T′_{2n+2} → π_{2n}(Sp₂ₙ) → K^Sp_{2n+1} → 0, the first group outside the stable range.

Still to read: the same for SLₙ (Asok–Fasel, *Algebraic vector bundles on spheres*, which the paper cites as [AF14, Theorem 3.2]).
The row SL₂ = Sp₂ is the present page of S^{3,2}. Maps: SLₙ → 𝔸ⁿ∖0 = S^{2n−1,n} with its boundary; complex realization to SU(n)
and Sp(n); real realization to SO(n), and from Sp₂ₙ to U(n) (**from memory**). Few cells have values, but the
first unstable groups are what the results on splitting vector bundles rest on.

### 3.5 Lean

TauCeti has, **read** in its source:

- the long exact sequence of a Serre fibration, with a natural boundary map (`Topology/Homotopy/SerreFibration/Exact.lean`);
- the three families as Serre fibrations over spheres: `specialUnitarySphereMap_mem_serreFibrations`,
  `specialOrthogonalSphereMap_mem_serreFibrations`, `quaternionUnitaryFirstColumn_mem_serreFibrations`;
- Sp(n) → Sp(n+1) is (4n+2)-connected (`isNConnected_unitaryOneBlockSucc_quaternion`);
- π₃(SU(2)) ≅ ℤ, and π_k(Spin(n)) ≅ π_k(SO(n)) for k ≥ 2.

Not found: the connectivity of SU(n) → SU(n+1) and SO(n) → SO(n+1), topological Bott periodicity, J.

**Tested:** the following compiles against the pinned TauCeti, without `sorry`, on the three standard axioms only.

```lean
/-- The compact symplectic group `Sp(n)`. -/
abbrev CompactSp (n : ℕ) : Type := unitary (Matrix (Fin n) (Fin n) ℍ)

/-- `π_k(Sp(n)) → π_k(Sp(n + 1))` is an isomorphism for `1 ≤ k < 4n + 2`. -/
noncomputable def stab (n k : ℕ) [NeZero k] (hk : k < 4 * n + 2) :
    π_ k (CompactSp n) 1 ≃* π_ k (CompactSp (n + 1)) 1 :=
  haveI : Nonempty (Fin k) := ⟨0⟩
  let f : C(CompactSp n, CompactSp (n + 1)) :=
    ⟨Matrix.unitaryOneBlockSucc ℍ n, Matrix.continuous_unitaryOneBlockSucc⟩
  have h1 : f 1 = 1 := map_one (Matrix.unitaryOneBlockSucc ℍ n)
  have hc : f.IsNConnected (4 * n + 2) := isNConnected_unitaryOneBlockSucc_quaternion n
  MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin k) f h1) (by
    have key : ∀ (y : CompactSp (n + 1)) (h : f 1 = y),
        Function.Bijective (HomotopyGroup.map (N := Fin k) f h) := by
      rintro _ rfl
      exact ⟨hc.injective k hk 1, hc.surjective k hk.le 1⟩
    exact key 1 h1)

/-- `π₃(Sp(n + 1)) ≅ ℤ` for every `n`. -/
noncomputable def piThree : ∀ n : ℕ, π_ 3 (CompactSp (n + 1)) 1 ≃* Multiplicative ℤ
  | 0 => (HomotopyGroup.homeomorphMulEquiv
      (unitaryMatrixQuaternionUniqueHomeomorphSphere (Fin 1)) 1).trans
        (homotopyGroupSphereQuaternionMulEquiv _)
  | n + 1 => (stab (n + 1) 3 (by omega)).symm.trans (piThree n)
```

The same proof gives π_k(Sp(n+1)) ≅ π_k(S³) for 1 ≤ k ≤ 5 and all n (**tested**). So π₄(S³) and π₅(S³), neither proved in our Lean yet,
would each fill a whole column.

### 3.6 Packages

| | Package | Size | Done when |
|---|---|---|---|
| G1 | Read Mimura–Toda 1991, Ch. IV §6; fix the window and the list of originals to fetch | S | every cell of the window has a named source or is marked as missing one |
| G2 | The three kinds, their maps and `transform`; schema, checks, pages, signs, SPEC | L | the site builds with the three pages empty but for the stable rows |
| G3 | Values for i ≤ 15, one commit per source | L | no cell without a source; the sequences (N1) raise no violation |
| G4 | Lean: the kinds' statements; Sp(n) for k ≤ 5; connectivity for SU(n) and SO(n); π₃(SU(n)) ≅ ℤ for n ≥ 2; π_i(G(n)) below the first sphere | M | these entries show "proved in Lean" |
| G5 | J as a map with its rules; stable J against the present image-of-J entries | M | J's rules are checked on every cell where both sides are known |
| G6 | SO(n) for 16 ≤ i ≤ 29, with π₂₈(SO(11)) as an open entry | L | the two candidates are shown with their source |
| G7 | Motivic SLₙ and Sp₂ₙ | L | the statements of §3.4 are entries; the row SL₂ is an isomorphism to the S^{3,2} page |

G2 is what adding an atlas takes today: `kinds.py`, `lean.py`, `lean_terms.py`, `lean_maps.py`, the schema's enums, `checks_*.py`, `model.py`, `build_browser_data.py`,
`frontier.py`, `web/build.mjs`, `web/lib/signs.mjs`, the browser tests. SPEC §13.16 (the η-periodic atlas) is the precedent.

## 4. Pilot 2: Ext over the Steenrod algebra in Lean

### 4.1 Aim

A theorem of the form "Ext^{s,t}_A(𝔽₂, 𝔽₂) has dimension d" for all s and all t ≤ N, where the hard part is found by a program
outside Lean and Lean only checks it. It is the first case here of a *computed* table being proved; motivic and C₂ Ext would follow the same way.

**What it does not give:** stable stems. For that the Adams spectral sequence and its convergence would have to be formalized.

### 4.2 What there is

- TauCeti (**read**): graded modules and their Ext; `GradedProjectiveResolution.IsMinimal.extLinearEquiv`: for a minimal graded resolution, Extⁿ into
  a module killed by positive degrees is graded Hom from the n-th term; `exists_isMinimal_of_forall_cover`.
- Not found in mathlib or TauCeti: the Steenrod algebra or its dual. We define it.
- Data from outside: Bruner–Rognes, arXiv 2109.13117 (abstract read: minimal resolution for s ≤ 128, t ≤ 200, Milnor basis); `ext-rs` data on Zenodo
  (from search results only). Neither licence is checked. **The pilot needs neither**: our own script does this range at once.

### 4.3 Test of the size

A script computed Ext for t ≤ 13 from the cobar complex (**tested**). Nonzero groups, all of dimension 1:

| stem t−s | 0 | 1 | 2 | 3 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|
| s | every s ≤ 13 | 1 | 2 | 1, 2, 3 | 2 | 1, 2, 3, 4 | 2, 3 | 3, 4 |

(stems 4, 5, 10, 11, 12 are 0 as far as t ≤ 13 sees). This is the known picture: h₀, h₁, h₂, h₃, and c₀ at (8, 3).

Two ways to certify it were compared:

| t | 10 | 11 | 12 | 13 |
|---|---|---|---|---|
| largest group in the cobar complex | 356 | 750 | 1595 | 3456 |
| largest group in a minimal resolution | 13 | 17 | 19 | 21 |

For the cobar complex, matrices d, h with dh + hd = 1 + e were checked by Lean's kernel (`decide +kernel`, no `native_decide`): 43 s
for t = 10, 4 min for t = 11, and t = 12 did not finish in 280 s. The code was simple and can be made faster, but the groups double with each t.
**So the route is the minimal resolution**; its Lean check is not tested yet.

### 4.4 Route

1. **The dual** A_* = 𝔽₂[ξ₁, ξ₂, …], |ξᵢ| = 2ⁱ − 1, with Milnor's coproduct Δξₙ = Σ ξ_{n−i}^{2^i} ⊗ ξᵢ, defined as an algebra map on generators; so
   coassociativity is checked on generators only.
2. **The algebra** A = graded dual of A_*, with the convolution product. Its Milnor basis is the dual basis; associativity comes from step 1.
   Its action on cohomology is not needed for Ext and is not claimed.
3. **Truncation lemma (ours):** a minimal complex of free modules that is exact in internal degrees ≤ N extends to a full minimal resolution by
   adding generators in degrees > N only. Then `extLinearEquiv` reads Ext^{s,t} for t ≤ N off the given generators.
4. **Certificate:** the differentials as matrices over A, and in each degree t ≤ N a contraction over 𝔽₂. Lean checks d² = 0, minimality
   (entries in positive degree) and exactness by finite computation.

Step 3 is where this can fail: if it does not go through in TauCeti's `GradedModuleCat`, stop there and report.

### 4.5 Packages

| | Package | Size | Done when |
|---|---|---|---|
| X1 | The dual Steenrod algebra as a graded Hopf algebra | M | coassociativity and the counit are proved |
| X2 | Ext¹: the primitives of A_* are exactly the ξ₁^{2^i}, so Ext^{1,t} ≠ 0 only for t = 2^i | M | proved for all t, without a certificate |
| X3 | The algebra A, its Milnor basis, finite dimension in each degree | M | `exists_isMinimal_of_forall_cover` applies to 𝔽₂ over A |
| X4 | The truncation lemma | M | proved for a connected graded algebra of finite type |
| X5 | Certificate format, generator (Python), checker (Lean) | L | Ext^{s,t} for t ≤ 13 is a theorem on the standard axioms |
| X6 | How far it goes | S | a table of time against N, and a decision about §4.6 |

X1 and X2 are worth having even if X4 or X5 fails.

### 4.6 If it works

- **A page "Adams E₂"** (s, t−s) with a map from the classical stable atlas: what E₂ allows bounds each 2-primary stem from above.
- **The page with the best maps is Ext over BP_*BP**, because over ℂ it is a homotopy group. Gheorghe–Wang–Xu, arXiv 1809.09290v3 (**read**),
  Theorem 1.18: Ext_{BP_*BP}(BP_*, BP_*) ≅ π_{*,*}(S/τ) after completion, and by the diagram in Theorem 1.17 Ext^{s,2w} is π_{2w−s,w}. With the cofibre
  sequence (N1), where **ours** is the indexing
  π_{s,w+1}(S) –τ→ π_{s,w}(S) → Ext^{2w−s,2w} → π_{s−1,w+1}(S),
  this table would constrain every cell of the motivic stable atlas over ℂ (completed).
- ℝ-motivic and C₂ Ext next, with the same checker.

### 4.7 Result (2026-12-17; raised to t ≤ 20 on 2026-12-23)

All of X1–X6 is done; the files are listed in `lean/README.md`, "Ext over the Steenrod algebra". The theorem is `finrank_extA`: for t ≤ 20 and
every s, the dimension of Ext^{s,t} is 1 for s = t, given by a list of places for s ≠ t (2 at (5, 20), else 1), and 0 elsewhere. What differs from §4.4:

- **Step 3 does not need a minimal resolution.** Every homogeneous cycle of degree > N becomes a new generator. The result is far from minimal,
  but maps into a module in one degree t ≤ N do not see the new generators, and that is all Ext needs. So no finiteness and no choice of
  bases: `TruncatedResolution.extEquiv`, for any graded algebra that is zero in negative degrees.
- **Products are read off the coproduct** of the monomials instead of Milnor's matrix formula; monomials are numbers 2ᵃ3ᵇ5ᶜ7ᵈ, so that the
  kernel multiplies them natively. This limits the present check to t ≤ 30.
- X2 proves the primitive elements; that they are Ext¹ is not proved (Ext¹ for t ≤ 20 follows from the table).

Time for one Lean file with the certificate and its check (`decide +kernel`, one core):

| t ≤ | 8 | 13 | 16 | 18 | 20 | 22 |
|---|---|---|---|---|---|---|
| seconds | 2 | 6 | 13 | 27 | 50 | 95 |
| size of the data | 3 kB | 10 kB | 19 kB | 29 kB | 43 kB | 65 kB |

It doubles with every two degrees. The check recomputes each matrix three times and each coproduct table for every generator, so putting the
matrices into the certificate should help; not tried. The range 18 is a compromise between the build time and what it shows (it contains h₄, h₃² and d₀).

**On §4.6** (continued in `ext-pages-plan.md`, which corrects the reason given here: over ℂ only seven cells are empty)**:** the method works, so the choice is open. Recommendation: not the page "Adams E₂" for its own sake (the classical stems of the
atlas are known far beyond this range), but the ℂ-motivic version next: there the table would bear on cells of the motivic stable atlas. The
resolution theorem holds over any commutative ring; the check would have to be rewritten over 𝔽₂[τ], which is not a field (**ours**, not
tested).

## 5. Other ideas, for later

- **tmf, and K(1)-local with v₁-periodic families:** not pages, but a mark on the stable stems ("seen by KO", "seen by tmf"). `k1-local-page.md` stays parked.
- **Motivic K-theory:** K, KQ and KW of the atlas's bases as one table. It is the target of the unit map and the stable row of §3.4, so it comes up with G7.
- **Group homology of Sₙ and SLₙ:** Barratt–Priddy–Quillen joins Sₙ to the stable stems, but through homology, not cell by cell. Good for Lean, weak as a page.
- **Exotic spheres:** Θₙ from the stable stems, the image of J and the Kervaire invariant. Small, and needs G5 first.

## 6. Order and decisions

Proposed order: **N1 → G1 → X1, X2 → G2–G4 → G5 → X3–X6 → G6, G7.** N1 improves the present pages whatever else is decided; G1 and X1 are cheap and
show early whether a pilot holds. Both pilots compete with the next steps in `lean-next-steps.md`.

| | Decision (Konrad) | Proposal |
|---|---|---|
| D1 | Do both pilots start, and before or after the steps of `lean-next-steps.md`? | N1 and G1 now, the rest after E1–E3 and F1 there |
| D2 | Is an atlas of groups still "Atlas of Spheres"? | yes, under a heading of its own ("Groups acting on spheres"), as J and the fibrations tie them together |
| D3 | Three kinds, or one kind with a family index? | three kinds from one function |
| D4 | First window i ≤ 15, or straight to 29? | i ≤ 15; the range up to 29 is G6 |
| D5 | 2-primary values of SO(n) for i ≥ 23 before the odd parts are read? | yes, marked as completed at 2, like other such values |
