# Milestone 3: hermitian K-theory, as work packages (2026-12-15)

> **Status: a plan.** Step 1 (vector bundles, their K-groups and sheaves) is built; of the hermitian part nothing is.
> Konrad decided the point of §3 on 2026-12-15. Replaces steps 2–5 of `lean-k-theory-sheaves.md` §4.4; the rules for agents are those
> of `lean-milestones-1-2-work-packages.md`.

Removes: `GWSheaf`, `KSpSheaf`, `TprimeSheaf`, `FSheaf`.

## 1. What the statements use

`GWSheaf k j n` is $\mathbf{GW}^j_n$: shift $j$, degree $n$. From the generated stubs:

| Use | Shift $j$, degree $n$ |
|---|---|
| `GWSheaf k 3 4` (`afw_pi_4_0_of_s_6_3`, `aww_first_stem_s_j_3`, `pi_3_0_of_s_5_3`) | $(3,4)$ |
| `aww_punctured_first_stem_conjecture` | $(m,m+1)$, $m\ge4$ |
| `abh_first_stem_punctured`, `_s3`, `_suspended` | $(m,m+1)$, $-2\le m\le3$ |
| `abh_first_stem_punctured_high` | $(m,m+1)$, $m\le-3$ |
| `KSpSheaf k 3` (`pi_2_0_of_s_3_2`) | symplectic, degree 3 |

So degrees of every sign occur, and $n=j+1$ in every `GWSheaf` use. All these statements assume
$\mathrm{char}\,k\ne2$.

## 2. The definitions, and where they were read

Source: M. Schlichting, *Hermitian K-theory, derived equivalences and Karoubi's fundamental theorem*,
arXiv:1209.0848v3 (7 Sep 2016). The page numbers are those of that version; pages 1–10, 23–26, 40–42, 53–59 and
72–80 were read on 2026-12-15. The paper on exact categories (J. K-Theory 5, 2010) was not obtained; what is needed
of it is restated in the arXiv paper.

- **The category.** $\mathrm{sPerf}(X)$: bounded complexes of vector bundles, weak equivalences the
  quasi-isomorphisms, duality $E\mapsto [E,\mathcal O_X[j]]$ with
  $\mathrm{can}(x)(f)=(-1)^{|x||f|}f(x)$ (§9.1, p. 77; Definition 9.1 asks for an ample family of line bundles and
  $\tfrac12\in\mathcal O_X$; shifts in general: §1.12, Definition 1.35, pp. 23–24). The conflations are the
  degreewise split short exact sequences (Definition 1.5, Example 1.6, p. 10).
- **Degree 0.** $GW_0$ by generators (symmetric spaces $(X,\varphi)$, $\varphi$ a weak equivalence with
  $\varphi^\vee\mathrm{can}=\varphi$) and three relations; the Witt group $W_0$ by the same with metabolic classes
  zero (Definition 1.39, pp. 25–26). $GW^{[j]}_0$, $W^{[j]}$ are these for the shifted duality.
- **Degrees $\ge1$.** The Grothendieck–Witt space is the homotopy fibre of
  $|(w\mathcal R_\bullet\mathcal E)_h|\to|wS_\bullet\mathcal E|$ (§4.2 and §4.4, (4.1), (4.2), pp. 41–42), and
  $GW_n$ is its $\pi_n$. It is the infinite loop space of the spectrum $GW$ (Proposition 5.6, pp. 53–54), and
  $GW^{[j]}_n$ is the $n$-th homotopy group for the shifted duality (Definition 5.7, p. 55).
- **Negative degrees.** $GW^{[j]}_n\cong W^{[j-n]}$ for $n<0$ (Proposition 6.3, p. 58).
- **No Karoubi spectrum is needed** on regular separated noetherian schemes with $\tfrac12$: the map to it is an
  equivalence (Proposition 9.3, p. 78). The sheaf on smooth $k$-schemes is determined by these.

So one construction serves all four shifts; the separate hermitian Q-construction for shifts 0 and 2 of the old
plan is not needed.

## 3. Negative degrees (Konrad, 2026-12-15)

$\mathbf{GW}^j_n$ for $n<0$ is **defined** as the Witt sheaf $\mathbf W^{j-n}$, with the citation of Proposition 6.3
in the docstring; Lean neither checks nor states the comparison with Schlichting's spectrum for now. No axiom.
Package 3.6 adds the comparison later as a `def … : Prop`.

## 4. The packages

In order; 3.1 first, then 3.2 and 3.3 may run in parallel.

### 3.1 The duality on complexes of vector bundles (M)

- **Statement:** for a scheme $X$ and $j\in\mathbb Z$, the bounded complexes of `FiniteLocallyFreeSheaf X` with the
  degreewise split conflations, the quasi-isomorphisms (in `X.Modules`), the duality $[-,\mathcal O_X[j]]$ and `can`;
  pullback along $f$ preserves all of it, compatibly with composites.
- **Uses:** TauCeti `VectorBundle/Dual` (dual, bidual, pullback of the dual), mathlib `HomologicalComplex`.
- **Done when:** `can` is shown natural with $\mathrm{can}^\vee_E\circ\mathrm{can}_{E^\vee}=1$, the dual of a
  quasi-isomorphism is one, and pullback preserves quasi-isomorphisms of bounded complexes of bundles (they are
  split enough: check on stalks, as `shortExact_map_pullback` does).
- **Risk:** signs. Fix them from p. 77 and §1.1, p. 7, and test $j=2$ against a symplectic form.

### 3.2 $GW^{[j]}_0$, $W^{[j]}$ and their sheaves (M)

- **Statement:** the two groups of Definition 1.39, their pullback maps, the presheaves in `AddCommGrpCat.{u}`
  (small because `essentiallySmall_vectorBundles` makes bounded complexes essentially small) and the Nisnevich
  sheaves on `Sm/S`. Define $\mathbf{GW}^j_n$ for $n\le0$: $n=0$ the sheaf of $GW^{[j]}_0$, $n<0$ that of
  $W^{[j-n]}$.
- **Done when:** the sheaves exist; as `def … : Prop`, that $\mathbf{GW}^0_0$ is the sheaf `GWSm` on smooth
  schemes over a perfect field of characteristic not 2 (the test of the definition; neither proved nor assumed).

### 3.3 The Grothendieck–Witt space (L)

- **Statement:** $\mathcal R_n$ and $S_n$ of an exact category with weak equivalences and duality, the simplicial
  categories of symmetric forms and of weak equivalences, the map (4.1), its homotopy fibre, $GW_n=\pi_n$ for
  $n\ge1$, functoriality along exact form functors, smallness, the sheaves.
- **$GW_1$** (Konrad, 2026-12-15): $\pi_1$ of the fibre is not shown abelian, so $GW^{[j]}_1$ is **defined** as
  $\pi_2|(w\mathcal R_\bullet\,\mathrm{sPerf}^{[j+1]})_h|$, the next space of Schlichting's spectrum ((5.1), p. 49).
  That it is $\pi_1$ of the fibre when $2$ is invertible (Theorem 5.5, Proposition 5.6) is a `def … : Prop`.
- **Needs:** the realization of a simplicial category (diagonal of the levelwise nerve), homotopy fibres, and that
  isomorphic form functors induce the same map (a homotopy of realizations). For smallness, pass to a small model
  of the *exact category* first, as `small_quillenK` does, so that no realization lemma is needed.
- **Not needed for the definition:** that $\pi_0$ of the space is the group of 3.2 (Proposition 5.6).

### 3.4 `GWSheaf` and `KSpSheaf` become definitions (S)

- **Statement:** `GWSheaf k j n` by cases from 3.2 and 3.3; `KSpSheaf k n := GWSheaf k 2 n`, after reading at a
  locator that Asok–Fasel's $\mathbf K^{Sp}_n$ is $\mathbf{GW}^2_n$ (from memory, not read for this plan).
- **Smaller step if 3.3 is slow:** `GWSheaf k j n` real for $n\le0$ and a placeholder `GWSheafPos k j n` for
  $n\ge1$. It removes no placeholder from a statement by itself.

### 3.5 $\mathbf T'_n$ and $\mathbf F_n$ (size not known)

Corrected on 2026-12-15 after reading the definitions: no map between $\mathbf{GW}$ and $\mathbf K^M$ is needed. Both
sheaves are cokernels of maps of homotopy sheaves, $\mathbf T'_{2n+2}$ of
$\pi_{2n+1}(\mathrm{Sp}_{2n+2})\to\pi_{2n+1}(\mathrm{Sp}_{2n+2}/\mathrm{Sp}_{2n})$ (arXiv:1204.0770, §3, before Lemma 3.1) and
$\mathbf F_{2n+1}$ of $\pi_{2n}(\mathrm{SL}_{2n+1}/\mathrm{Sp}_{2n})\to\pi_{2n}(\mathrm{SL}_{2n+1}/\mathrm{SL}_{2n})$
(arXiv:1209.5631v4, proof of Theorem 4.3.1). Built: `AsokFaselSheaves.lean`.

### 3.6 The comparison in negative degrees, as a statement (later; size not known)

Build the other side of Proposition 6.3 and state, neither proved nor assumed, that it is the Witt group. Perhaps
without spectra: Proposition 8.7 (p. 72) gives the negative Karoubi–Grothendieck–Witt groups as $GW_0$ of an
idempotent completion of a suspension of the category, and Proposition 9.3 identifies them with $GW$ on regular
schemes with $\tfrac12$. How the suspension is defined (§8) has not been read.

## 5. What it gives

Definitions only: none of the 9 statements becomes provable by this, since each also speaks about an unstable
homotopy sheaf. What it gives is that these statements say something checkable about real objects.
