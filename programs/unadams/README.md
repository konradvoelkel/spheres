# unadams

The $E_2$ page of the unstable Adams spectral sequence at 2, for all spheres at once, with the maps $E$, $H$ and $P$ of the EHP sequence and, on request, all compositions and the map to Ext of the mod 2 Moore spectrum $S/2$. A second program, `unadams-pages`, computes from these and from stable differentials the differentials $d_2$ to $d_8$.

```bash
cargo run --release -- 76 --out DIR     # stem + filtration to 76
cargo run --release -- 76 --out DIR --compositions --moore
cargo run --release --bin unadams-pages -- 76 DIR STABLE OUT
cargo test --release                    # 9 tests, about a second
```

`--threads N` limits the threads; by default all are used. The output does not depend on their number. There are no dependencies.

## What it writes

Four CSV files, a fifth with `--compositions`, and three more with `--moore`. A class is named by sphere, stem, filtration and its number (from 0) in that place.

| File | Columns | Contents |
|---|---|---|
| `dimensions.csv` | sphere, stem, filtration, dimension | the places where $E_2$ is not 0 |
| `E.csv` | sphere, stem, filtration, index, image | $S^n\to S^{n+1}$, same stem and filtration |
| `H.csv` | the same | $S^{n+1}\to S^{2n+1}$, stem $-n$, filtration $-1$ |
| `P.csv` | the same | $S^{2n+1}\to S^n$, stem $+n-1$, filtration $+2$ |
| `compositions.csv` | sphere, stem, filtration, index, stem2, filtration2, index2, image | $x\circ y$ for $x$ on $S^n$ in stem $s$ and $y$ on $S^{n+s}$, both in positive filtrations; products that are 0 are left out |
| `moore.csv` | stem, filtration, index, cell, sphere_classes | a basis of Ext of $S/2$: classes from the bottom cell, or named by their image on the top cell |
| `to_moore.csv` | sphere, stem, filtration, index, image | $S^{2n+1}$ to $S/2$, stem $-2n+1$, filtration $-1$ |
| `moore_products.csv` | stem, filtration, index, stem2, filtration2, index2, image | Ext of $S/2$ as a module over the stable Ext |

`image` lists the numbers of the classes whose sum the image is. A class without a line goes to 0, with two exceptions: $E$ on the last sphere $S^{TOP}$ is not computed, and $P$ only where the image lies in the range.
On spheres beyond $S^{TOP}$ everything in the range is stable; the classes there have the numbers of those on $S^{TOP}$.

## How it works

- **One minimal resolution for each sphere** in the category of unstable modules over the Steenrod algebra. Its generators are a basis of $E_2$.
- **The Milnor basis.** The free unstable module on a class of degree $m$ is the quotient of the Steenrod algebra by the span of the $\mathrm{Sq}(R)$ with $\sum r_i>m$. The basis in each degree is sorted by $\sum r_i$, so all these modules use one multiplication table and cut off its rows.
- **The maps** are chain maps between the resolutions. With $\Omega$ the left adjoint of the suspension, $\Omega P(n+1)$ has the homology of $S^n$ and, one degree up, of $S^{2n+1}$; this is the long exact sequence of $E$, $H$ and $P$.
- **Compositions.** A class $x$ of $S^n$ in stem $s$ and filtration $f$ lifts to a chain map from the resolution of $S^n$ to the one of $S^{n+s+f}$. Its values on generators are the products of $x$ with the classes there; for a class $y$ of $S^{n+s}$ one takes the $f$-fold suspension.
- **Little memory.** A chain map is stored by its values on generators. Matrices exist only while one place is computed. All places of the same stem + filtration are independent and run in parallel.

The program stops with an error if the sequence is not exact where it computes $P$; a test checks exactness everywhere to stem + filtration 26. For the compositions a test checks, to 22 and for all classes, that they are associative and that $E(xy)=E(x)E(y)$, $H(xy)=H(x)y$ and $P(x\circ E^2y)=P(x)\circ y$.

## The map to Ext of $S/2$

The first homology of $\Omega^2P(2n+1)$ is, in its lowest two degrees, the cohomology of $S/2$: it is that of the fibre of the double suspension. With $\tau$ a lift of $h_0$, $Pu\oplus Pv$ with $d(gu)=dg\,u+\tau(g)\,v$ resolves $S/2$, and the program lifts the inclusion to a chain map from it to $\Omega^2P(2n+1)$. That this algebraic map is the one that the map of spaces induces (Mahowald; Theorem `thm:mah` in Baer's paper) we take from the literature; a test checks that it is 0 on double suspensions and that its top cell is $H$.

## The differentials: `unadams-pages`

It starts knowing nothing but the stable differentials in STABLE and that the identity of each sphere survives. For every class $x$ of $E_2$, not only for a basis, it keeps

- `life`: $x$ survives to $E_{\mathrm{life}}$; `end`: it does not survive beyond $E_{\mathrm{end}}$ (99: for ever);
- for each page $r$ a set that contains every representative in $E_2$ of $d_r(x)$;
- `hit`: $x$ is 0 on $E_{\mathrm{hit}}$ (99: not known to be hit).

What is not known is a set that is too large, never a zero. These rules shorten the sets until nothing changes:

- on one sphere: the differentials are linear, defined modulo earlier boundaries, and their values are permanent cycles; if $x$ survives to $E_r$ and not beyond, then $d_r(x)\ne0$;
- naturality for $E$, $H$, $P$ and the map to $S/2$, in both directions;
- the Leibniz rule $d_r(x\circ Ey)=d_r(x)\circ y+x\circ d_r(Ey)$ for $x$ on $S^n$ in stem $s$ and $y$ on $S^{n+s-1}$, both alive on $E_r$, in both directions. It is Proposition `prop:leibniz` of Baer 2026, which cites Bousfield and Kan and Ivanov, Mikhailov and Wu; the latter's proof is read in `proofs/unstable-groups.md` §25.

`--naturality-only` leaves out the last rule. If two rules contradict each other, the program says so and ends with status 1. A place of dimension above 8 is left out, and what goes there counts as unknown (to 76 there is one).

STABLE is written by `scripts/stems/unstable_input.py` from the published data of Lin, Wang and Xu. OUT has a line for each class: sphere (0 is $S/2$), stem, filtration, the class (bits over the basis), `life`, `end`, `hit`, and the sets of the pages that are not decided. A line whose first column is a sphere number states a fact about that sphere which is decided outside the program; `decided.csv` has the five of `proofs/unstable-groups.md` §28, to be appended to STABLE. Nothing is said about $d_9$ and later ones. `scripts/stems/unstable_own.py` reads this file, and the scripts for the groups in the stems 33 to 50 start from it; they need TOP = 84.

## Compared with other programs

- *Baer 2026* (Zenodo 22820890, `jfbaer/adams-ehp`, Apache 2.0) uses the algorithm of Curtis on the lambda algebra, like `scripts/tables/unstable_ext.py`. We read its documentation, its paper, its file formats and, for the comparison of the differentials, some of its scripts. The rules of `unadams-pages` are those of the paper, with other data structures. No code was taken over.
- *sseq* (`SpectralSequences/sseq`, Apache 2.0 or MIT) has examples that resolve unstable modules, one sphere at a time. We did not read or use them.

The bases are not Baer's: he names a class by a leading monomial of the lambda algebra, and this program knows no monomials. `scripts/tables/unstable_compare.py` compares what does not depend on the basis; `scripts/tables/unstable_compare_pages.py` does the same for the differentials. The results are in `proofs/unstable-groups.md`.
