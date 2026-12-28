# unstable-ext

The $E_2$ page of the unstable Adams spectral sequence at 2, for all spheres at once, with the maps $E$, $H$ and $P$ of the EHP sequence and, on request, all compositions.

```bash
cargo run --release -- 76 --out DIR     # stem + filtration to 76
cargo run --release -- 76 --out DIR --compositions
cargo test --release                    # 8 tests, under a second
```

`--threads N` limits the threads; by default all are used. The output does not depend on their number. There are no dependencies.

## What it writes

Four CSV files, and a fifth with `--compositions`. A class is named by sphere, stem, filtration and its number (from 0) in that place.

| File | Columns | Contents |
|---|---|---|
| `dimensions.csv` | sphere, stem, filtration, dimension | the places where $E_2$ is not 0 |
| `E.csv` | sphere, stem, filtration, index, image | $S^n\to S^{n+1}$, same stem and filtration |
| `H.csv` | the same | $S^{n+1}\to S^{2n+1}$, stem $-n$, filtration $-1$ |
| `P.csv` | the same | $S^{2n+1}\to S^n$, stem $+n-1$, filtration $+2$ |
| `compositions.csv` | sphere, stem, filtration, index, stem2, filtration2, index2, image | $x\circ y$ for $x$ on $S^n$ in stem $s$ and $y$ on $S^{n+s}$, both in positive filtrations; products that are 0 are left out |

`image` lists the numbers of the classes whose sum the image is. A class without a line goes to 0, with two exceptions: $E$ on the last sphere $S^{TOP}$ is not computed, and $P$ only where the image lies in the range.
On spheres beyond $S^{TOP}$ everything in the range is stable; the classes there have the numbers of those on $S^{TOP}$.

## How it works

- **One minimal resolution for each sphere** in the category of unstable modules over the Steenrod algebra. Its generators are a basis of $E_2$.
- **The Milnor basis.** The free unstable module on a class of degree $m$ is the quotient of the Steenrod algebra by the span of the $\mathrm{Sq}(R)$ with $\sum r_i>m$. The basis in each degree is sorted by $\sum r_i$, so all these modules use one multiplication table and cut off its rows.
- **The maps** are chain maps between the resolutions. With $\Omega$ the left adjoint of the suspension, $\Omega P(n+1)$ has the homology of $S^n$ and, one degree up, of $S^{2n+1}$; this is the long exact sequence of $E$, $H$ and $P$.
- **Compositions.** A class $x$ of $S^n$ in stem $s$ and filtration $f$ lifts to a chain map from the resolution of $S^n$ to the one of $S^{n+s+f}$. Its values on generators are the products of $x$ with the classes there; for a class $y$ of $S^{n+s}$ one takes the $f$-fold suspension.
- **Little memory.** A chain map is stored by its values on generators. Matrices exist only while one place is computed. All places of the same stem + filtration are independent and run in parallel.

The program stops with an error if the sequence is not exact where it computes $P$; a test checks exactness everywhere to stem + filtration 26. For the compositions a test checks, to 22 and for all classes, that they are associative and that $E(xy)=E(x)E(y)$, $H(xy)=H(x)y$ and $P(x\circ E^2y)=P(x)\circ y$.

## Compared with other programs

- *Baer 2026* (Zenodo 22820890, `jfbaer/adams-ehp`, Apache 2.0) uses the algorithm of Curtis on the lambda algebra, like `scripts/tables/unstable_ext.py`. We read its documentation and file formats. No code was taken over.
- *sseq* (`SpectralSequences/sseq`, Apache 2.0 or MIT) has examples that resolve unstable modules, one sphere at a time. We did not read or use them.

The bases are not Baer's: he names a class by a leading monomial of the lambda algebra, and this program knows no monomials. `scripts/tables/unstable_compare.py` compares what does not depend on the basis; the results are in `research/unstable-groups-plan.md`.
