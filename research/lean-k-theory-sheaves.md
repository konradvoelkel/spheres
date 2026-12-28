# The K-theory sheaves in Lean: why these definitions

The statements of the motivic atlases name the sheaves $\mathbf{K}^M_n$, $\mathbf{K}^{MW}_n$, $\mathbf{GW}$ and $\mathbf{W}$. This note says
which definitions they have in Lean, why these and not others, and what is not proved about them. The files are in
`lean/AtlasOfSpheres/Theory/MilnorWitt/` and `Theory/Morel/`; the header of each says what it proves. "Read" means read at the locator given.
"Ours" marks an argument that has no source and that no expert has read.

## 1. The decisions

- **`KM k n` is Morel's unramified sheaf** (Konrad, 2026-12-11), on the smooth $k$-schemes with the flat morphisms (Morel, *$\mathbb{A}^1$-algebraic
  topology over a field*, Proposition 1.8), and zero for $n<0$. It is not the sheaf of symbols, not the improved Milnor K-theory of Gabber and Kerz, and not
  the symbols up to pointwise vanishing. These three are objects of their own (§2).
- **On all morphisms it is Morel's sheaf too** (his Theorem 1.11), not one built from the rings of sections: `KMSm k n`, for a perfect field $k$.
  For this his axiom (A4) has to be proved (§4). A definition that needs a hard theorem is said to need it.
- **`KMW k n` and `KMWSm k n`** follow the same pattern, for every integer $n$.
- **`GW k` is `KMW k 0` and `WittSheaf k` is `KMW k (-1)`** (Konrad, 2026-12-11); on all morphisms `GWSm`, `WittSheafSm` (§3).
- **Definitions, not axioms** (Konrad, 2026-12-14): the Q-construction and hermitian K-theory behind `GWSheaf` are defined. An axiom that gives data only moves
  the gap one level down, and an axiom about properties could contradict a later definition.
- **Over a base that is not a field**, such as $\mathbb{Z}_{(r)}$, Morel's construction does not apply. There `GWSmOverRing` and `WittSheafSmOverRing` are the Nisnevich
  sheaves of the Grothendieck–Witt and Witt groups of symmetric complexes of vector bundles, right where 2 is invertible.

Where a statement compares only sections over $\operatorname{Spec}k$, it uses the sheaf on flat morphisms; where it compares sheaves, the one on all morphisms.
On the flat morphisms the two agree (`restrictFlatKMSmIso`, `restrictFlatKMWSmIso`). Stating the comparisons of sheaves on the flat site was rejected: it needs quotients and exactness
there, and says less than the sources.

## 2. The other candidates for $\mathbf{K}^M_n$

**Sheafified symbols, `KMSymbols`**: the Nisnevich sheaf of $U\mapsto K^M_n(\Gamma(U,\mathcal{O}))$. Over an infinite field this is the definition of the literature
(Kerz, *The Gersten conjecture for Milnor K-theory*, Invent. Math. 175 (2009), Definition 2.1, for the Zariski topology), and by his Theorem 1.3 and the exact
Gersten complex of his introduction it is the unramified sheaf. **Over $\mathbb{F}_2$ it is the wrong sheaf.** In a local ring with residue field $\mathbb{F}_2$ no
$a$ and $1-a$ are both units, so there are no Steinberg relations; for $a=1+t$ in the henselization of $\mathbb{F}_2[t]$ at $0$ the symbol $\{a,a\}$ is not zero,
but it is zero in $K^M_2$ of the fraction field, and a stalk of an unramified sheaf injects into the generic stalk. This argument is ours; `MilnorSymbols.lean` proves it for rings, not for the
stalk. The failure itself is in the literature: Kerz, *Milnor K-theory of local rings with finite residue fields*, J. Algebraic Geom. 19 (2010), Remark 11 (p. 184). How large a residue field
has to be in degree $n$ is not known to us: Proposition 10 (5) there says that a bound exists and does not give it.

**Improved Milnor K-theory, `KMImproved`** (Gabber; Kerz 2010): the kernel of $K^M_n(A(t))\to K^M_n(A(t_1,t_2))$, sheafified. By Proposition 10 (8) (pp. 181–182; the proof there is a
sketch) its stalks on a smooth scheme over any field are the unramified classes. That it is `KM` is the statement `ImprovedIsUnramified`, neither proved nor assumed.

**Symbols up to pointwise vanishing, `KMPointwise`**: symbols modulo the classes that vanish in the residue field of every point. This is our suggestion and has no source. Restriction along every morphism is
free. That its stalks are the unramified classes has two steps, not formalized:

1. (Ours.) For a regular local ring $A$ with fraction field $F$, a class of $K^M_n(A)$ that is zero in $K^M_n(F)$ is zero in $K^M_n$ of every residue field. Localizing, it is
   enough to treat the residue field of $A$, by induction on $\dim A$: for $\pi\in\mathfrak{m}\smallsetminus\mathfrak{m}^2$, $A_{(\pi)}$ is a discrete valuation ring with residue field
   $E=\operatorname{Frac}(A/\pi)$, and the specialization $K^M_n(F)\to K^M_n(E)$ is reduction on symbols of units of $A_{(\pi)}$; so the class is zero in $K^M_n(E)$, and the
   induction applies to $A/\pi$. No choice has to be shown independent, because a vanishing is proved and no map is constructed. The step at one valuation is in Lean (`map_residue_comp_eq_zero`).
2. For $A$ regular local containing a field, the image of $K^M_n(A)$ in $K^M_n(F)$ is the group of unramified classes: Kerz 2010, Theorem 13 (p. 185) with Proposition 10 (4) and (8).

**Why Morel's.** The atlas's sources argue with residues and specializations, and take this sheaf. We found no definition of $\mathbf{K}^{MW}$ in the style of the improved one, so
residues are needed for `KMW` in any case, and `KM` is the easier case of the same construction. The other definitions share only the map from the symbols with it.

**The comparison.** `kmSymbolsToKM` is the only map of sheaves that sends the class of a symbol to its unramified class. It is an isomorphism exactly when the Gersten theorem holds in the form
`SymbolsLocallyBijective` (`isIso_kmSymbolsToKM_iff`); that statement is neither proved nor assumed.

**Compared with Morel's text.** His Proposition 1.8 is an equivalence of categories between unramified sheaves on smooth morphisms and data with (A1), (A2). Ours is the sheaf of one datum, on the larger class
of flat morphisms: the ramification formula allows every ramification index. Not understood: for a smooth dominant $Y\to X$, a point of codimension one of $Y$ can lie over
the generic point of $X$, and then classes from the function field of $X$ have to be unramified there. We do not see how this follows from his Definition 1.6; it is part of (A3) (ii) in Definition 1.9.
In Lean it is a case of its own.

## 3. $\mathbf{K}^{MW}$, $\mathbf{GW}$ and $\mathbf{W}$

- **A presentation by symbols** of $K^{MW}_*$ of local rings (Gille–Scully–Zhong, arXiv 1501.07631v2, Definition 5.1, Theorem 5.4) has the defect of `KMSymbols` over small fields, and the source
  asks for 2 invertible and at least 5 elements in the residue field unless the ring is a field. One statement of the atlas is about characteristic 2 alone.
- **`GW` from rings of forms** was not chosen because TauCeti has these rings only for fields with 2 invertible, and an unramified theory needs a group for every field. Morel has $\mathbf{GW}$ and
  $\mathbf{W}$ as $\mathbf{K}^{MW}_0$ and $\mathbf{K}^{MW}_{-1}$, and so has the vocabulary of the atlas. For 2 invertible, $K^{MW}_0(F)\cong GW(F)$ and $K^{MW}_n(F)\cong W(F)$, $n<0$, are proved
  (`MilnorWittForms.lean`).
- **What the names say beyond what is proved**: in characteristic 2, that these groups are those of symmetric bilinear forms (Morel's Lemma 2.10); in every characteristic, that a class is
  unramified exactly when its second residue in the Witt ring is zero; and that the comparison respects products.
- **A lead, not taken up**: $\mathbf{GW}$ and $\mathbf{W}$ as Nisnevich sheaves of the groups of forms over the rings of sections, functorial for free and defined over $\mathbb{Z}_{(r)}$ and in characteristic 2.
  It would need the Grothendieck–Witt ring of a commutative ring, or its presentation by units, which is right for local rings with at least 3 elements in the residue field (Hoyois, arXiv 2410.16757v1, Remarks 5.8 and 5.9,
  citing Rogers–Schlichting; read in the HTML version, whose digits are unreliable, so check the 3 in the PDF).
- **Open**: the exact sequence of sheaves $\mathbf{K}^{MW}_{n+1}\xrightarrow{\eta}\mathbf{K}^{MW}_n\to\mathbf{K}^M_n\to0$. Over fields it is proved. Over a smooth scheme it needs unramified lifts of unramified
  classes, which the statements about fields do not give.
- **Higher and negative degrees** (`Theory/KTheory/`), after Schlichting, arXiv 1209.0848v3. $GW^{[j]}_1$ is defined as $\pi_2$ of the next space of his spectrum, because $\pi_1$ of the
  Grothendieck–Witt space is not shown to be abelian (Konrad, 2026-12-15); the comparison is the statement `GW1Comparison`. In degrees $n<0$, $\mathbf{GW}^j_n$ is defined as the Witt sheaf
  $\mathbf{W}^{j-n}$ (Konrad, 2026-12-15), which is his Proposition 6.3 (p. 58). A comparison in negative degrees is not stated yet; Propositions 8.7 (p. 72) and 9.3 (p. 78) might give it without spectra (§8 not read).

## 4. The axiom (A4) and Gabber's presentation lemma

(A4) says that specializing an unramified class twice, on a local scheme of dimension two, gives an unramified class and does not depend on the way. It is what makes the restriction along closed immersions well defined.

**Morel's way** proves (A4) from (HA), (B4) and (B5) (his Theorem 1.46), and (B5) from Gabber's presentation lemma. **Our way does not need the lemma**: a local ring of dimension two
maps to a power series ring over a complete discrete valuation ring, and Weierstrass preparation replaces it. This is possible because our theories are functors on all fields, not only on finitely generated ones. The argument is ours and
checked by Lean, over every field (`MorelCompletionB5.lean`, `MorelTransversalModel.lean`, `MorelTheorem146.lean`).

The lemma would still be needed for Morel's strong $\mathbb{A}^1$-invariance and his theorem "strongly invariant implies strictly invariant", which are not in Lean. What the literature has, for whoever starts there:

| Source | Locator | Base | Form |
|---|---|---|---|
| Colliot-Thélène–Hoobler–Kahn, *The Bloch–Ogus–Gabber theorem* | Theorem 3.1.1, Corollary 3.1.2 (read with proof) | infinite field, perfect or not | below; several points at once |
| Morel, manuscript | Lemma 15 (p. 11), footnote 2 | field | local; the cited proofs are for infinite fields |
| Hogadi–Kulkarni, arXiv 1612.09393v3 | Theorem 1.1, Remarks 1.2, 1.3 | finite field | open neighbourhood of one point |
| Deshmukh–Hogadi–Kulkarni–Yadav, arXiv 1906.09931v4 | Theorem 1.1 | Noetherian domain, all residue fields infinite (so not $\mathbb{Z}_{(r)}$) | Nisnevich-local |
| Bachmann, arXiv 2406.11526v1 | Theorem 2.1, Remark 2.2 | any field | collects the first and the third row; a modern account of Morel's theory |
| Schmidt–Strunk, arXiv 1602.08356v3 | Theorem 2.1 | henselian discrete valuation ring, infinite residue field | Nisnevich-local |
| Bouis–Kundu, arXiv 2506.09910v2 | Corollary 2.2 (pp. 4–6, read with proof), Theorem E (p. 3) | any scheme, any residue field | Nisnevich-local; from the lemma over the residue field by spreading out |
| Česnavičius, arXiv 2009.05299v7 | Proposition 3.6, Lemma 6.3 (read) | field; semilocal ring | the lemma in two steps: a fibration into curves, then a map of the curve to $\mathbb{A}^1$ |

- **Theorem 3.1.1.** $X$ smooth, affine, irreducible of dimension $d$ over an infinite field, $t_1,\dots,t_r\in X$, $Z\subset X$ closed of positive codimension. Then there are
  $\varphi=(\psi,\upsilon)\colon X\to\mathbb{A}^{d-1}\times\mathbb{A}^1$, an open $V\subset\mathbb{A}^{d-1}$ and an open $U\subset\psi^{-1}(V)$ containing the $t_i$ with: $Z\cap U=Z\cap\psi^{-1}(V)$;
  $\psi|_Z$ finite; $\varphi|_U$ étale and a closed immersion $Z\cap U\hookrightarrow\mathbb{A}^1_V$; $\varphi(t_i)\notin\varphi(Z)$ if $t_i\notin Z$; $\varphi^{-1}(\varphi(Z\cap U))\cap U=Z\cap U$.
  The proof takes one generic linear projection.
- **Morel's Lemma 15 says more than this gives.** It has $Y$ finite over the local base $S$. That does not follow from Theorem 3.1.1 by localizing, since the fibre through the point may contain other points of $Z$.
  Whether Lemma 15 holds as printed is not settled here.
- **The form that is enough for (B5)** (ours; compared with the proof of Theorem 3.1.1 step by step, not in Lean). Let $k_0$ be an infinite field, $A$ the local ring of a smooth $k_0$-scheme at a point with a closed specialization whose residue field is separable
  over $k_0$, $n=\dim A\geq1$, and $I\subset A$ a nonzero proper ideal. Then there are a regular local ring $R$ of dimension $n-1$, essentially smooth over $k_0$, a prime $\mathfrak{q}$ of $R[T]$ over $\mathfrak{m}_R$ and a local
  homomorphism $B=R[T]_{\mathfrak{q}}\to A$ that is essentially étale and an isomorphism on residue fields, with $B\to A/I$ surjective. For a radical $I$ it follows from Theorem 3.1.1 by localizing. A shorter proof than the source's needs one point only: $\psi$ linear, finite on $Z$, with independent
  differentials at a closed point $s$; $\upsilon$ any function that completes $\psi$ to étale coordinates at $s$, generates $\kappa(s)$ over $\kappa(\psi(s))$ and separates $s$ from the other points of the fibre;
  then Nakayama's lemma. It uses that $\kappa(s)/k_0$ is separable.
- **Finite base fields** can be reduced to infinite ones by passing to $k(T)$ (Morel's Remark 1.17, pp. 30–31), for axioms like (A4); how far this carries is our reading of four lines, not compared with a second source. The field $k(T)$ is not perfect, so a form of the lemma for perfect fields is not enough.
