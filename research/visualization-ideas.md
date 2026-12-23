# Pictures for the atlas: ideas, five sketches, a proposal (2026-12-23)

Decided: nothing. Konrad chooses first; until then no picture enters the site and nothing in `web/` changes. Konrad asked for
"wild ideas for visualization that enriches the site mathematically or just artistically", and after the first five sketches: "i was
thinking more about static backdrop art". So §0 comes first; the interactive pictures of §1 are a second, separate choice.

Five ideas have a working sketch (one HTML file each, 21 to 25 kB, no library, nothing copied). The sketches are local and
gitignored. Their formulas were checked by a program, §1.6.

Marks: **[M]** mathematics, computed or proved. **[A]** a true picture of one thing used as an analogy for another. **[D]** decoration.
"Unverified" means that no source was read for the claim. It must be read before it goes on a page.

## 0. Static backdrops

Continued in `visual-identity.md`: one motif for each area of the site, as mark and as backdrop.

Seven still drawings, each one SVG file in one ink, drawn behind the head of a page. They do not move and need no script. As a backdrop
each is decoration **[D]**; the lines themselves are computed. All seven are drawn (local, gitignored), alone and behind a mock page, light, dark and at phone width.

| Backdrop | What the lines are | Page it fits | Packed |
|---|---|---|---|
| **Octahedron** | The function J = W³/108f⁴ of §1.3: its lines of constant size and constant angle. The heavy lines are the octahedron's nine mirrors. | `/classical-stable/stem/3/`, or the home page | 29 kB |
| **Trefoils** | 21 fibres of z³/w² over one circle of latitude: trefoils on a torus, any two linked six times | `/classical-unstable/s/2/` | 12 kB |
| **Two become one** | Level lines and gradient lines of u² − 1; the heavy figure eight is the moment when two circles join in the film of 2η = 0 | `/classical-stable/stem/1/` | 18 kB |
| **Ext as a night sky** | The 1,746 classes of the classical E₂ page to stem 95 that lie in the frame, lines for products with h₀, h₁, h₂ | `/ext/` | 16 kB |
| **Spiral** | The stems 1 to 90, eight to the turn: discs for the prime 2, a ring for each odd prime | `/classical-stable/` | 7 kB |
| **Hopf fibres** | 72 fibres over two circles of latitude | `/techniques/hopf_fiber_sequences/` | 24 kB |
| **Frieze** | Seven moments of the film | a thin band, `/classical-stable/stem/1/` | 9 kB |

- **My choice.** Octahedron, Trefoils and Two become one: they fill any format and still read when cut. The night sky is best in dark. The frieze is the weakest
  behind text, since the first moments fade; it is better as a band of its own. The Hopf fibres are the most familiar picture.
- **How on the site.** The file is a CSS mask over the brand colour, so one file serves light and dark. It fades out under the heading; on a phone it stands below the text.
  Not on paper. The policy allows it (`img-src 'self'`). Only behind heads of pages, never behind a table. A screen reader hears nothing, as for the signs of the atlases (SPEC §13.30).
- **One line of truth.** Each page with a backdrop says somewhere what it shows ("The lines are fibres of 6η"), with a link to the picture alone. Otherwise a reader takes it for a stock image.
- **Also for** preview images, slides and posters; the lines are vectors. S for the first, and less for each further one.

## 1. The five interactive ones, in this order

### 1.1 The film of 2η = 0 [M] (sketched)

- **One sees** two circles, each with a frame of three normal vectors that turns once on the way round. They join to one circle with
  two turns. The two turns are undone by the belt trick, and the circle closes. Beside it: the surface the film sweeps out, and the frame as a
  closed path in the space of rotations.
- **Exact.** The curves are the level lines |u² − 1| = c, and the frame turns by the angle of u² − 1. So one turn round each small loop and
  two round the joined one is a fact about a polynomial. The untwisting is an explicit homotopy.
- **Extra.** The surface is a sphere with two holes, and 2 = χ(S²). That is the small version of K3 with 24 holes (§1.3); the remark is
  Tilman Bauer's.
- **Only drawn.** The circles lie in ℝ⁴. The third vector points in the fourth direction and is drawn along the curve.
- **Wrong conclusion to prevent.** That two turns can be undone in ℝ³. They cannot: π₃(S²) = ℤ.
- **Sources.** Framed manifolds and homotopy groups: Putman, *Homotopy groups of spheres and low-dimensional topology*, Theorem 3.1
  (p. 4). The group ℤ/2 and the twisted circle: Theorem 5.5 (p. 11). The Euler characteristic remark: MathOverflow, answer 44885.
- **Pages.** `/classical-stable/stem/1/`, linked from `/classical-stable/`.
- **Done before.** Belt trick animations are common (Wikipedia, "Plate trick"). A film of this framed cobordism was not found in one search.
- **Cost.** M, about 12 kB of script. Without script or motion: five stills of the film as SVG, with the five sentences.

### 1.2 The stems on a spiral with a wavelength [M] (sketched)

- **One sees** the stems 1 to 90 on a spiral. One turn is one wavelength, and a slider changes it. At the period of a prime the image of J
  falls into straight spokes: 8 at p = 2, and 2(p − 1) at odd p.
- **Exact.** Every dot is a value of the atlas. The image of J in the stems 4s − 1 is cyclic of the order of the denominator of B₂ₛ/4s
  (Adams, *On the groups J(X) IV*, Theorems 1.5 and 1.6, p. 22, with the Adams conjecture; already an entry of the atlas).
- **A second wave.** At p = 3 and wavelength 16 = 2(p² − 1) the rest lines up too: the stems 10, 26, 42, 74 and 90 are on one spoke.
  That this is a v₂-periodic family is unverified here.
- **Wrong conclusion to prevent.** That the rest has no pattern, or that a spoke proves a period. At p = 2 a part of the rest in the stems
  8k, 8k + 1 and 8k + 2 is periodic as well.
- **Pages.** `/classical-stable/`, `/techniques/chromatic_spectral_sequence/`, `/techniques/adams_conjecture/`. It also prints well.
- **Done before.** Hatcher draws the stable stems at a prime as charts (`pi.math.cornell.edu/~hatcher/stemfigs/stems.html`, no licence
  stated). A spiral with a changeable period was not found; not searched for thoroughly.
- **Cost.** S, about 5 kB of script and 5 kB of data that the build already has. Without script: one SVG per prime.

### 1.3 K3: twenty-four points on an octahedron [M, with one A] (sketched)

- **One sees** the base sphere of an elliptic K3 surface with the 24 points where the torus breaks. A slider changes the surface.
  The points run along the nine mirrors of the octahedron and meet: 24 = 24·1 = 12·2 = 8·3 = 6·4, at general points, edges, faces, corners.
  A probe shows the torus over any point with its true shape.
- **Exact.** The surface is y² = x³ + λW(t)x + μX(t), with Klein's octahedral forms W and X of degree 8 and 12. Its discriminant is a
  combination of W³ and X², and W³ − X² = 108f⁴, where f vanishes at the corners (checked with integers). At the corners it is the
  elliptic modular surface of level 4, with six fibres I₄ over 0, ±1, ±i, ∞ (Shimada, arXiv 1806.05787, Theorem 1.1, p. 2).
- **Why 24.** The Euler numbers of the singular fibres add up to that of the surface, and the degree of the discriminant is the same number
  (Schütt–Shioda, *Elliptic surfaces*, arXiv 0907.0298, Theorem 6.10, p. 27, and §8.2, p. 39 of the PDF).
- **The link to ν.** 24ν = 0 because p₁(K3) = −48 (Wang–Xu, *A survey of computations of homotopy groups of spheres and cobordisms*, §2.6,
  p. 16). With holes: a vector field with 24 zeros, a small ball removed at each; every edge is S³ = SU(2) with its Lie framing
  (MathOverflow, answer 44885, Bauer). It is an answer there, not a paper.
- **The analogy.** The 24 balls and the 24 broken tori are not the same points. Only the number is the same, χ = 24. The page must say so.
- **Pages.** `/classical-stable/stem/3/`, `/notes/`.
- **Done before.** No interactive picture of the 24 points was found in one search. Kummer surfaces are in the IMAGINARY gallery of Oliver Labs
  (CC BY-NC-SA 3.0).
- **Cost.** M, about 12 kB. Without script: the four special cases as four SVG spheres. That row of four is already a good print.

### 1.4 The Hopf link, with a dial for the number [M] (sketched)

- **One sees** two points on S² to drag, and their two fibres in space. Rings mark the crossings with their signs; half the sum is the linking
  number. The maps z^p/w^q give 1, −1, 2, 3, 4 and 6. For 6 every general fibre is a trefoil.
- **Exact.** Everything; the linking number of two fibres is the Hopf invariant and does not depend on the points (Putman, Lemma 7.1, p. 14).
- **Wrong conclusion to prevent.** That the circles differ in size. In S³ the fibres of the Hopf map are equal great circles; the projection distorts them.
- **Pages.** `/classical-unstable/s/2/`, `/techniques/hopf_fiber_sequences/`, and `/classical-stable/stem/1/` before the film.
- **Done before, often.** Niles Johnson's film (site CC BY-NC 4.0, code GPL); mwalczyk/hopf (CC BY 4.0); the film *Dimensions* (Creative Commons).
  Prints in steel and plastic: Schleimer–Segerman, *Sculptures in S³*, arXiv 1204.4952. New here is only the dial with the count.
- **Cost.** S, about 9 kB. Without script: three stills with 1, 2 and 6.

### 1.5 A point of S⁷ as a Zorn matrix [M] (sketched)

- **One sees** a dot in a disc and an ellipse in space. Together they are one unit octonion: the matrix with a and ā on the diagonal, u and −ū beside it,
  a in ℂ, u in ℂ³. The ellipse is what Re(e^{iθ}u) runs through; a bead marks θ = 0.
- **Two uses.** The seven directions x ↦ exp(φe)x, perpendicular at every point: the frame that makes S⁷ parallelizable. And (xy)z beside x(yz): two
  ellipses that do not agree. For three octonions from one copy of ℍ the ellipses go flat and agree.
- **Exact.** The product is Zorn's rule with a cross product; that this form of the matrices is closed under it and that the norm is
  multiplicative was checked with 500 random triples. A source with a locator for this compact form is still to be read.
- **What it does not show.** Which class of π₇ˢ = ℤ/240 a framing gives.
- **Pages.** `/classical-stable/stem/7/`, the note on S⁷ as unit octonions on `/notes/`, `/exceptional/` (G₂).
- **Done before.** Nothing found; not searched for thoroughly.
- **Cost.** S, about 8 kB. It is the least known picture of the five and needs the most words.

### 1.6 How the sketches were checked

A local program compares the formulas with a second way of computing. Linking numbers: signed crossings for six maps and three pairs of points each, and
Gauss's integral for one pair of each map.
The film: self-linking one, one, then two; the homotopy is closed at every time and constant at the end. K3: the multiplicities 24·1, 12·2, 8·3, 6·4, and
the shape of the torus against the j-invariant. Octonions: norm, alternativity, the seven perpendicular directions. All pass. All five were
looked at in light, dark and at 375 px. Not checked: screen readers, Safari, Firefox, touch.

## 2. For all of them, on this site

- The pages stay static and useful without script. The picture is an SVG written by the build; the script replaces it. This is how the site
  works (SPEC §6.1). The policy is `script-src 'self'`, so the script is a file, loaded only on that page. No WebGL and no library is needed.
- Nothing moves by itself. "Play" starts it, a slider does the same by hand, arrow keys turn the picture.
- Under each picture: what is exact, and what not to conclude. One sentence that changes with the picture is the text for people who do not see it.
- Colours are those of the site. Orange and blue carry a letter, a bead or a place as well.

## 3. The wild ones

- **The three-stem as one poster [M/A].** The twelve chords from 1 to 24 round a clock; at each hour a K3 sphere, at 12 the relation η³ = 12ν with the half
  K3 whose edge is a three-torus (MathOverflow, answer 218053, Schommer-Pries: 12 points removed). Page `/classical-stable/stem/3/`. M. The exact and the
  drawn part need a clear line between them.
- **Lie groups as elements: a gallery [M].** Each compact group with its left-invariant framing is an element: S¹ = η, SU(2) = ν, SU(3) in stem 8, Sp(2) in 10, G₂ in 14,
  SU(4) in 15, Sp(3) in 21; every other simple group gives 0 (Minami, arXiv 2408.02682, Theorem 2 and the remark after it, p. 2, with the
  older sources). Draw each by its root system, on a line of the stems. Pages `/su/`, `/sp/`, `/exceptional/`. S. That paper says ℤ/240 for stem 15 where the
  group has ℤ/480: a possible entry for `/dissent/`, to be read first.
- **η² as a torus you can cut [M].** A framed torus, with the twist counted along each curve on it. The Arf invariant is 1 (Putman, Lemma 10.4, p. 21). The step
  from here to dimension 126 is one sentence: the same invariant, 126-dimensional. Pages `/classical-stable/stem/2/`, `/classical-stable/stem/126/`. M.
- **τ as the third dimension [M].** The chart over ℂ with the weight as height, to turn. Look from above and it is the classical chart, since setting τ = 1 forgets the
  weight; towers of τ stand up, and what τ kills stops. Page `/ext/motivic-c/`. M, the data is there. Easy to misread as a chart of groups; it is a chart of Ext.
- **The atlas as a night sky [D on exact data].** Each class of Ext a star, multiplications by h₀, h₁, h₂ the lines of the constellations, brightness by
  filtration. The names of the classes are the names of the stars. Pages `/ext/classical/`, a poster. S. It says nothing new.
- **A chart one can hear [D on exact data].** The stem is time, the filtration is pitch. The v₁-pattern is a rhythm of eight. The idea of such a sound is older
  (kaygun.github.io, 2013). Sound only on a button, with the chart beside it. S.
- **One sphere, two shadows [M].** S^{a,b} over ℝ: its complex points are a sphere, its real points a smaller one. Conjugation as a mirror; a slider pulls the two sides apart and the
  fixed points stay. For ℙ¹: the sphere and its equator. Pages `/maps/`, `/techniques/real_realization/`, `/c2-stable/`. S. Only the lowest cases can be drawn truly.
- **S⁷ → S⁴ in slices [M].** A point moves on S⁴; its fibre S³ is shown by its own Hopf circles. Two fibres link once, in S⁷; the picture can only show that link in a slice. L.
- **A cover from a cell [D].** The orders of a cell's cyclic parts set the number of points of nested star polygons: every group has its own rosette. The same group has the same
  rosette everywhere, so it is a sign, not an ornament alone. Preview images, printed cards. S.
- **A knitted or printed η [D/M].** The ribbon of the framed circle as a scarf with one full turn; two of them sewn together are the film's middle. A pattern to download. M.

## 4. The rest, one line each

1. The real Hopf map: the edge of a Möbius band over its middle circle; the number 2 before η. [M] S
2. All four Hopf maps in a row, each the same picture with ℝ, ℂ, ℍ, 𝕆. [M/A] M
3. E₈ plumbing: eight disc bundles joined along the diagram; the boundary is Milnor's sphere, which generates a cyclic group of order 28. Locator to read. [A] M
4. The 28 differentiable seven-spheres as a ring, connected sum as a step. [M] S
5. The Kervaire plumbing of two disc bundles, with the dimensions 2, 6, 14, 30, 62, 126 as doors. [A] S
6. The Arf invariant as a vote: 0 or 1 on each class of a surface, the majority wins. [M] S
7. The belt trick alone, with a belt to drag. [M] S; contained in §1.1
8. Boy's surface and the third stem at 2, through immersed surfaces. The link is unverified. [M] M
9. Sphere eversion. Its link to the third stem is unverified. [M] L
10. Borromean rings for a product of three where every product of two vanishes: Toda brackets. [A] S
11. A Toda bracket as two cones glued to a sphere, the two reasons for zero in two colours. [M] M
12. The Whitehead product: the edge of a square, wrapped round two circles; [ι₂, ι₂] = 2η as a link. [M] M
13. Suspension as a film: S¹ to S², and the group ℤ that becomes ℤ/2. [M] S
14. The EHP sequence as a staircase over the unstable table, births and deaths of classes. [M] M
15. James's construction: points on a sphere as beads that may meet. [M] M
16. The seven atlases as a metro map; stations are groups known in both. [D on exact data] M
17. A page for every prime: its spiral, its first stems, its periods. [M] M
18. All stems as a skyline, the primes as colours. [D on exact data] S
19. How the known stems grew, 1935 to 2026, one frame per paper. [M] S
20. The Adams vanishing line as a horizon; nothing above it. [M] S
21. The Kummer surface with its 16 nodes, to turn. True to K3, but no direct link to 24ν. [M] M
22. The Fermat quartic and its lines. The same objection. [M] M
23. The 24-cell for the 24 of ν: units of the Hurwitz quaternions in S³. A coincidence unless someone shows otherwise. [A] S
24. The denominators of Bernoulli numbers as gears whose teeth meet. [D] S
25. The Steenrod algebra as a knitted pattern of its Milnor basis. [D] S
26. ℤ/2 to ℤ/240 as cyclic polygons, one inside the other. [M] S
27. A sphere for each status: the share proved in Lean as the lit part of a moon. [D on exact data] S
28. A fold-out paper model of the pair of trousers with printed frame. [M] S

## 5. Dropped, and why

- **An own sphere eversion.** Very good ones exist: *Outside In*, *The Optiverse* (arXiv math/9905020), Reusser's notebook, and a port of Thurston's
  under GPL 3. A link is better than a copy, and the link to the atlas is unverified.
- **The Fermat quartic as "the K3 behind ν".** The real picture shows neither 24 nor a framing. §1.3 does.
- **Exotic spheres drawn as crumpled balls.** They are smooth and round to a topologist. The picture would teach the error.
- **Drawings of S¹⁵ → S⁸.** Too many dimensions are lost; nothing seen would be true.
- **Images from a generator.** They look like mathematics and are not. Excluded by the task as well.
- **Three-dimensional bars for tables.** They hide values that the grid shows.
- **A moving background on the home page.** A still one is §0. A moving one costs attention on every visit and says nothing.

## 6. The proposal

First the backdrops (§0): choose one to three, and whether they stand on single pages or on every head. The rest is a choice of its own:
build the film (§1.1) first and put the Hopf link (§1.4) before it: together they tell why ℤ becomes ℤ/2, on the page of the first stem. Then the spiral, which is the cheapest.
K3 third, on the page of the third stem. The octonions last. Open for Konrad: which to build; whether pictures stand on the pages of the stems or on a page of their own.
