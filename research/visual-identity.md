# One backdrop for each area of the site

2026-12-23. Decided and built the same day for ten pages: SPEC §13.51 has Konrad's words, the rules and how it works; `web/lib/backdrops.mjs` draws them.
This note keeps the reasons for the motifs and what is open.

## 1. The twelve

One area, one motif: no motif is used for a second area, and none stands for a value or a status.

| Area | Motif | Why this one | Drawn from |
|---|---|---|---|
| **Atlases** | The stable stems on a spiral, eight to the turn | the values themselves; the dark spokes are the image of J | the atlas's data |
| **Maps** | Fibres of the Hopf map | the best-known map between spheres | formula |
| **Ext** | The Adams E₂ page to stem 95 | it is the thing on the page | `data/ext/` |
| **Open problems** | Circles that all touch in one point, the point left white | everything runs towards the one place we cannot fill in | formula |
| **Lean** | The sphere cut by the octahedron's nine mirrors into 48 equal triangles | small pieces that fit without a gap | formula |
| **Tools** | Trefoils wound on a torus, the fibres of a map of Hopf invariant six | the look of something a machine has wound | formula |
| **Techniques** | Two circles become one | the step in the film of 2η = 0: cobordism at work | formula |
| **Notes** | A framed circle, three times, until the frame is at rest | the drawing with which stem 1 is explained | formula |
| **Corrections** (until 2026-12-23 *Dissent*) | Two families of circles, slightly out of register | two sources that almost agree | formula |
| **References** | Every source a spine on a shelf, by year; the taller, the more often the atlas cites it | the shelf of the logo | the atlas's data (width of a spine: decoration) |
| **Contribute** | Circles packed in a circle | in every gap there is room for one more | formula |
| **About** | The globe of the logo, large | the whole | formula |

The third column is a reading, not mathematics. The lines are computed; the programs check that no two circles of the
packing overlap, and the identity behind the octahedron. How often a source is cited is counted as mentions of its id in `data/atlas.yaml`.

## 2. What was tried and dropped

- A round mark beside each heading, the globe of the logo with the motif on it (Konrad: "useless distractions").
- A drawing across the whole width of the page: it ran under the introductions.
- Drawings on *Atlases* and *Maps*: they compete with the console and with the diagram.

## 3. Open

- **Preview images** (`web/assets/og/`): the drawing at full strength with the area's name; here *Atlases* and *Maps* would get theirs. The two are not in
  `web/lib/backdrops.mjs` yet. The atlases keep their grids as cards. (S)
- Seen in Chromium on all ten pages, in Playwright's Firefox and WebKit on four; not on a Mac or an iPad.
