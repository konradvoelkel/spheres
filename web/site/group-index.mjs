// The addresses of the group pages, one per classical sphere and one per stable stem, and the names of the atlases' pages.
import { B, GS, GU, V } from "./bundle.mjs";
import { cap, fmtN, metaText, plural } from "./text.mjs";
import { atlasPath, homotopyGroups } from "./links.mjs";
import { valuesIn } from "./console.mjs";

export const BASE_LOC = Object.fromEntries(V.bases.map((b) => [b.id, b.localization || null]));
export const sphereUrl = (n) => `${atlasPath(GU.id)}s/${n}/`;
export const SPHERE_CELLS = new Map();
if (GU)
  for (const pg of GU.pages)
    for (const c of pg.cells)
      if (c.source.i >= c.target.n)
        (SPHERE_CELLS.get(c.target.n) ?? SPHERE_CELLS.set(c.target.n, []).get(c.target.n)).push(c);
for (const cs of SPHERE_CELLS.values()) cs.sort((x, y) => x.source.i - y.source.i);
export const SPHERE_NS = [...SPHERE_CELLS.keys()].sort((x, y) => x - y);
export const STEM_CELLS = new Map(
  GS
    ? GS.pages
        .flatMap((pg) => pg.cells)
        .filter((c) => c.source.k >= 0)
        .sort((x, y) => x.source.k - y.source.k)
        .map((c) => [c.source.k, c])
    : [],
);
export const STEM_PAGE = new Map([...STEM_CELLS.keys()].map((k) => [k, `${atlasPath(GS.id)}stem/${k}/`]));
export const stemUrl = (k) => STEM_PAGE.get(k) || null;
/** The number of a stem, linked where the stem has a page. */
export const stemLink = (k) => (stemUrl(k) ? `<a href="${stemUrl(k)}">${k}</a>` : String(k));
/** The entries of the classical stable atlas about one stem: integral, at a prime, superseded (each its own page). */
export const STEM_ENTRIES = new Map();
if (GS)
  for (const e of B.entries)
    if (e.atlas === GS.id && Number.isInteger(e.source?.k))
      (STEM_ENTRIES.get(e.source.k) ?? STEM_ENTRIES.set(e.source.k, []).get(e.source.k)).push(e);
// For the drawer (app.js): the page of the cell's sphere or stem, keyed by the index it is found under.
export const groupPages = (a) =>
  a.id === GU?.id
    ? { from: "t", key: "n", what: "sphere", urls: Object.fromEntries(SPHERE_NS.map((n) => [n, sphereUrl(n)])) }
    : a.id === GS?.id
      ? { from: "s", key: "k", what: "stem", urls: Object.fromEntries(STEM_PAGE) }
      : null;
/** The short lists on the atlas pages (and the home page): every sphere, every stem. */
export function groupIndex(a) {
  if (a.id === GU?.id && SPHERE_NS.length) {
    return (
      '<h2 id="by-sphere">By sphere</h2><p>One page per sphere, with every group π<sub>n+k</sub>(S<sup>n</sup>), ' +
      "its value, status and source: " +
      `${SPHERE_NS.map((n) => `<a href="${sphereUrl(n)}">S<sup>${n}</sup></a>`).join(" · ")}</p>`
    );
  }
  if (a.id === GS?.id && STEM_CELLS.size) {
    return (
      '<h2 id="by-stem">By stem</h2><p>One page per stem π<sub>k</sub>' +
      "<sup>s</sup>, with its value, status and source, and the entries of the atlas about it: " +
      `${[...STEM_CELLS.keys()].map((k) => `<a href="${stemUrl(k)}">${k}</a>`).join(" · ")}</p>` +
      '<p><a href="/first-unknown-stable-stem/">What is the first unknown stable stem?</a> · ' +
      '<a href="/orders-of-stable-stems/">The orders of the stable stems, as a list</a> · ' +
      '<a href="/groups-of-homotopy-spheres/">The groups of homotopy spheres</a></p>'
    );
  }
  if (/^(?:classical_(?:su|so|sp|exceptional)|c2_(?:su|spin|sp|exceptional))$/.test(a.id))
    return (
      '<h2 id="real-forms">Real forms</h2><p>The other real forms of these groups, such as SL<sub>n</sub>(ℝ), SO(p, q) and E<sub>8(8)</sub>, have the homotopy groups of ' +
      'their maximal compact subgroups: <a href="/real-forms/">table of the real forms</a>.</p>'
    );
  return "";
}

// An atlas's landing page is its own canonical, a paged atlas's too (SEO audit 2026-12-07: /motivic-unstable/ pointed
// at its default sphere page and was missing from the sitemap).
export const atlasCanon = (aid) => atlasPath(aid);
// Cells with a value of their own on a page, as the sphere picker counts them.
export const valueCount = (pg) =>
  pg.cells.filter((c) =>
    Object.values(c.view.sheaf || {})
      .concat(Object.values(c.view.sections || {}))
      .some((v) => v && c.cands[v.c].origin !== "rule_vanishing"),
  ).length;
export const atlasHead = (aid) => cap(homotopyGroups(aid));
// An atlas's landing page in search: "table" and "homotopy groups of spheres" in its title, what the table holds in its
// description, the atlas's own description added where it fits whole (SEO audit 2026-12-07).
// The groups by the names people type, SU(n) before "special unitary groups" (SEO audit 2026-12-27).
const GROUP_NAMES = {
  classical_su: "SU(n)",
  classical_so: "SO(n)",
  classical_sp: "Sp(n)",
  classical_exceptional: "G₂, F₄, E₆, E₇, E₈",
  c2_su: "SU(n)",
  c2_spin: "Spin(n)",
  c2_sp: "Sp(n)",
  c2_exceptional: "G₂, F₄, E₆, E₇, E₈",
  motivic_sl: "SLₙ",
  motivic_sp: "Spₙ",
  motivic_spin: "Spinₙ",
  motivic_exceptional: "G₂, F₄, E₆, E₇, E₈",
};
export const atlasTitle = (aid) =>
  `Table of ${GROUP_NAMES[aid] ? homotopyGroups(aid).replace(" of the ", ` of ${GROUP_NAMES[aid]}, the `) : homotopyGroups(aid)}`;
export function atlasDesc(a) {
  const v = valuesIn(a);
  const n = B.counts.per_atlas[a.id] || 0;
  let d = v.whole
    ? `${fmtN(v.whole)} ${homotopyGroups(a.id, v.whole)} with a value` +
      `${v.part ? ` and ${fmtN(v.part)} known in part` : ""}, from ${plural(n, "result")}, each ` +
      "with its status and its source."
    : `The ${homotopyGroups(a.id)}: nothing catalogued yet; each cell shows what the maps ` +
      "from the other atlases say about it.";
  const own = metaText(a.description || "").split(/(?<=\.) /)[0];
  for (const more of [own && ` ${own}`, " With the maps to the other atlases."])
    if (more && d.length + more.length <= 160) d += more;
  return d;
}
