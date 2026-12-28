// /techniques/ and one page per technique.
import { esc, inline } from "../../lib/md.mjs";
import { SITE } from "../config.mjs";
import { ATLAS_ORDER, atlases, bases, refs, V } from "../bundle.mjs";
import { defaultBase } from "../console.mjs";
import { dataDate } from "../dates.mjs";
import { metaText, plainLabel, sentencesFit, SUB, SUP } from "../text.mjs";
import { atlasTag, crumbsNav, itemLink, kindOf, pageUrl, shortRef } from "../links.mjs";
import { verifBadge } from "../badges.mjs";
import { citeList } from "../sources.mjs";
import { allItems } from "../templates.mjs";
import { ESSAYS, essayUrl } from "../essays.mjs";
import { page } from "../frame.mjs";

// "Highlight in the atlas" (UX review 2026-12-04): per atlas the view (sphere, base, level) in which the grid
// highlights cells for the technique, the one the atlas opens on if it does, else the one with the most. Counted as
// grid-core.js does (variantFor, cellShows, techClass) in the window of the first axes, so no link opens a grid without a highlighted cell.
const VIEWS = {}; // technique -> atlas -> [{pg, base, level, n}]
for (const a of Object.values(atlases))
  for (const pg of a.pages)
    for (const base of a.bases)
      for (const level of a.levels) {
        const n = {};
        const mode = Object.keys(a.modes)[0];
        const { x, y } = (pg.ranges || a.ranges)[mode];
        for (const c of pg.cells) {
          const [cx, cy] = c.xy[mode];
          if (cx < x[0] || cx > x[1] || cy < y[0] || cy > y[1]) continue;
          const s = c.view[level]?.[base] || (level === "sections" && c.view.sheaf?.[base]);
          const cand = s && s.status !== "open_unknown" ? c.cands[s.c] : null;
          if (!cand || cand.localization?.kind === "rationalization") continue; // left out of the view that opens
          for (const t of new Set(cand.techniques.map((k) => k.id))) n[t] = (n[t] || 0) + 1;
        }
        for (const [t, k] of Object.entries(n)) ((VIEWS[t] ||= {})[a.id] ||= []).push({ pg, base, level, n: k });
      }
function highlightIn(tid) {
  const links = ATLAS_ORDER.filter((aid) => VIEWS[tid]?.[aid]).map((aid) => {
    const a = atlases[aid];
    const level0 = a.levels.includes("sections") ? "sections" : a.levels[0];
    const opens = (v) => v.base === defaultBase(a) && v.level === level0;
    const views = VIEWS[tid][aid];
    const most = (vs) => vs.reduce((x, y) => (y.n > x.n ? y : x));
    const v = views.some(opens) ? most(views.filter(opens)) : most(views);
    const q =
      (v.base === defaultBase(a) ? "" : `base=${v.base}&amp;`) + (v.level === level0 ? "" : `level=${v.level}&amp;`);
    const where = [
      a.paged ? plainLabel(v.pg.sphere_tex) : "",
      v.base === defaultBase(a) ? "" : plainLabel(bases[v.base].label),
    ].filter(Boolean);
    return (
      `<a href="${pageUrl(aid, v.pg.key)}?${q}hl=contrib&amp;tech=${tid}">${atlasTag(aid)}` +
      `${where.length ? ` ${esc(where.join(", "))}` : ""}</a> (${v.n} cell${v.n === 1 ? "" : "s"})`
    );
  });
  return links.length ? `<p>Highlight in the atlas: ${links.join(" · ")}</p>` : "";
}
const usesOf = (tid) => Object.entries(allItems).filter(([, it]) => it.tp.includes(tid) || it.tc.includes(tid));
page("/techniques/", {
  title: "Techniques",
  searchTitle: "Techniques for homotopy groups of spheres",
  description:
    `How the values of the atlases were found, grouped by category: ${V.techniques.length} techniques, each with ` +
    "the results that use it.",
  sided: true,
  body:
    '<h1>Techniques</h1><p class="lede">Select techniques in an explorer to highlight the cells that use them.</p>' +
    V.technique_categories
      .map((cat) => {
        const ts = V.techniques.filter((t) => t.category === cat.id);
        return ts.length
          ? `<h2>${esc(cat.label)}</h2><ul>` +
              ts
                .map((t) => {
                  const u = usesOf(t.id);
                  return (
                    `<li><a href="/techniques/${t.id}/">${esc(t.label)}</a>: ${u.length} result` +
                    `${u.length === 1 ? "" : "s"} (` +
                    u.filter(([, it]) => it.tp.includes(t.id)).length +
                    " primary)</li>"
                  );
                })
                .join("") +
              "</ul>"
          : "";
      })
      .join(""),
});
/** A technique's description: whole sentences of its summary, else of its one-line description, else what the page
 *  holds (SEO audit 2026-12-07: 28 were cut off with "…", one inside a formula; a sentence cut at a comma can say
 *  something else than the whole, so none is cut). */
const DESCRIPTIONS = {
  // the site's most frequent search term: what they are, before what they give (SEO audit 2026-12-27)
  hopf_fiber_sequences:
    "The Hopf fibrations S³→S², S⁷→S⁴ and S¹⁵→S⁸ are bundles of spheres with fibers S¹, S³ and S⁷. " +
    "The first gives πᵢ(S³) ≅ πᵢ(S²) for i ≥ 3.",
  // the summary's first sentence has a formula that reads badly as plain text
  hurewicz:
    "The first nonzero homotopy group of a simply connected space is its first nonzero homology group. " +
    "So πₙ(Sⁿ) = ℤ, and πᵢ(Sⁿ) = 0 for i < n.",
};
function techDesc(t, n) {
  if (DESCRIPTIONS[t.id]) return DESCRIPTIONS[t.id];
  // not plainLabel: a script without a Unicode form keeps its ^ (Ω^VΣ^VY, not ΩVΣVY)
  const txt = (md) => metaText(md).replace(/([_^])([^\s{}\\])/g, (m, op, ch) => (op === "_" ? SUB : SUP)[ch] ?? m);
  const sum = t.summary ? txt(t.summary.text) : "";
  const one = t.description ? txt(t.description).replace(/([^.])$/, "$1.") : "";
  for (const d of [sentencesFit(sum, 160), sentencesFit(one, 160)]) if (d.length >= 50) return d;
  return (
    `How the ${SITE} uses ${t.label}: the method in brief, its sources` +
    (n ? `, and the ${n === 1 ? "result that uses" : `${n} results that use`} it` : "") +
    "."
  );
}
const refLink = (id) => `<a href="/refs/#ref-${id}">${esc(shortRef(refs[id]))}</a>`;
for (const t of V.techniques) {
  const u = usesOf(t.id);
  page(`/techniques/${t.id}/`, {
    title: t.label,
    description: techDesc(t, u.length),
    lastmod: dataDate([t, ...u.map(([id]) => kindOf(id)[1]).filter(Boolean)]),
    body:
      crumbsNav(
        '<a href="/techniques/">Techniques</a>',
        esc(V.technique_categories.find((c) => c.id === t.category).label),
      ) +
      `<h1>${esc(t.label)}</h1>` +
      (t.description ? `<p class="lede">${inline(t.description, t.id)}</p>` : "") +
      ESSAYS.filter((e) => e.technique === t.id)
        .map((e) => `<p>Longer: <a href="${essayUrl(e)}">${esc(e.title)}</a></p>`)
        .join("") +
      (t.summary
        ? '<section class="summary" aria-labelledby="brief"><h2 id="brief">In brief</h2>' +
          `<p>${inline(t.summary.text, t.id)}</p>` +
          `<p class="legend">Written by Claude from the passages cited below. ${verifBadge(t.summary.verification)}` +
          "</p>" +
          `<h3>Sources</h3>${citeList(t.summary.citations, t.id)}</section>`
        : "") +
      (t.example
        ? '<section class="summary" aria-labelledby="example"><h2 id="example">Example</h2>' +
          `<p>${inline(t.example.text, t.id)}</p>` +
          `<p class="legend">Written by Claude from the passages cited below. ${verifBadge(t.example.verification)}` +
          "</p>" +
          `<h3>Sources of the example</h3>${citeList(t.example.citations, t.id)}</section>`
        : "") +
      (t.references?.length ? `<p>Literature: ${t.references.map(refLink).join(", ")}</p>` : "") +
      `<h2>Used by (${u.length})</h2>${highlightIn(t.id)}<ul>` +
      u
        .map(
          ([id, it]) =>
            `<li>${itemLink(id)} <span class="badge">${it.kind}</span> <span class="badge">` +
            (it.tp.includes(t.id) ? "primary" : "contributory") +
            "</span></li>",
        )
        .join("") +
      "</ul>",
  });
}
