// /techniques/ and one page per technique.
import { esc, inline } from "../../lib/md.mjs";
import { SITE } from "../config.mjs";
import { ATLAS_ORDER, refs, V } from "../bundle.mjs";
import { metaText, SUB, SUP } from "../text.mjs";
import { atlasPath, atlasTag, crumbsNav, itemLink, kindOf, shortRef } from "../links.mjs";
import { verifBadge } from "../badges.mjs";
import { citeList } from "../sources.mjs";
import { allItems } from "../templates.mjs";
import { page } from "../frame.mjs";

// "Highlight in the atlas": the explorer of each atlas the technique is used in, with it selected (UX review 2026-12-04).
function highlightIn(tid, uses) {
  const as = ATLAS_ORDER.filter((aid) => uses.some(([id]) => kindOf(id)[1]?.atlas === aid));
  return as.length
    ? "<p>Highlight in the atlas: " +
        as.map((aid) => `<a href="${atlasPath(aid)}?hl=contrib&amp;tech=${tid}">${atlasTag(aid)}</a>`).join(" · ") +
        "</p>"
    : "";
}
const usesOf = (tid) => Object.entries(allItems).filter(([, it]) => it.tp.includes(tid) || it.tc.includes(tid));
page("/techniques/", {
  title: "Techniques",
  description:
    `How the values of the atlases were found, grouped by category: ${V.techniques.length} techniques, each with ` +
    "the results that use it.",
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
/** As many whole sentences as fit in `max` characters ("" if the first does not). */
const sentencesFit = (text, max) => {
  let out = "";
  for (const x of text.split(/(?<=[.!?])\s+(?=[\p{Lu}\d])/u)) {
    const next = out ? `${out} ${x}` : x;
    if (next.length > max) break;
    out = next;
  }
  return out;
};
/** A technique's description: whole sentences of its summary, else of its one-line description, else what the page
 *  holds (SEO audit 2026-12-07: 28 were cut off with "…", one inside a formula; a sentence cut at a comma can say
 *  something else than the whole, so none is cut). */
function techDesc(t, n) {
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
    body:
      crumbsNav(
        '<a href="/techniques/">Techniques</a>',
        esc(V.technique_categories.find((c) => c.id === t.category).label),
      ) +
      `<h1>${esc(t.label)}</h1>` +
      (t.description ? `<p class="lede">${inline(t.description, t.id)}</p>` : "") +
      (t.summary
        ? '<section class="summary" aria-labelledby="brief"><h2 id="brief">In brief</h2>' +
          `<p>${inline(t.summary.text, t.id)}</p>` +
          `<p class="legend">Written by Claude from the passages cited below. ${verifBadge(t.summary.verification)}` +
          "</p>" +
          `<h3>Sources</h3>${citeList(t.summary.citations, t.id)}</section>`
        : "") +
      (t.references?.length ? `<p>Literature: ${t.references.map(refLink).join(", ")}</p>` : "") +
      `<h2>Used by (${u.length})</h2>${highlightIn(t.id, u)}<ul>` +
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
