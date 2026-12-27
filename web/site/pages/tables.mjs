// /tables/: the published tables taken over, by atlas (M10).
import { esc } from "../../lib/md.mjs";
import { ATLAS_ORDER, atlases, B, refs } from "../bundle.mjs";
import { plainLabel, plural } from "../text.mjs";
import { atlasTag, itemUrl, shortRef, titleHtml } from "../links.mjs";
import { itemBadge, verifBadge } from "../badges.mjs";
import { page, subnav } from "../frame.mjs";
import { locatorHtml } from "../sources.mjs";

/** The range a table covers, per index: "n 1–8, i 1–12". */
function tableRange(t) {
  const lo = {};
  const hi = {};
  for (const c of t.cells)
    for (const [k, x] of Object.entries({ ...(c.target || {}), ...(c.source || {}) })) {
      if (typeof x !== "number") continue;
      lo[k] = Math.min(lo[k] ?? x, x);
      hi[k] = Math.max(hi[k] ?? x, x);
    }
  return Object.keys(lo)
    .map((k) => `${k} ${lo[k] === hi[k] ? lo[k] : `${lo[k]}–${hi[k]}`}`)
    .join(", ");
}
const tableSources = (t, role) =>
  (t.citations || [])
    .filter((c) => refs[c.ref] && (role ? c.role === role : !["original", "transcribed_from"].includes(c.role)))
    .map(
      (c) =>
        `<a href="/refs/#ref-${esc(c.ref)}">${esc(shortRef(refs[c.ref]))}</a>${c.locator ? `, ${locatorHtml(c.locator, c.ref)}` : ""}`,
    )
    .join("; ");
const TABLES_SUB = subnav("Atlases on this page", [
  [
    "Atlas",
    ATLAS_ORDER.filter((aid) => B.tables.some((t) => t.atlas === aid)).map((aid) => [
      `#tables-${aid}`,
      plainLabel(atlases[aid].label),
      plural(B.tables.filter((t) => t.atlas === aid).length, "table"),
    ]),
  ],
]);
page("/tables/", {
  title: "Source tables",
  searchTitle: "Published tables of homotopy groups of spheres",
  sub: TABLES_SUB,
  sided: true,
  description:
    `The ${B.tables.length} published tables the atlases take values from, by atlas: original source, the copy ` +
    "read, range and verification.",
  body:
    '<h1>Source tables</h1><p class="lede">The published tables whose values the atlases take over, ' +
    `${B.tables.length} in all. ` +
    "The original is the work where the values were first computed; a table transcribed from a later copy (a book, " +
    "a survey) names both. " +
    "Each table has its own page with every cell and its sources.</p>" +
    ATLAS_ORDER.filter((aid) => B.tables.some((t) => t.atlas === aid))
      .map(
        (aid) =>
          `<h2 id="tables-${aid}">${atlasTag(aid)}</h2>` +
          '<div class="tablewrap"><table><thead><tr><th>Table</th><th>Original</th>' +
          "<th>Transcribed from</th><th>Other sources</th><th>Range</th><th>Cells</th><th>Status</th></tr>" +
          "</thead><tbody>" +
          B.tables
            .filter((t) => t.atlas === aid)
            .map(
              (t) =>
                `<tr id="table-${t.id}"><td><a href="${itemUrl(t.id)}">${titleHtml(t)}</a><br><code ` +
                `class="item-id">${esc(t.id)}</code></td>` +
                `<td>${tableSources(t, "original") || "—"}</td><td>${tableSources(t, "transcribed_from") || "—"}` +
                `</td><td>${tableSources(t, null) || "—"}</td>` +
                `<td>${esc(tableRange(t))}</td><td>${t.cells.length}</td><td>${itemBadge(t)} ` +
                `${verifBadge(t.verification)}</td></tr>`,
            )
            .join("") +
          "</tbody></table></div>",
      )
      .join(""),
});
