// /corrections/ (called Dissent until 2026-12-23): the atlas's own corrections, what is open, the corrections of papers as a table, the
// other entries (SPEC §13.14); a page per entry with its argument (§13.50); /dissent/ forwards.
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { blocks, esc, inline } from "../../lib/md.mjs";
import { REPO, ROOT, WRITE } from "../config.mjs";
import { ERRATA, refs } from "../bundle.mjs";
import { shortRef } from "../links.mjs";
import { clip, descText, metaText } from "../text.mjs";
import { contribUrl } from "../contribute.mjs";
import { ERRATUM_BASIS, errStateBadge, erratumBody, erratumUrl } from "../errata.mjs";
import { page, subnav } from "../frame.mjs";

// Every erratum has a link to the form, prefilled with the erratum (amendable by its id, service/mod.py) and its first cell, so that
// an author can object where they read it; an open one has a button to settle it in a few words (Konrad, 2026-12-06).
const formUrl = (e) =>
  esc(
    contribUrl({
      atlas: e.about?.[0]?.atlas,
      target: e.about?.[0]?.target,
      source: e.about?.[0]?.source,
      item: e.id,
    }),
  );
const tellUs = (e) =>
  !WRITE
    ? ""
    : e.resolution.state === "open"
      ? `<p class="actions"><a class="button" href="${formUrl(e)}">Resolve this</a> <span class="legend">Know the answer, ` +
        "or a correction by the authors? Say what settles it; a moderator reads the source.</span></p>"
      : `<p class="actions"><a href="${formUrl(e)}">Is this wrong? Tell us</a></p>`;
const paper = (e) => shortRef(refs[(e.correction ?? e.sources[0]).ref]);
const byPaper = (es) => {
  const key = (e) => `${paper(e)} ${(e.correction ?? e.sources[0]).ref} ${e.correction?.place ?? e.sources[0].locator}`;
  return es.toSorted((a, b) => key(a).localeCompare(key(b), "en", { numeric: true }));
};
const isOpen = (e) => e.resolution.state === "open";
const OPEN = ERRATA.filter(isOpen);
const TABLE = byPaper(ERRATA.filter((e) => !isOpen(e) && e.correction));
const OTHER = byPaper(ERRATA.filter((e) => !isOpen(e) && !e.correction));

/** A line of the table: what to change in one's copy of the paper; the argument is on the entry's page. The id is the old address. */
const line = (e) => {
  const c = e.correction;
  const text = (s) => inline(s, e.id);
  return (
    `<tr id="${esc(e.id)}"><td><a href="${erratumUrl(e.id)}">${esc(paper(e))}</a>, ${text(c.place)}</td><td data-l="Printed">${text(c.printed)}</td>` +
    `<td data-l="Should be">${text(c.correct)}</td><td>${errStateBadge(e)}</td></tr>`
  );
};
/** A line of the entries that are no "printed, should be". */
const entry = (e) =>
  `<tr id="${esc(e.id)}"><td>${esc(paper(e))}</td><td><a href="${erratumUrl(e.id)}">${inline(e.title, e.id)}</a></td>` +
  `<td>${errStateBadge(e)}</td></tr>`;
const table = (cls, heads, rows) =>
  `<div class="tablewrap ${cls}"><table><thead><tr>${heads.map((h) => `<th scope="col">${h}</th>`).join("")}</tr></thead>` +
  `<tbody>${rows.join("")}</tbody></table></div>`;
const entries = (es) => table("corr-entries", ["Paper", "What", "How we know"], es.map(entry));
const own = blocks(readFileSync(join(ROOT, "web/content/corrections.md"), "utf8"), "corrections", {
  changelog: REPO ? ` Smaller corrections are in the [changelog](${REPO}/blob/main/CHANGELOG.md).` : "",
});
const SECTIONS = [
  ["own", "Corrections to the atlas", (own.match(/<tr>/g) || []).length - 1, `<div class="own-corr">${own}</div>`],
  ["open", "Open", OPEN.length, entries(OPEN)],
  [
    "papers",
    "Corrections by paper",
    TABLE.length,
    `<p class="legend">${inline(
      "A number alone in a sum or product of groups stands for a cyclic group: $4\\cdot2^3$ is " +
        "$\\mathbb{Z}/4\\oplus(\\mathbb{Z}/2)^3$. The name of the paper leads to the argument.",
      "corrections",
    )}</p>` + table("corr-papers", ["Paper and place", "Printed", "Should be", "How we know"], TABLE.map(line)),
  ],
  ["other", "Gaps in proofs, disagreements and questions, settled", OTHER.length, entries(OTHER)],
].filter(([, , n]) => n);
const settled = ERRATA.filter((e) => !isOpen(e));
const basis = (b) => settled.filter((e) => e.resolution.basis === b).length;
page("/corrections/", {
  title: "Corrections",
  searchTitle: "Corrections to papers on homotopy groups of spheres",
  sub: subnav("Sections of this page", [
    [
      "Corrections",
      SECTIONS.map(([k, label, n]) => [
        `#dissent-${k}`,
        k === "other" ? "Gaps and questions" : label,
        `${n} ${n === 1 ? "entry" : "entries"}`,
      ]),
    ],
  ]),
  sided: true,
  description:
    "What to correct in papers on homotopy groups of spheres, paper by paper, and who says so; the atlas's own " +
    "corrections; and what is open.",
  body:
    '<h1>Corrections</h1><p class="lede">What to correct in the literature on homotopy groups of spheres, paper by paper, ' +
    "as it came up while the atlases were checked against it, and what the atlas itself had wrong. " +
    "Slips of this kind come with every long computation; nothing here belittles the authors, on whose work the " +
    "atlases rest.</p>" +
    `<p>Of ${settled.length} settled entries, ${basis("authors")} are ${ERRATUM_BASIS.authors} themselves, ` +
    `${basis("other")} are ${ERRATUM_BASIS.other}, ${basis("source")} follow from the paper itself, and ` +
    `${basis("atlas")} are <strong>concluded here</strong>: they rest on our argument alone, and we found no source that says so. ` +
    "If an entry misreads your paper, tell us; we correct it and say so. " +
    "Each entry is also shown in the drawer of the cells it is about.</p>" +
    (OPEN.length ? "" : "<p>No entry is open at the moment.</p>") +
    SECTIONS.map(([k, label, , html]) => `<h2 id="dissent-${k}">${label}</h2>${html}`).join(""),
});
for (const e of ERRATA)
  page(erratumUrl(e.id), {
    title: clip(metaText(e.title), 110),
    description: clip(descText(metaText(e.statement.replace(/\\[{}]|\s+/g, " "))), 155),
    lastmod: e.added,
    body:
      `<h1>${inline(e.title, e.id)}</h1><p class="lede">${esc(paper(e))}</p>` +
      `${erratumBody(e)}${tellUs(e)}<p class="legend"><a href="/corrections/">All corrections</a></p>`,
  });
page("/dissent/", {
  title: "Dissent is now called Corrections",
  description: "This page has moved to /corrections/.",
  canonical: "/corrections/",
  noindex: "follow",
  body:
    '<h1>Dissent is now called Corrections</h1><p><a href="/corrections/">Go to the corrections</a></p>' +
    '<template id="moved" data-page="/corrections/"></template>',
});
