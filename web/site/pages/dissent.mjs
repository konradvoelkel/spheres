// /dissent/: the atlas's own corrections, what is open, the corrections of papers as a table, the other entries (SPEC §13.14).
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { blocks, esc, inline } from "../../lib/md.mjs";
import { REPO, ROOT, WRITE } from "../config.mjs";
import { ERRATA, refs } from "../bundle.mjs";
import { shortRef } from "../links.mjs";
import { contribUrl } from "../contribute.mjs";
import { ERRATUM_BASIS, errStateBadge, erratumBody } from "../errata.mjs";
import { foldAll, foldRow, page, subnav } from "../frame.mjs";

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

const entry = (e) =>
  foldRow({
    id: e.id,
    title: inline(e.title, e.id),
    tags: errStateBadge(e),
    body: erratumBody(e) + tellUs(e),
  });
/** A line of the table: what to change in one's copy of the paper; the argument opens below it. No links in the summary. */
const cell = (label, html) => `<span><span class="c-k">${label}: </span>${html}</span>`;
const line = (e) => {
  const c = e.correction;
  const text = (s) => inline(s, e.id);
  return (
    `<details class="row corr"><summary>${cell("Paper", `<strong>${esc(paper(e))}</strong>, ${text(c.place)}`)}` +
    `${cell("Printed", text(c.printed))}${cell("Should be", text(c.correct))}${cell("How we know", errStateBadge(e))}` +
    `</summary><div class="in" id="${esc(e.id)}"><p><strong>${text(e.title)}</strong></p>` +
    `${erratumBody(e)}${tellUs(e)}</div></details>`
  );
};
const own = blocks(readFileSync(join(ROOT, "web/content/corrections.md"), "utf8"), "corrections", {
  changelog: REPO
    ? ` Smaller corrections are in the [changelog](${REPO}/blob/main/CHANGELOG.md).`
    : "",
});
const SECTIONS = [
  ["own", "Corrections to the atlas", (own.match(/<tr>/g) || []).length - 1, `<div class="own-corr">${own}</div>`],
  ["open", "Open", OPEN.length, OPEN.map(entry).join("")],
  [
    "papers",
    "Corrections by paper",
    TABLE.length,
    `<p class="legend">${inline(
      "A number alone in a sum or product of groups stands for a cyclic group: $4\\cdot2^3$ is " +
        "$\\mathbb{Z}/4\\oplus(\\mathbb{Z}/2)^3$. A line opens to the argument.",
      "dissent",
    )}</p>` +
      '<div class="corr-head" aria-hidden="true"><span>Paper and place</span><span>Printed</span>' +
      `<span>Should be</span><span>How we know</span></div>${TABLE.map(line).join("")}`,
  ],
  ["other", "Gaps in proofs, disagreements and questions, settled", OTHER.length, OTHER.map(entry).join("")],
].filter(([, , n]) => n);
const settled = ERRATA.filter((e) => !isOpen(e));
const basis = (b) => settled.filter((e) => e.resolution.basis === b).length;
page("/dissent/", {
  title: "Dissent",
  sub: subnav("Sections of this page", [
    [
      "Dissent",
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
    '<h1>Dissent</h1><p class="lede">What to correct in the literature on homotopy groups of spheres, paper by paper, ' +
    "as it came up while the atlases were checked against it, and what the atlas itself had wrong. " +
    "Slips of this kind come with every long computation; nothing here belittles the authors, on whose work the " +
    "atlases rest.</p>" +
    `<p>Of ${settled.length} settled entries, ${basis("authors")} are ${ERRATUM_BASIS.authors} themselves, ` +
    `${basis("other")} are ${ERRATUM_BASIS.other}, ${basis("source")} follow from the paper itself, and ` +
    `${basis("atlas")} rest on <strong>our argument</strong> alone: we found no source that says so. ` +
    "If an entry misreads your paper, tell us; we correct it and say so. " +
    "Each entry is also shown in the drawer of the cells it is about.</p>" +
    foldAll +
    (OPEN.length ? "" : "<p>No entry is open at the moment.</p>") +
    SECTIONS.map(([k, label, , html]) => `<h2 id="dissent-${k}">${label}</h2>${html}`).join(""),
});
