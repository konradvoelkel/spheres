// /refs/: the literature, and the works not yet seen.
import { esc, inline } from "../../lib/md.mjs";
import { WRITE } from "../config.mjs";
import { B, ERRATA, ERRATA_BY_ID, LIT_NUMBERS, NOTES, PROBLEMS, PROBLEMS_BY_ID } from "../bundle.mjs";
import { refBibtex } from "../citation.mjs";
import { itemLink, itemUrl, problemUrl, shortRef } from "../links.mjs";
import { erratumUrl } from "../errata.mjs";
import { refAlpha, refLinks, UNSEEN } from "../sources.mjs";
import { breadcrumbs } from "../jsonld.mjs";
import { fmtN } from "../text.mjs";
import { foldAll, foldRow, page } from "../frame.mjs";
import { writeLater } from "../output.mjs";
import { workLd } from "../item-search.mjs";

const citedBy = {};
const noteCite = (cits, id) =>
  (cits || []).forEach((c) => {
    (citedBy[c.ref] ??= new Set()).add(id);
  });
for (const it of [...B.entries, ...B.families, ...B.rules, ...B.tables, ...B.map_rules, ...B.sequences]) {
  noteCite(it.citations, it.id);
  (it.implications || []).forEach((im) => noteCite(im.citations, it.id));
  (it.cells || []).forEach((c) => noteCite(c.citations, it.id));
}
for (const n of NOTES) noteCite(n.citations, `note:${n.id}`);
for (const p of PROBLEMS) noteCite(p.history, p.id);
// Errata whose sources, or what settles them, include a reference: "Errata here" on /refs/.
const errataOf = {};
for (const e of ERRATA)
  for (const s of [...e.sources, ...(e.resolution.by || [])]) (errataOf[s.ref] ??= new Set()).add(e.id);

const refUses = (r) => (citedBy[r.id] || new Set()).size;
const refsNewest = [...B.references].sort((a, b) => b.year - a.year || refAlpha(a).localeCompare(refAlpha(b)));
// Works of which nobody here has a copy (`not_seen`), cited at second hand or not at all: a call for help above the list.
const refWhere = (r) =>
  `${r.venue ? `, ${esc(r.venue)}` : ""}${r.volume ? ` ${esc(r.volume)}` : ""}${r.pages ? `, ${esc(r.pages)}` : ""}`;
const refCite = (r) =>
  `<strong>${esc(r.authors.join(", "))}</strong>, <em>${inline(r.title, r.id)}</em>${refWhere(r)}, ${r.year}.`;

const refShortLink = (r) => `<a href="#unseen-${esc(r.id)}">${esc(shortRef(r))}</a>`;
const unseenCited = UNSEEN.filter((r) => refUses(r));
const unseenUncited = UNSEEN.filter((r) => !refUses(r));
const unseenSection = !UNSEEN.length
  ? ""
  : // The poster is a joke with a real request behind it (Konrad, 2026-12-07). The section, poster first, is the anchor,
    // so a link to #not-seen shows the poster whole; it stands above the long list, where it is seen.
    '<section id="not-seen"><div class="wanted"><p class="wanted-most">Most</p><p class="wanted-big">Wanted</p>' +
    '<p class="wanted-sub">Dead or alive, preferably as a PDF</p>' +
    '<p class="wanted-reward">Reward: our eternal gratitude, and a citation checked at first hand</p></div>' +
    `<h2>Sources not yet seen (${UNSEEN.length})</h2>` +
    `<p class="lede">We have found no copy of these ${UNSEEN.length} works. ` +
    (unseenCited.length
      ? `${unseenCited.map(refShortLink).join(", ")}: the atlas cites ${unseenCited.length === 1 ? "it" : "them"} at ` +
        "second hand, as other sources quote them. "
      : "") +
    (unseenUncited.length
      ? `${unseenUncited.map(refShortLink).join(", ")}: nothing in the atlas cites ` +
        `${unseenUncited.length === 1 ? "it" : "them"}; we want to see the proofs behind results it takes from ` +
        "elsewhere. "
      : "") +
    "If you can tell us where one is (a library scan, the author's page, a reprint), or can check the cited " +
    "statement at its page, " +
    "please " +
    (WRITE ? 'use <a href="/contribute/">Add information</a> or ' : "") +
    'write to the address in the <a href="/impressum/">Impressum</a>. ' +
    "When a copy turns up, the cited statement is read at its page (so far always by Claude) and only then marked " +
    "<em>citation checked</em>, with who read it and when; a reader's report alone does not mark it checked.</p>" +
    '<ol class="unseen">' +
    UNSEEN.map(
      (r) =>
        `<li id="unseen-${esc(r.id)}">${refCite(r)} <a href="#ref-${esc(r.id)}">In the list</a>` +
        `<br>Would settle: ${inline(r.not_seen.wanted, r.id)}` +
        '<br><span class="legend">' +
        (r.not_seen.searched ? `Looked for: ${esc(r.not_seen.searched)}` : "Not looked for yet.") +
        "</span></li>",
    ).join("") +
    "</ol></section>";
/** The page of what cites a reference: a note (note:<id>), a problem or an item. */
const citingUrl = (id) =>
  id.startsWith("note:") ? `/notes/#${id.slice(5)}` : PROBLEMS_BY_ID[id] ? problemUrl(id) : itemUrl(id);

/** What we say of a work: what it contains, how its notation translates, what was read (SPEC §13.49). */
const refNotes = (r) =>
  [
    ["Contains", r.contains],
    ["Notation", r.notation],
    [r.read?.startsWith("Not read") ? "" : "Read", r.read?.replace(/^Read:? /, "")],
    ["Note", r.note],
  ]
    .filter(([, text]) => text)
    .map(
      ([label, text]) =>
        `<br><span class="legend">${label ? `<strong>${label}:</strong> ` : ""}${inline(text, r.id)}</span>`,
    )
    .join("");
/** A reference's line in the list, which opens to where it is found and what cites it. */
function refLine(r) {
  const by = [...(citedBy[r.id] || [])].sort().filter(citingUrl);
  const errata = [...(errataOf[r.id] || [])].sort();
  const where = refWhere(r).replace(/^,? /, "");
  const unseen =
    ` <a class="badge unverified" href="#unseen-${esc(r.id)}" title="No copy at hand">` + "not yet seen</a>";
  const citing = by.map((id) => itemLink(id.replace(/^note:/, "")));
  const corrections = errata.map((id) => `<a href="${erratumUrl(id)}">${inline(ERRATA_BY_ID[id].title, id)}</a>`);
  const row = foldRow({
    id: `ref-${r.id}`,
    h: "span",
    title: `<strong>${esc(r.authors.join(", "))}</strong>, <em>${inline(r.title, r.id)}</em>, ${r.year}`,
    tags:
      (r.not_seen ? '<span class="badge unverified">not yet seen</span> ' : "") +
      (r.proofs_unchecked ? '<span class="badge">recent preprint, proofs not checked here</span> ' : "") +
      (by.length ? `cited by ${by.length}` : ""),
    body:
      `<p>${where ? `${where}. ` : ""}${refLinks(r)}` +
      (r.not_seen ? unseen : "") +
      refNotes(r) +
      (by.length ? `<br>Cited by ${by.length}: ${citing.join(", ")}` : "") +
      (errata.length ? `<br>Corrections: ${corrections.join(", ")}` : "") +
      "</p>",
  });
  return `<li data-year="${r.year}" data-alpha="${esc(refAlpha(r))}" data-uses="${refUses(r)}">${row}</li>`;
}

// every work in one file, sorted by key
writeLater.push([
  "data/spheres.bib",
  [...B.references]
    .sort((a, b) => (a.id < b.id ? -1 : 1))
    .map((r) => refBibtex(r))
    .join("\n\n") + "\n",
]);

page("/refs/", {
  title: "References",
  description: "The literature cited by the atlases, with the results that cite each source.",
  script: true,
  ld: {
    "@graph": [
      ...refsNewest.map(workLd),
      breadcrumbs([
        ["Atlases", "/"],
        ["References", null],
      ]),
    ],
  },
  body:
    "<h1>References</h1>" +
    // how much literature stands behind the list (scripts/literature_numbers.py)
    `<p>This list has ${fmtN(B.references.length)} works: those the atlases cite, and a few more that were read or are ` +
    `wanted. In collecting them, Claude went through ` +
    `${fmtN(LIT_NUMBERS.considered)} research papers, sorted them by title and abstract and read ` +
    `${fmtN(LIT_NUMBERS.read)} of them, most only in part (counts as of ${esc(LIT_NUMBERS.as_of)}). This first ` +
    "reading looked only for statements, not for proofs. For each work below, “Read” says what was read.</p>" +
    '<p><a class="dl" href="/data/spheres.bib" download="spheres.bib" type="application/x-bibtex">Download all as ' +
    "BibTeX</a></p>" +
    unseenSection +
    `<h2>The works (${fmtN(B.references.length)})</h2>` +
    // in the page from the start, so that nothing moves when lists.js runs (SEO audit 2026-12-16: /refs/ shifted on
    // load); without JavaScript, nojs.css hides it
    '<p class="filter" id="ref-sort" data-js>Sort: <button type="button" data-sort="new" aria-pressed="true">newest ' +
    "first</button> " +
    '<button type="button" data-sort="alpha" aria-pressed="false">alphabetical</button> <button type="button" ' +
    'data-sort="uses" aria-pressed="false">most cited</button></p>' +
    `${foldAll}<ol id="reflist">` +
    refsNewest.map(refLine).join("") +
    "</ol>",
});
