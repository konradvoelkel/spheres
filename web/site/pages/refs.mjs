// /refs/: the literature, and the works not yet seen.
import { esc, inline } from "../../lib/md.mjs";
import { WRITE } from "../config.mjs";
import { B, ERRATA, ERRATA_BY_ID, LIT_NUMBERS, NOTES, PROBLEMS, PROBLEMS_BY_ID } from "../bundle.mjs";
import { itemLink, itemUrl, problemUrl } from "../links.mjs";
import { refAlpha, refLinks, UNSEEN } from "../sources.mjs";
import { breadcrumbs } from "../jsonld.mjs";
import { fmtN } from "../text.mjs";
import { foldAll, foldRow, page } from "../frame.mjs";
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

export const refUses = (r) => (citedBy[r.id] || new Set()).size;
const refsNewest = [...B.references].sort((a, b) => b.year - a.year || refAlpha(a).localeCompare(refAlpha(b)));
// Works cited only at second hand because nobody here has a copy (`not_seen`): a call for help below the list.
const refWhere = (r) =>
  `${r.venue ? `, ${esc(r.venue)}` : ""}${r.volume ? ` ${esc(r.volume)}` : ""}${r.pages ? `, ${esc(r.pages)}` : ""}`;
const refCite = (r) =>
  `<strong>${esc(r.authors.join(", "))}</strong>, <em>${inline(r.title, r.id)}</em>${refWhere(r)}, ${r.year}.`;

const unseenSection = !UNSEEN.length
  ? ""
  : // The poster is a joke with a real request behind it (Konrad, 2026-12-07). The section, poster first, is the anchor,
    // so a link to #not-seen shows the poster whole; it stands above the long list, where it is seen.
    '<section id="not-seen"><div class="wanted"><p class="wanted-most">Most</p><p class="wanted-big">Wanted</p>' +
    '<p class="wanted-sub">Dead or alive, preferably as a PDF</p>' +
    '<p class="wanted-reward">Reward: our eternal gratitude, and a citation checked at first hand</p></div>' +
    `<h2>Sources not yet seen (${UNSEEN.length})</h2>` +
    '<p class="lede">The atlas cites these works only at second hand, as other sources quote them: we have not ' +
    "found a copy. " +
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

/** A reference's line in the list, which opens to where it is found and what cites it. */
function refLine(r) {
  const by = [...(citedBy[r.id] || [])].sort().filter(citingUrl);
  const errata = [...(errataOf[r.id] || [])].sort();
  const where = refWhere(r).replace(/^,? /, "");
  const unseen =
    ` <a class="badge unverified" href="#unseen-${esc(r.id)}" title="No copy at hand: cited at second hand only">` +
    "not yet seen</a>";
  const citing = by.map((id) => itemLink(id.replace(/^note:/, "")));
  const dissent = errata.map((id) => `<a href="/dissent/#${esc(id)}">${inline(ERRATA_BY_ID[id].title, id)}</a>`);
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
      (r.note ? `<br><span class="legend">${inline(r.note, r.id)}</span>` : "") +
      (by.length ? `<br>Cited by ${by.length}: ${citing.join(", ")}` : "") +
      (errata.length ? `<br>Dissent here: ${errata.length}: ${dissent.join(", ")}` : "") +
      "</p>",
  });
  return `<li data-year="${r.year}" data-alpha="${esc(refAlpha(r))}" data-uses="${refUses(r)}">${row}</li>`;
}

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
    `<p class="lede">The atlases cite ${fmtN(B.references.length)} works. In collecting them, Claude went through ` +
    `${fmtN(LIT_NUMBERS.considered)} research papers, sorted them by title and abstract and read ` +
    `${fmtN(LIT_NUMBERS.read)} of them in full (counts as of ${esc(LIT_NUMBERS.as_of)}).</p>` +
    unseenSection +
    `<h2>The works cited (${fmtN(B.references.length)})</h2>` +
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
