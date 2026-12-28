// /refs/: the literature, one line per work, and the works not yet seen; /refs/<id>/: a work (SPEC §13.50). Citations all over the
// site link the line (/refs/#ref-<id>), where the work and its link are; the line links the page.
import { esc, inline } from "../../lib/md.mjs";
import { WRITE } from "../config.mjs";
import {
  B,
  ERRATA,
  ERRATA_BY_ID,
  LIT_NUMBERS,
  NOTES,
  NOTES_BY_ID,
  PROBLEMS,
  PROBLEMS_BY_ID,
  RESTING,
} from "../bundle.mjs";
import { refBibtex } from "../citation.mjs";
import { dataDate } from "../dates.mjs";
import { atlasTag, itemLink, itemUrl, kindOf, noteUrl, problemUrl, refUrl, shortRef } from "../links.mjs";
import { erratumUrl } from "../errata.mjs";
import { refAlpha, refLinks, UNSEEN } from "../sources.mjs";
import { breadcrumbs, pageGraph } from "../jsonld.mjs";
import { descText, fmtN, metaText } from "../text.mjs";
import { page } from "../frame.mjs";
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

export const refUses = (r) => (citedBy[r.id] || new Set()).size;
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
  id.startsWith("note:") ? noteUrl(id.slice(5)) : PROBLEMS_BY_ID[id] ? problemUrl(id) : itemUrl(id);

const citing = (r) => [...(citedBy[r.id] || [])].sort().filter(citingUrl);
const unchecked = (r) =>
  `<span class="badge">${r.type === "article" ? "" : "recent preprint, "}proofs not checked here</span>`;

/** What we say of a work: what it contains, how its notation translates, what was read (SPEC §13.49). */
const refNotes = (r) =>
  [
    ["Contains", r.contains],
    ["Notation", r.notation],
    [r.read?.startsWith("Not read") ? "" : "Read", r.read?.replace(/^Read:? /, "")],
    ["Note", r.note],
  ]
    .filter(([, text]) => text)
    .map(([label, text]) => `<p>${label ? `<strong>${label}:</strong> ` : ""}${inline(text, r.id)}</p>`)
    .join("");
/** A reference's line in the list: the work, where to find it, and how many items cite it; the rest is on the work's page. */
function refLine(r) {
  const by = citing(r).length;
  const links = refLinks(r);
  const marks =
    (r.not_seen
      ? ` <a class="badge unverified" href="#unseen-${esc(r.id)}" title="No copy at hand">not yet seen</a>`
      : "") + (r.proofs_unchecked ? ` ${unchecked(r)}` : "");
  return (
    `<li id="ref-${esc(r.id)}" data-year="${r.year}" data-alpha="${esc(refAlpha(r))}" data-uses="${refUses(r)}">` +
    `<strong>${esc(r.authors.join(", "))}</strong>, <a href="${refUrl(r.id)}"><em>${inline(r.title, r.id)}</em></a>` +
    `${refWhere(r)}, ${r.year}.${links ? ` ${links}` : ""}${marks}` +
    `${by ? ` <span class="legend">cited by ${by}</span>` : ""}</li>`
  );
}

/** A title for the tab and for search: who, when and what, at most 70 characters where the title's first clause allows it
 *  and names no second work (Oda's two papers of 1977 differ in their last clause). */
const refWho = (r) => (r.authors.length > 3 ? `${r.authors[0].split(" ").at(-1)} et al. ${r.year}` : shortRef(r));
const fullTitle = (r) => {
  const what = descText(metaText(r.title));
  const all = `${refWho(r)}: ${what}`;
  // web/site/check.mjs allows 130 characters: three authors with a long title are "First et al." too
  return all.length > 130 && r.authors.length === 3
    ? `${r.authors[0].split(" ").at(-1)} et al. ${r.year}: ${what}`
    : all;
};
function refPageTitle(r) {
  const whole = fullTitle(r);
  const first = `${refWho(r)}: ${descText(metaText(r.title)).split(/[:;] /)[0]}`;
  const alone = B.references.filter((x) => fullTitle(x).startsWith(first)).length === 1;
  return whole.length > 70 && first.length >= 40 && alone ? first : whole;
}
/** How many cells show a value that cites the work, by atlas, and for how many of them the atlas cites nothing else. */
function restingText(r) {
  const per = Object.entries(RESTING[r.id] || {}).sort(([, a], [, b]) => b[0] - a[0]);
  if (!per.length) return "";
  const sum = (i) => per.reduce((n, [, x]) => n + x[i], 0);
  const [all, alone] = [sum(0), sum(1)];
  const cells = (n) => `${fmtN(n)} ${n === 1 ? "cell" : "cells"}`;
  const which =
    all === 1
      ? "It cites"
      : alone === all
        ? "All of them cite"
        : `${fmtN(alone)} of them ${alone === 1 ? "cites" : "cite"}`;
  return (
    `<h2 id="resting">What rests on it</h2><p>${cells(all)} of the atlas ${all === 1 ? "shows" : "show"} a value with this work ` +
    `among its sources, directly or through a map or a rule. ` +
    (alone ? `${which} nothing else for the value.` : `For each of them the atlas cites another work too.`) +
    `</p><ul>${per.map(([a, [n, m]]) => `<li>${atlasTag(a)}: ${cells(n)}${m && alone < all ? `, ${m === n ? (n === 1 ? "" : "all ") : `${fmtN(m)} `}with no other source` : ""}</li>`).join("")}</ul>`
  );
}
// A page that only repeats the line of the list, with few words of ours on the work and few results that cite it, would be a
// thin page in a search index: it is `noindex, follow`, and /refs/ stands for it.
const THIN_WORDS = 40;
const THIN_CITING = 5;
const isThin = (r) =>
  [r.contains, r.notation, r.read, r.note].filter(Boolean).join(" ").split(/\s+/).length < THIN_WORDS &&
  citing(r).length < THIN_CITING;

/** The start of a text, cut after a whole word, with "…" where something is left out. */
const firstWords = (text, max) =>
  text.length <= max ? text : `${text.slice(0, max + 1).replace(/[\s,;:]+\S*$/, "")}…`;

/** The page of a work: what it contains, what of it was read, what cites it, what is wrong in it or settled by it. */
function refPage(r) {
  const by = citing(r);
  const errata = [...(errataOf[r.id] || [])].sort();
  const path = refUrl(r.id);
  const title = refPageTitle(r);
  const links = refLinks(r);
  const n = by.length;
  // Without a venue, works of the same authors and year are told apart by the first words of their titles.
  const twins = B.references.filter((x) => shortRef(x) === shortRef(r)).length > 1;
  const venue =
    [r.venue, r.volume].filter(Boolean).join(" ") || (twins ? firstWords(descText(metaText(r.title)), 45) : "");
  const description =
    `${shortRef(r)}${venue && shortRef(r).length + venue.length < 60 ? ` (${venue})` : ""}: what we use from ` +
    `this work, how much of it we read, and ${n ? `the ${n === 1 ? "one result" : `${n} results`} that cite${n === 1 ? "s" : ""} it` : "where to find it"}.`;
  const graph = pageGraph({
    path,
    title,
    description,
    about: { "@id": workLd(r)["@id"] },
    trail: [
      ["References", "/refs/"],
      [shortRef(r), null],
    ],
  });
  page(path, {
    title,
    description,
    // what cites the work and what is wrong in it, by the dates of these records
    lastmod: dataDate([
      ...by.map((id) => kindOf(id)[1] ?? NOTES_BY_ID[id.replace(/^note:/, "")] ?? PROBLEMS_BY_ID[id]).filter(Boolean),
      ...errata.map((id) => ERRATA_BY_ID[id]),
    ]),
    noindex: isThin(r) ? "follow" : false,
    ld: { "@graph": [...graph["@graph"], workLd(r)] },
    body:
      `<h1>${inline(r.title, r.id)}</h1><p class="lede">${esc(r.authors.join(", "))}${refWhere(r)}, ${r.year}.` +
      `${links ? ` ${links}` : ""}</p>` +
      (r.not_seen
        ? `<p><a class="badge unverified" href="/refs/#unseen-${esc(r.id)}">not yet seen</a> We have found no copy of this work.</p>`
        : "") +
      (r.proofs_unchecked ? `<p>${unchecked(r)}</p>` : "") +
      refNotes(r) +
      (n
        ? `<h2 id="cited-by">Cited by ${n}</h2><ul>` +
          by
            .map((id) => {
              const [, it] = kindOf(id);
              const kind = id.startsWith("note:") ? "note" : PROBLEMS_BY_ID[id] ? "problem" : "";
              const where = it?.atlas ? atlasTag(it.atlas) : kind;
              return `<li>${itemLink(id.replace(/^note:/, ""))}${where ? ` <span class="legend">${where}</span>` : ""}</li>`;
            })
            .join("") +
          "</ul>"
        : "") +
      restingText(r) +
      (errata.length
        ? `<h2 id="corrections">Corrections</h2><ul>` +
          errata
            .map((id) => `<li><a href="${erratumUrl(id)}">${inline(ERRATA_BY_ID[id].title, id)}</a></li>`)
            .join("") +
          "</ul>"
        : "") +
      `<p class="legend"><a href="/refs/#ref-${esc(r.id)}">All references</a></p>`,
  });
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
  searchTitle: "References on homotopy groups of spheres",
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
    `<p class="lede">This list has ${fmtN(B.references.length)} works: those the atlases cite, and a few more that were read or are ` +
    `wanted. In collecting them, Claude went through ` +
    `${fmtN(LIT_NUMBERS.considered)} research papers, sorted them by title and abstract and read ` +
    `${fmtN(LIT_NUMBERS.read)} of them, most only in part (counts as of ${esc(LIT_NUMBERS.as_of)}). This first ` +
    "reading looked only for statements, not for proofs. The page of each work, linked from its title, says what was read.</p>" +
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
    '<ol id="reflist">' +
    refsNewest.map(refLine).join("") +
    "</ol>",
});
for (const r of B.references) refPage(r);
