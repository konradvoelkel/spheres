// Errata (SPEC §13.14): mistakes in the literature, attached to cells.
import { esc, inline, tex } from "../lib/md.mjs";
import { atlases, ERRATA, ERRATA_BY_ID, refs } from "./bundle.mjs";
import { plainLabel } from "./text.mjs";
import { cellUrl, shortRef } from "./links.mjs";
import { verifBadge } from "./badges.mjs";
import { sameIdx } from "./notes.mjs";
import { locatorHtml, uncheckedNote } from "./sources.mjs";

const ERRATUM_WORD = {
  disagreement: "disagreement",
  unclear: "didn't understand",
  error: "wrong statement",
  gap: "gap in a proof",
  superseded: "value corrected by later work",
  misprint: "misprint",
  citation: "wrong citation",
};
export const erratumUrl = (id) => `/corrections/${id}/`;
export const errataFor = (atlas, target, source) =>
  ERRATA.filter((e) =>
    (e.about || []).some(
      (c) => c.atlas === atlas && sameIdx(c.source, source) && (!c.target || sameIdx(c.target, target)),
    ),
  ).map((e) => e.id);
/** On whose word an entry is settled (`resolution.basis`); an author sees at once whether a colleague or the atlas says it. */
export const ERRATUM_BASIS = {
  authors: "corrected by the authors",
  other: "settled by another source",
  source: "follows from the paper itself",
  atlas: "concluded here",
};
export const errStateBadge = (e) => {
  const { state, basis } = e.resolution;
  return state === "resolved"
    ? `<span class="badge e-resolved e-by-${esc(basis)}">${esc(ERRATUM_BASIS[basis])}</span>`
    : `<span class="badge e-open">${esc(state)}</span>`;
};
// In the drawer: one line per erratum about the cell, linked to the errata page (like the notes, shorter).
export function erratumTemplate(id) {
  const e = ERRATA_BY_ID[id];
  return (
    `<template id="erratum-${id}"><p class="erratum-line"><a href="${erratumUrl(id)}">${inline(e.title, e.id)}` +
    "</a> " +
    `<span class="badge">${esc(ERRATUM_WORD[e.kind])}</span> ${errStateBadge(e)} ${verifBadge(e.verification)}</p>` +
    "</template>"
  );
}
/** The cell's group as the explorer names it (from the bundle's pages), if the cell is shown. */
function groupTexOf(a, c) {
  for (const pg of a.pages) {
    const cell = pg.cells.find((x) => sameIdx(x.source, c.source) && sameIdx(x.target, c.target));
    if (cell) return cell.group_tex;
  }
  return null;
}
/** Where an erratum is: a link to each cell it is about. */
function errataAboutLinks(about, where) {
  return about
    .map((c) => {
      const a = atlases[c.atlas];
      const pgKey = a.paged ? a.pages.find((p) => sameIdx(p.target, c.target))?.key : null;
      const g = c.target || !a.target_keys.length ? groupTexOf(a, c) : null;
      const label = g
        ? tex(g, false, where)
        : esc(
            Object.entries(c.source)
              .map(([k, x]) => `${k} = ${x}`)
              .join(", "),
          );
      return (
        `<a href="${cellUrl(c.atlas, pgKey, c.target || {}, c.source)}">${label}</a> <span class="legend">in ` +
        `${esc(plainLabel(a.label))}</span>`
      );
    })
    .join("; ");
}
function srcList(xs, where, says = true) {
  return `<ul class="cites">${xs
    .map(
      (s) =>
        `<li><a href="/refs/#ref-${esc(s.ref)}">${esc(shortRef(refs[s.ref]))}</a>, ${locatorHtml(s.locator, s.ref)}` +
        `${says && s.says ? `: ${inline(s.says, where)}` : ""}</li>`,
    )
    .join("")}</ul>`;
}
export function erratumBody(e) {
  const r = e.resolution;
  return (
    `<p><span class="badge">${esc(ERRATUM_WORD[e.kind])}</span> ${errStateBadge(e)} ${verifBadge(e.verification)}</p>` +
    e.statement
      .split(/\n\s*\n/)
      .map((p) => `<p>${inline(p, e.id)}</p>`)
      .join("") +
    `<h2>What the sources say</h2>${srcList(e.sources, e.id)}${uncheckedNote(e.sources)}` +
    `<h2>${r.state === "resolved" ? `Resolved: ${ERRATUM_BASIS[r.basis]}` : "Open"}</h2>` +
    (r.basis === "atlas" ? "<p>No source read here says so; this is the atlas’s own argument.</p>" : "") +
    `<p>${inline(r.text, e.id)}</p>` +
    (r.by?.length ? `<p>Settled by:</p>${srcList(r.by, e.id, false)}` : "") +
    `<h2>What the atlas enters</h2><p>${inline(e.atlas_choice, e.id)}</p>` +
    (e.about?.length ? `<p class="legend">About: ${errataAboutLinks(e.about, e.id)}</p>` : "") +
    `<p class="legend">Recorded ${esc(e.added)}.` +
    (e.verification.note ? ` Verification: ${inline(e.verification.note, e.id)}` : "") +
    "</p>"
  );
}
