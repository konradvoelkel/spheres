// Notes (SPEC §13.9): numerology and interpretation, attached to cells.
import { esc, inline } from "../lib/md.mjs";
import { NOTES, NOTES_BY_ID, refs } from "./bundle.mjs";
import { verifBadge } from "./badges.mjs";
import { essayLink, essaysOf, essayUrl } from "./essays.mjs";
import { noteUrl } from "./links.mjs";
import { citeList } from "./sources.mjs";

// The sections of /notes/ in this order, each with a line of introduction (Konrad, 2026-12-05).
export const NOTE_KIND = {
  numerology: ["Numerology", "Where a number in the tables comes from."],
  interpretation: ["Interpretation", "What an element or a group is: manifolds, maps, structure."],
  beyond: [
    "Beyond the atlas",
    "What the literature knows about homotopy groups of spheres that the atlases do not yet show as cells: other " +
      "completions, localizations and bases.",
  ],
};
export const sameIdx = (a, b) => {
  const keys = Object.keys(a || {});
  return keys.length === Object.keys(b || {}).length && keys.every((k) => a[k] === b[k]);
};
export const notesFor = (atlas, target, source) =>
  NOTES.filter((n) =>
    n.about.some((c) => c.atlas === atlas && sameIdx(c.source, source) && (!c.target || sameIdx(c.target, target))),
  ).map((n) => n.id);
// When a note's subject was found: its `discovered` year if set, else the year of its oldest original source (role
// `original`, or no role), else of its oldest source at all. /notes/ lists each section in that order, old to new, like a
// textbook. The heading shows the year only when it is a real date of discovery (`discovered`, or an original source):
// an exposition's year is not one.
export function noteYear(n, strict = false) {
  if (Number.isInteger(n.discovered)) return n.discovered;
  const years = (pick) =>
    n.citations
      .filter(pick)
      .map((c) => refs[c.ref]?.year)
      .filter((y) => Number.isFinite(y) && y > 0);
  const own = years((c) => !c.role || c.role === "original");
  const all = own.length || strict ? own : years(() => true);
  return all.length ? Math.min(...all) : 9999;
}
export function noteBody(n, h = "h3") {
  const y = noteYear(n, true);
  return (
    `<${h} id="${esc(n.id)}">${inline(n.title, n.id)}` +
    (y < 9999 ? ` <span class="note-year">${y}</span>` : "") +
    ` ${verifBadge(n.verification)}</${h}>` +
    `<p>${inline(n.text, n.id)}</p>${essayLink(n.id)}${citeList(n.citations, n.id)}`
  );
}
/** Markdown with $math$ split after its first sentence: a full stop outside math, followed by a space and a capital,
 *  a digit or math, and not ending a common abbreviation. [first, rest]; rest is "" for a one-sentence text. */
export function splitFirstSentence(md) {
  const s = String(md);
  let math = false;
  for (let i = 0; i < s.length; i++) {
    if (s[i] === "\\") {
      i++;
      continue;
    }
    if (s[i] === "$") {
      math = !math;
      continue;
    }
    if (math || s[i] !== "." || !/\s/.test(s[i + 1] || "")) continue;
    if (/(?:\b(?:e\.g|i\.e|cf|resp|Thm|Prop|Lem|Cor|Def|Rem|Ex|Sec|Ch|vol|p|pp|no|et al)|\b[A-Z])$/.test(s.slice(0, i)))
      continue;
    const rest = s.slice(i + 1).trimStart();
    if (rest && /^[A-Z0-9$(“"]/.test(rest)) return [s.slice(0, i + 1), rest];
  }
  return [s, ""];
}
/** The first sentence, and the second with it where the first says nothing alone ("Localize at a prime $p$."). */
const opening = (md) => {
  const [first, rest] = splitFirstSentence(md);
  return first.length < 40 && rest ? `${first} ${splitFirstSentence(rest)[0]}` : first;
};
/** "Why this group" on the page of a stable stem: the essays about it, then its notes, each with its first sentence and a
 *  link to the whole; those that lead beyond the atlas last. "" for a stem without a note. */
export function whyHtml(atlas, source) {
  const ids = notesFor(atlas, null, source);
  if (!ids.length) return "";
  const kinds = Object.keys(NOTE_KIND);
  const ns = ids.map((id) => NOTES_BY_ID[id]).sort((a, b) => kinds.indexOf(a.kind) - kinds.indexOf(b.kind));
  return (
    '<h2 id="why">Why this group</h2><ul class="why">' +
    essaysOf(ids)
      .map((e) => `<li><a href="${essayUrl(e)}"><strong>${esc(e.title)}</strong></a>. ${esc(e.line)}</li>`)
      .join("") +
    ns
      .map(
        (n) =>
          `<li><a href="${noteUrl(n.id)}">${inline(n.title, n.id)}</a>. ` + `${inline(opening(n.text), n.id)}</li>`,
      )
      .join("") +
    "</ul>\n"
  );
}
// In the drawer a note shows its title and first sentence; the rest opens on demand (the same notes sit on several
// cells, k = 3, 7, 11, 15, 19: UX review 2026-12-04). The notes page shows them in full.
// On the home page and the unstable page (`brief`) a long note keeps only its first sentence and the link: in full the notes made
// a third to a half of the page, and the unstable page passed its 2 MB. The home page then came within 10 KB of it.
const BRIEF_FROM = 500; // characters of the source
export function noteTemplate(id, brief = false) {
  const n = NOTES_BY_ID[id];
  const [first, whole] = splitFirstSentence(n.text);
  const short = brief && whole.length > BRIEF_FROM;
  const rest = short ? "" : whole;
  return (
    `<template id="note-${id}" data-kind="${esc(n.kind)}"><details class="note"><summary><strong>` +
    `${inline(n.title, n.id)}</strong> ` +
    `${verifBadge(n.verification)}<span class="note-first">${inline(first, n.id)}</span></summary>` +
    `${rest ? `<p>${inline(rest, n.id)}</p>` : ""}${essayLink(n.id)}${short ? "" : citeList(n.citations, n.id)}` +
    `<p><a href="${noteUrl(id)}">${short ? "The whole note with its sources, on a page of its own" : "The note on a page of its own"} →</a></p></details></template>`
  );
}
