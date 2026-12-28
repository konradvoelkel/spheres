// Citations and references as HTML.
import { esc, inline, locatorHtml } from "../lib/md.mjs";
export { locatorHtml };
import { B, refs, techniques } from "./bundle.mjs";
import { shortRef } from "./links.mjs";

export function refLinks(r) {
  const out = [];
  if (r.arxiv) out.push(`<a href="https://arxiv.org/abs/${esc(r.arxiv)}">arXiv:${esc(r.arxiv)}</a>`);
  if (r.doi) out.push(`<a href="https://doi.org/${esc(r.doi)}">doi:${esc(r.doi)}</a>`);
  if (r.url) out.push(`<a href="${esc(r.url)}">link</a>`);
  return out.join(" · ");
}
// Citations that only explain or confirm: a value's source line and an item's answer name the others first.
export const SRC_SKIP = new Set(["exposition", "confirmation"]);
const ROLE_LABEL = {
  transcribed_from: "transcribed from",
  original: "original",
  exposition: "exposition",
  confirmation: "confirmation",
};
/** What a citation is for, and whether it was read: "(original; second hand)". */
export const citeRole = (c) => {
  const w = [c.role && ROLE_LABEL[c.role], c.second_hand && "second hand, not read"].filter(Boolean);
  return w.length ? ` <span class="legend">(${esc(w.join("; "))})</span>` : "";
};
export function citeList(cits, where) {
  if (!cits || !cits.length) return "<p>No citation.</p>";
  return (
    '<ol class="cites">' +
    cits
      .map((c) => {
        const r = refs[c.ref];
        return (
          `<li><a href="/refs/#ref-${esc(c.ref)}">${esc(shortRef(r))}</a>${c.locator ? `, ${locatorHtml(c.locator, where)}` : ""}` +
          `${citeRole(c)}${c.note ? ` — ${inline(c.note, where)}` : ""}</li>`
        );
      })
      .join("") +
    "</ol>"
  );
}
/** A cell's own sources on one line, for a table row and the drawer. */
export const citeInline = (cits, where) =>
  cits
    .map(
      (c) =>
        `<a href="/refs/#ref-${esc(c.ref)}">${esc(shortRef(refs[c.ref]))}</a>` +
        `${c.locator ? `, ${locatorHtml(c.locator, where)}` : ""}${citeRole(c)}${c.note ? ` — ${inline(c.note, where)}` : ""}`,
    )
    .join("; ");
export function techList(ts) {
  if (!ts || !ts.length) return "<p>None recorded.</p>";
  return (
    "<ul>" +
    ts
      .map(
        (t) =>
          `<li><a href="/techniques/${t.id}/">${esc(techniques[t.id].label)}</a> <span class="badge">${t.role}` +
          "</span></li>",
      )
      .join("") +
    "</ul>"
  );
}

// Sort keys of the reference list: first author's surname (last word, accents dropped), year, number of citing items.
// The page is built newest first; app.js re-sorts on the buttons (alphabetical, most cited).
export const refAlpha = (r) =>
  `${(r.authors[0] || "").split(/\s+/).pop()} ${r.authors.join(" ")} ${r.year}`
    .normalize("NFD")
    .replace(/[\u0300-\u036f]/g, "")
    .toLowerCase();

export const UNSEEN = [...B.references]
  .filter((r) => r.not_seen)
  .sort((a, b) => refAlpha(a).localeCompare(refAlpha(b)));

/** One line for each kind of source marked `proofs_unchecked` (SPEC §13.42): recent preprints, and articles, whose proofs nobody here has checked. */
export function uncheckedNote(citations) {
  const ids = [...new Set((citations || []).map((c) => c.ref))].filter((id) => refs[id]?.proofs_unchecked);
  const names = (some) => some.map((id) => `<a href="/refs/#ref-${esc(id)}">${esc(shortRef(refs[id]))}</a>`).join(", ");
  const line = (text) => `<p class="legend proofs-unchecked">${text} not checked here.</p>`;
  const articles = ids.filter((id) => refs[id].type === "article");
  const preprints = ids.filter((id) => refs[id].type !== "article");
  return (
    (preprints.length === 1 ? line(`${names(preprints)} is a recent preprint; its proofs were`) : "") +
    (preprints.length > 1 ? line(`${names(preprints)} are recent preprints; their proofs were`) : "") +
    (articles.length ? line(`The proofs in ${names(articles)} were`) : "")
  );
}
