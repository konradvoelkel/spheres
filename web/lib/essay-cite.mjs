// Citations in an essay: "[@Id]", "[@Id, p. 3]", "[@A; @B, §2]" become numbers in brackets that link to a list of
// references at the end of the text. Pure; web/site/pages/essays.mjs gives the records.
import { esc, inline } from "./md.mjs";

const ONE = "@([A-Za-z0-9]+)(?:,\\s*([^\\];@]+))?";
const CITE = new RegExp(`\\[(${ONE}(?:;\\s*${ONE})*)\\]`, "g");

/** The citations of a text in order: [{ids: [...], parts: [{id, locator}]}]. */
const parse = (body) =>
  body.split(/;\s*(?=@)/).map((p) => {
    const m = p.match(new RegExp(`^${ONE}$`));
    return { id: m[1], locator: m[2]?.trim() || null };
  });

/** The ids a text cites, each once, in the order of their first citation. */
export const citedIds = (md) => [...new Set([...md.matchAll(CITE)].flatMap((m) => parse(m[1]).map((p) => p.id)))];

/** Sort key of a work: first author's surname (last word, accents dropped), all authors, year. */
export const alphaKey = (r) =>
  `${(r.authors[0] || "").split(/\s+/).pop()} ${r.authors.join(" ")} ${r.year}`
    .normalize("NFD")
    .replace(/[\u0300-\u036f]/g, "")
    .toLowerCase();

/**
 * The numbers of the cited works: alphabetical by first author, then by year. `records` maps an id to its record; an id
 * without a record is an error, with the place.
 */
export function numbering(md, records, where = "") {
  const ids = citedIds(md);
  const missing = ids.filter((id) => !records[id]);
  if (missing.length) throw new Error(`${where}: cited but not in a bibliography: ${missing.join(", ")}`);
  const sorted = ids
    .map((id) => records[id])
    .sort((a, b) => alphaKey(a).localeCompare(alphaKey(b)) || a.year - b.year || a.id.localeCompare(b.id));
  return new Map(sorted.map((r, i) => [r.id, i + 1]));
}

/**
 * The text with each citation replaced by a placeholder {{citeN}}, and the HTML of the placeholders (for the `vars` of
 * md.mjs's blocks).
 */
export function citeVars(md, numbers) {
  const vars = {};
  let n = 0;
  const text = md.replace(CITE, (_m, body) => {
    const html =
      '<span class="cite">[' +
      parse(body)
        .map(
          ({ id, locator }) => `<a href="#ref-${esc(id)}">${numbers.get(id)}</a>${locator ? `, ${esc(locator)}` : ""}`,
        )
        .join("; ") +
      "]</span>";
    vars[`cite${n}`] = { html };
    return `{{cite${n++}}}`;
  });
  return { text, vars };
}

/** "A", "A and B", "A, B and C": the authors as the record prints them. */
export const authorList = (authors) =>
  authors.length < 3 ? authors.join(" and ") : `${authors.slice(0, -1).join(", ")} and ${authors.at(-1)}`;

/** One work as a line of the list: authors, title, where and when it appeared. */
export function workLine(r) {
  const place = [r.venue && esc(r.venue) + (r.volume ? ` ${esc(r.volume)}` : ""), r.publisher && esc(r.publisher)]
    .filter(Boolean)
    .join(", ");
  return (
    `${esc(authorList(r.authors))}. <cite>${inline(r.title, r.id)}</cite>. ` +
    `${place ? `${place} ` : ""}(${r.year})${r.pages ? `, ${esc(r.pages)}` : ""}.`
  );
}
