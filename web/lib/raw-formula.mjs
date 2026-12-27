// Formulas of families with their parameters, and the check that no page shows a formula that was never typeset.

/** A family's text with its parameters as letters: "\\pi_{@{r-d+1}}" -> "\\pi_{r-d+1}", "@{2*d-1}" -> "2d-1". */
export const templateText = (s) => s.replace(/@\{([^{}]*)\}/g, (_m, x) => x.replace(/(\d)\*(?=[a-z(])/g, "$1"));

// A formula that was never typeset: "$\eta$" or "\mathbb{Z}/2" in what a reader sees or hears. Used on every built page by
// web/site/check.mjs. Not looked at: code and BibTeX (there TeX is meant), and the sources that ride along with a typeset
// formula (KaTeX's annotation, data-tex).

const HIDDEN = /<(script|style|pre|code|textarea|annotation)\b(?:"[^"]*"|[^">])*>[\s\S]*?<\/\1>/g;
// a tag to its real end: data-tex="a>b" holds a ">" of its own
const TAG = /<\/?[a-z](?:"[^"]*"|[^">])*>/gi;
const SPOKEN = /\s(?:title|aria-label|alt|placeholder)="([^"]*)"/g;
// a backslash before anything but a blank: also what is left of "\{" when its brace was taken away ("\q\", 2026-12-27)
const RAW = /\$[^$\n]+\$|\\(?=[^\s"'<&])/;

/** The first raw formulas of a page with the words before them, at most `max`; [] where there is none. */
export function rawFormulas(html, max = 3) {
  const shown = html.replace(HIDDEN, " ");
  const spoken = [...shown.matchAll(TAG)].flatMap(([tag]) => [...tag.matchAll(SPOKEN)].map((m) => m[1]));
  const found = [];
  for (const text of [...shown.replace(TAG, "\n").split(/\n+/), ...spoken]) {
    const m = RAW.exec(text);
    if (m) found.push(text.slice(Math.max(0, m.index - 30), m.index + 60).trim());
    if (found.length === max) break;
  }
  return found;
}

/** A formula with templates, the parameters as letters: "\\KM_{@{2*q-j}}" -> "\\KM_{2q-j}"; null where one
 *  calls a function, or is a sum or a product that would have to be written another way. */
export function templateTex(s) {
  if (/@\{[^{}]*[^a-z0-9+*{} -][^{}]*\}|@\{[^{}]*[a-z]{2}|@\{[^{}]*[a-z]\*|\/@\{[^{}]*[+-]/.test(s)) return null;
  return templateText(s);
}
