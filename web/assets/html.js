// The one place where a string becomes markup in the browser (Trusted Types, SPEC §12.3). The server's header
// `require-trusted-types-for 'script'; trusted-types spheres` lets no other code write HTML: an `innerHTML` elsewhere throws.
// The policy changes nothing, so the callers answer for what they pass. It is safe because it is one of these:
//   - a formula, text or card typeset by our own build, from a data module under /assets/data/ (D.html, D.texts, cards);
//   - a group or a sentence that our own code writes from numbers and fixed words (coef.js groupHtml, progress-core.js says);
//   - such pieces joined with plain text that went through esc() (dom.js).
// Never what a reader typed, a part of the address, or an answer of /api/: those go through el() (dom.js), as text.
// web/test/trusted-types.test.mjs fails when another file writes HTML.
const policy = globalThis.trustedTypes?.createPolicy("spheres", { createHTML: (html) => html });

/** Replaces the content of `node` by HTML of our own. */
export function setHtml(node, html) {
  node.innerHTML = policy ? policy.createHTML(html) : html;
}
