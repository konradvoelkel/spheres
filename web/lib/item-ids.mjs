// Ids of the atlas's items in running text ("agrees with `serre_stem_2`") lead to the item (TODO.md, "Working notes in
// public text"). Pure; web/site/frame.mjs calls it for every page.

// Not inside these: a link in a link is no HTML, one in a <summary> or a button does not open it, code blocks are for copying.
const CLOSED = new Set([
  "a",
  "summary",
  "button",
  "pre",
  "script",
  "style",
  "textarea",
  "annotation",
  "h1",
  "h2",
  "h3",
  "svg",
]);
const TOKEN = /<(\/?)([a-z][a-z0-9]*)\b((?:"[^"]*"|[^">])*)>|(?<![\w/.-])[a-z][a-z0-9]*(?:_[a-z0-9]+)+(?![\w/-])/gi;

/** `html` with each id that urlOf knows linked; `here`: the page's own path, which its text does not link to. */
export function linkIds(html, urlOf, here = "") {
  let closed = 0;
  let own = false; // in the <code class="item-id"> that names the page's or the row's own item
  return html.replace(TOKEN, (m, end, tag, attrs) => {
    if (tag) {
      const t = tag.toLowerCase();
      if (CLOSED.has(t)) closed += end ? -1 : 1;
      if (t === "code") own = !end && /\bitem-id\b/.test(attrs);
      return m;
    }
    const url = closed || own ? null : urlOf(m);
    return url && url !== here ? `<a href="${url}">${m}</a>` : m;
  });
}
