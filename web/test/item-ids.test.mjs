import test from "node:test";
import assert from "node:assert/strict";
import { linkIds } from "../lib/item-ids.mjs";

const urls = { serre_stem_2: "/f/serre_stem_2/", moss_theorem: "/r/moss_theorem/" };
const link = (html, here) => linkIds(html, (id) => urls[id], here);

test("an item's id in running text leads to the item, in code or not", () => {
  assert.equal(
    link("<p>as <code>serre_stem_2</code></p>"),
    '<p>as <code><a href="/f/serre_stem_2/">serre_stem_2</a></code></p>',
  );
  assert.equal(link("(see serre_stem_2)."), '(see <a href="/f/serre_stem_2/">serre_stem_2</a>).');
});

test("no link in a link, a summary, a code block, a heading, an attribute or a longer name", () => {
  for (const html of [
    '<a href="/x/"><code>serre_stem_2</code></a>',
    "<summary>serre_stem_2</summary>",
    "<pre>serre_stem_2</pre>",
    "<h2>serre_stem_2</h2>",
    '<p id="serre_stem_2" title="a > serre_stem_2">x</p>',
    "<code>data/serre_stem_2.json</code> serre_stem_25 other_id",
    '<code class="item-id">serre_stem_2</code>',
  ])
    assert.equal(link(html), html);
});

test("a page does not link to itself", () => {
  assert.equal(link("serre_stem_2", "/f/serre_stem_2/"), "serre_stem_2");
});
