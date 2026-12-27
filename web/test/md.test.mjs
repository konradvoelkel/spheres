import { test } from "node:test";
import assert from "node:assert/strict";
import { inline, blocks, esc, tex } from "../lib/md.mjs";

test("escapes html outside math", () => {
  assert.equal(inline("<b>x</b>"), "&lt;b&gt;x&lt;/b&gt;");
  assert.equal(esc(`"'&`), "&quot;&#39;&amp;");
});

test("math is rendered and stars inside math are not emphasis", () => {
  const h = inline("a $x*y*z$ b *c*");
  assert.match(h, /katex/);
  assert.match(h, /<em>c<\/em>/);
  assert.equal((h.match(/<em>/g) || []).length, 1);
});

test("macros expand", () => {
  assert.match(tex("\\KMW_2"), /MW/);
});

test("strict KaTeX fails the build on unknown commands", () => {
  assert.throws(() => tex("\\nosuchmacro", false, "test"), /KaTeX failed in test/);
});

test("links only for safe schemes", () => {
  assert.match(inline("[a](https://x.org)"), /<a href="https:\/\/x.org">a<\/a>/);
  // two slashes lead to another site, though the address looks like one of ours; a script is no address
  for (const u of ["//x.org", "javascript:alert`1`", "data:text/html,x"])
    assert.doesNotMatch(inline(`[a](${u})`), /<a /, u);
  assert.doesNotMatch(inline("[a](javascript:alert(1))"), /<a /);
});

test("a formula or code inside a link, bold or emphasis does not break it", () => {
  const link = inline("the [$C_2$-equivariant stems](/c2-stable/) go");
  assert.match(link, /^the <a href="\/c2-stable\/"><span class="katex[\s\S]*-equivariant stems<\/a> go$/);
  assert.match(inline("**all $x*y$ of `a*b`**"), /^<strong>all <span class="katex[\s\S]*<code>a\*b<\/code><\/strong>$/);
  assert.equal(inline("`[a](/b/)`"), "<code>[a](/b/)</code>");
});

test("blocks: headings, lists, tables, placeholders", () => {
  const h = blocks("# T\n\n- a\n- b\n\n| x | y |\n|---|---|\n| 1 | 2 |\n\n{{n}} items", "t", { n: 3 });
  assert.match(h, /<h1 id="t">T<\/h1>/);
  assert.match(h, /<li>a<\/li><li>b<\/li>/);
  assert.match(h, /<td>2<\/td>/);
  assert.match(h, /<p>3 items<\/p>/);
  assert.throws(() => blocks("{{missing}}", "t"), /unfilled placeholder/);
});

test("html variables are inserted after rendering, text variables are escaped", () => {
  const h = blocks("Name{{addr}}\n\nMail: {{mail}}", "t", { addr: { html: "<br>Street 1" }, mail: "a <b>" });
  assert.match(h, /<p>Name<br>Street 1<\/p>/);
  assert.match(h, /Mail: a &lt;b&gt;/);
});

test("an html variable alone in its paragraph stands as a block, not inside <p>", () => {
  const h = blocks("Before.\n\n{{box}}\n\nAfter.", "t", { box: { html: "<pre>x</pre>" } });
  assert.match(h, /<p>Before\.<\/p>\n<pre>x<\/pre>\n<p>After\.<\/p>/);
});
