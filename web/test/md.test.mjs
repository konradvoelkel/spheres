import { test } from "node:test";
import assert from "node:assert/strict";
import { allowBreaks, blocks, esc, inline, tex, texStats } from "../lib/md.mjs";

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

test("a long list may break after its commas, never inside braces", () => {
  assert.equal(allowBreaks("a,\\,b,\\;c"), "a,\\allowbreak\\,b,\\allowbreak\\;c");
  assert.equal(allowBreaks("\\pi_{a,\\,b},\\,c"), "\\pi_{a,\\,b},\\allowbreak\\,c");
  // a brace that is drawn opens nothing, and a comma without a space after it stays with what follows
  assert.equal(allowBreaks("\\{a,\\,b,c\\}"), "\\{a,\\allowbreak\\,b,c\\}");
  const set = tex("\\{\\eta^3,\\,\\widetilde{x},\\,\\sqrt{2}\\}");
  assert.ok(!set.includes("\\allowbreak"), "a copied formula pastes as it was written");
  assert.equal((set.match(/class="katex-base"/g) || []).length, 3);
});

test("a formula between two $$ stands on its own line, one between two $ in the text", () => {
  assert.match(inline("see $$x^2$$ here"), /^see <span class="katex-display">[\s\S]*<\/span> here$/);
  assert.doesNotMatch(inline("see $x^2$ here"), /katex-display/);
  assert.match(tex("a,\\,b", true), /katex-display/);
});

test("a formula that is not closed fails with its place", () => {
  assert.throws(() => inline("a $x b", "note 7"), /unclosed \$ in note 7/);
  assert.throws(() => inline("a $$x b", "note 7"), /unclosed \$\$ in note 7/);
  assert.equal(inline("5` and *"), "5` and *");
});

test("a simple formula is plain HTML that carries its source; the same formula is set once", () => {
  const { plain, katex } = texStats();
  const html = tex("\\pi_{41}<9");
  assert.match(html, /^<span class="katex ktx" data-tex="\\pi_\{41\}&lt;9">/);
  assert.equal(texStats().plain, plain + 1);
  assert.equal(tex("\\pi_{41}<9"), html);
  assert.equal(texStats().plain, plain + 1);
  tex("\\sqrt{41}");
  assert.equal(texStats().katex, katex + 1);
});

test("a negated relation is one character in the text of the page", () => {
  for (const [src, sign, bare] of [
    ["\\sqrt{x}\\neq0", "≠", "="],
    ["\\sqrt{x}\\not\\equiv0", "≢", "≡"],
  ]) {
    const html = tex(src).replace(/<span class="katex-mathml">[\s\S]*?<\/math><\/span>/, "");
    assert.ok(html.includes(sign), src);
    assert.ok(!html.includes("\uE020") && !html.includes(`>${bare}<`), src);
  }
});
