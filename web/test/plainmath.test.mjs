import { test } from "node:test";
import assert from "node:assert/strict";
import katex from "katex";
import { readFileSync } from "node:fs";
import { plainTex, compareShape } from "../lib/plainmath.mjs";
import { htmlText } from "../assets/grid-core.js";
import { tex, allowBreaks, unNot } from "../lib/md.mjs";

const M = JSON.parse(readFileSync(new URL("../katex-macros.json", import.meta.url), "utf8"));
const k = (s) => katex.renderToString(s, { output: "htmlAndMathml", strict: "error", macros: { ...M } });

test("plainmath: group values and indices as KaTeX reads them", () => {
  for (const s of [
    "\\mathbb{Z}/2\\oplus\\mathbb{Z}/24",
    "(\\mathbb{Z}/2)^{3}\\oplus\\mathbb{Z}/4",
    "\\pi^{C_2}_{2+5\\sigma}(S^{3+2\\sigma})",
    "\\pi_{9,5}(S^{5,5})",
    "\\pi_{4,5}(\\mathbb{1})",
    "\\KMW_2",
    "\\Gm",
    "\\mathbf{K}^{\\mathrm{MW}}_1",
    "K^{(1)}_{22}\\otimes\\mathbb{Q}",
    "a\\leq2p-2",
    "\\pi^s_{2}\\mathbin{.}?",
    "\\operatorname{holim}X/(p^n,\\eta^n)",
    "-\\otimes\\mathbb{Z}_\\ell",
    "\\mathbb{A}^n\\smallsetminus0",
    "F^\\times",
    "0",
    "\\mathbb{Z}_{(13)}",
    "\\Sigma^\\infty",
    "i\\ge3",
    "x\\neq 0",
    "\\operatorname{char}k\\ne2",
    "f'",
    "\\nu_6'\\sigma",
    "\\alpha_{18}''",
    "\\hat{x}",
    "\\bar\\nu_6",
    "\\bar{\\varepsilon}_3'",
    "\\equiv0\\pmod4",
    "n\\equiv2\\pmod{12}",
    "k\\equiv43\\bmod{44}",
    "3\\nmid n",
  ]) {
    const p = plainTex(s, M);
    assert.ok(p, `plain: ${s}`);
    assert.equal(p.shape, compareShape(k(s)), s);
    assert.match(p.html, /^<span class="katex ktx">/);
    assert.doesNotMatch(p.html, /katex-html|<math/);
  }
});

test("plainmath: what it does not read is left to KaTeX", () => {
  for (const s of [
    "\\frac{1}{2}",
    "a\\colon b",
    "f'^2",
    "\\hat{xy}",
    "\\text{if } n",
    "\\mathcal{O}",
    "x\\mapsto y",
    "\\left(x\\right)",
    "\\mathbb{Z",
    "a}",
    "",
  ])
    assert.equal(plainTex(s, M), null, s);
});

test("plainmath: extracted text reads as TeX (hidden _ and ^, braces around longer scripts), ≠ as one character", () => {
  const text = (s) => htmlText(plainTex(s, M).html);
  assert.equal(text("\\pi^s_{61}=0"), "π^s_{61}=0");
  assert.equal(text("\\pi_{3}(S^2)"), "π_3(S^2)");
  assert.equal(text("\\operatorname{char}k\\neq2"), "chark≠2");
  assert.match(plainTex("\\pi_{3}", M).html, /<u>_<\/u>/);
});

test("md.tex: a negated relation KaTeX draws is one character, no private-use glyph", () => {
  for (const [s, c] of [
    ["i\\not\\equiv1\\pmod 8", "≢"],
    ["\\overline{\\kappa}^4\\neq0", "≠"],
  ]) {
    const h = tex(s);
    assert.doesNotMatch(h, /\uE020/, s);
    assert.match(h, new RegExp(`<span class="mrel">${c}</span>`), s);
  }
  assert.equal(unNot("x"), "x");
});

test("plainmath: a reading that differs from KaTeX's is noticed", () => {
  assert.notEqual(plainTex("\\pi_{a}^{b}", M).shape, compareShape(k("\\pi_{b}^{a}")));
  assert.notEqual(plainTex("x", M).shape, compareShape(k("\\mathrm{x}")));
  assert.notEqual(plainTex("\\mathbb{Z}", M).shape, compareShape(k("Z")));
});

test("plainmath: spacing as TeX's (binary operators, relations, a leading minus, scripts)", () => {
  const sp = (s) => (plainTex(s, M).html.match(/class="s\d"/g) || []).join(" ");
  assert.equal(sp("a+b"), 'class="s2" class="s2"');
  assert.equal(sp("a=b"), 'class="s3" class="s3"');
  assert.equal(sp("-a"), ""); // a minus with nothing on its left is not a binary operator
  assert.equal(sp("x^{a+b}"), ""); // no medium spaces in a script
  assert.equal(sp("(a,b)"), 'class="s1"'); // a thin space after the comma
});

test("plainmath: the italic correction is KaTeX's own", () => {
  const html = plainTex("F^\\times", M).html;
  const want = /class="mord mathnormal" style="margin-right:([0-9.]+)em/.exec(k("F"))[1];
  assert.match(html, new RegExp(`margin-right:${want}em`));
  assert.match(plainTex("\\pi_{2}", M).html, /<sub style="margin-left:-0\.\d+em">/);
});

test("md.tex: simple inline formulas are plain HTML, display formulas and the rest KaTeX", () => {
  assert.match(tex("\\mathbb{Z}/2"), /^<span class="katex ktx" data-tex="\\mathbb\{Z\}\/2">/);
  assert.match(tex("\\mathbb{Z}/2", true), /katex-display/);
  assert.match(tex("\\frac{1}{2}"), /katex-mathml/);
});

test("line breaks on a phone: after a top-level relation, operator or comma, and after a spaced comma in a KaTeX list", () => {
  const segs = (s) => (plainTex(s, M).html.match(/<span class="kb">/g) || []).length;
  assert.equal(segs("\\mathbb{Z}/2\\oplus\\mathbb{Z}/24"), 2);
  assert.equal(segs("\\pi_{n+3}(S^n)\\cong\\mathbb{Z}/24"), 2); // not inside the index n+3
  assert.equal(segs("\\mathbb{Z}/2"), 0);
  assert.equal(segs("x=-1"), 2); // the minus is unary: no break between it and 1
  assert.equal(segs("m\\in\\{26,48,72\\}"), 4); // after the relation and after each comma
  assert.equal(allowBreaks("x\\in\\{a,\\,b,\\ c\\}"), "x\\in\\{a,\\allowbreak\\,b,\\allowbreak\\ c\\}");
  assert.equal(allowBreaks("f(a,b)+x_{1,\\,2}"), "f(a,b)+x_{1,\\,2}");
});
