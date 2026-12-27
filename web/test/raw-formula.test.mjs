import test from "node:test";
import assert from "node:assert/strict";
import { inline } from "../lib/md.mjs";
import { rawFormulas, templateTex, templateText } from "../lib/raw-formula.mjs";

test("a formula that was not typeset is found in the text and in what a screen reader says", () => {
  assert.deepEqual(rawFormulas("<p>the element $v_2^{32j}\\bar\\kappa$</p>"), ["the element $v_2^{32j}\\bar\\kappa$"]);
  assert.equal(rawFormulas("<p>the bound \\mathbb{Z}/2 is none</p>").length, 1);
  assert.equal(rawFormulas('<a href="/" title="$\\eta$">x</a>').length, 1);
});

test("typeset formulas, code and BibTeX are not", () => {
  // a source with ">" in data-tex, one typeset by KaTeX itself, and an identifier with a price beside it
  assert.deepEqual(rawFormulas(`<p>${inline("$j>4\\cdot3^{n-2}$ and $\\frac{a}{b}>\\text{x}$")}</p>`), []);
  assert.deepEqual(rawFormulas("<pre>title = {{$\\pi_3$}}</pre><code>\\mathbb{Z}/@{p}</code> costs $5"), []);
});

test("a family's remark is read with its parameters as letters", () => {
  assert.equal(
    templateText("onto $\\pi_{@{r-d+1},@{2*d-1}}$, the @{p}-primary part"),
    "onto $\\pi_{r-d+1,2d-1}$, the p-primary part",
  );
  assert.deepEqual(rawFormulas(inline(templateText("as $\\pi_{@{r-d}}\\mathbf{kq}$"))), []);
});

test("printed braces and thin spaces survive in plain text, and a lone backslash is noticed", async () => {
  const { metaText, plainLabel } = await import("../site/text.mjs");
  for (const f of [plainLabel, metaText]) {
    assert.equal(f("a class in $\\{q\\}$"), "a class in {q}");
    assert.equal(f("$j!\\,S(k,j)$"), "j! S(k,j)");
  }
  assert.equal(rawFormulas("<p>They write \\q\\ for it</p>").length, 1);
});

test("a family's group is a formula in its parameters, unless a parameter has to be computed", () => {
  assert.equal(templateTex("\\mathbb{Z}/2"), "\\mathbb{Z}/2");
  assert.equal(templateTex("\\mathbb{Z}/@{p}"), "\\mathbb{Z}/p");
  assert.equal(templateTex("\\KMW_{@{i-b}}\\oplus\\KM_{@{3*i-b}}/3"), "\\KMW_{i-b}\\oplus\\KM_{3i-b}/3");
  for (const s of ["\\mathbb{Z}/@{adams_m(4*s-1)}", "\\mathbb{Z}/@{n+1}", "x_{@{n*k}}", "x_{@{n%2}}"])
    assert.equal(templateTex(s), null, s);
});
