// A locator (web/lib/md.mjs, locatorHtml): its $...$ is typeset, the rest stays as written.
import assert from "node:assert/strict";
import { test } from "node:test";
import { locatorHtml } from "../lib/md.mjs";

test("the math of a locator is typeset, no $ is left", () => {
  const html = locatorHtml("Table 3, row $k=43$ (p. 12)", "test");
  assert.ok(html.startsWith("Table 3, row <") && html.endsWith(" (p. 12)"));
  assert.ok(!html.includes("$"));
});

test("outside $...$ a locator is plain text, not Markdown", () => {
  assert.equal(locatorHtml("S0_AdamsE2_ss.csv, π_*(S^n) & π_*", "test"), "S0_AdamsE2_ss.csv, π_*(S^n) &amp; π_*");
});
