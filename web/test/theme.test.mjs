import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const css = readFileSync(new URL("../assets/style.css", import.meta.url), "utf8");

test("dark by the system and dark by the header's button are the same colours", () => {
  const block = (sel) => css.slice(css.indexOf(`${sel} {\n`) + sel.length + 3).split("\n  }\n")[0];
  const bySystem = block(':root:not([data-theme="light"])');
  const byChoice = block(':root[data-theme="dark"]');
  assert.match(bySystem, /--brand: #/);
  assert.equal(bySystem, byChoice);
});

test("no colour depends on the system's scheme outside the variables, or the button would miss it", () => {
  assert.equal(css.split("@media (prefers-color-scheme").length - 1, 1);
});
