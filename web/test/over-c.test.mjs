import { test } from "node:test";
import assert from "node:assert/strict";
import { liftedGenerators } from "../lib/over-c.mjs";

// stem 47: two of the classical generators, and one at an odd prime
const stem47 = [
  { name: "\\rho_{47}", order: 32 },
  { name: "\\{e_0r\\}", order: 4 },
  { name: "\\alpha_{1,5}", order: 5 },
];
const names = (s, w, last = 40) => liftedGenerators(s, w, last, stem47).map((e) => e.name);

test("above the rows over ℂ the drawer lifts the classical generators of 2-power order, up to 2w = s + 2", () => {
  for (const w of [-5, 0, 24]) assert.deepEqual(names(47, w), ["\\rho_{47}", "\\{e_0r\\}"]);
  assert.deepEqual(names(48, 25), ["\\rho_{47}", "\\{e_0r\\}"]); // on the line
});

test("nothing above the line, and nothing in a stem that has rows of its own", () => {
  assert.deepEqual(names(47, 25), []);
  assert.deepEqual(names(40, 5), []);
});
