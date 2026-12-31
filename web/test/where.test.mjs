import assert from "node:assert/strict";
import { test } from "node:test";
import { shortWhere } from "../lib/where.mjs";

test("a long run of alternatives becomes a set", () => {
  assert.equal(
    shortWhere("n >= 91 and (n % 192 == 1 or n % 192 == 2 or n % 192 == 6 or n % 192 == 8)"),
    "n >= 91 and (n % 192 in {1, 2, 6, 8})",
  );
  assert.equal(shortWhere("k == 10 or k == 13 or k == 30 or k == -7"), "k in {10, 13, 30, -7}");
});

test("everything else stays as it is", () => {
  for (const w of [
    "k == 1 or k == 2 or k == 3",
    "k % 8 == 1 or k % 8 == 2 or k == 8 or k == 13",
    "n >= 3 and k <= 2*n",
    "2*k == 1 or k == 2 or m == 3 or m == 4",
    "k == 1 or k == 2 or k == 3 or k == 4 and n == 2",
  ])
    assert.equal(shortWhere(w), w);
});
