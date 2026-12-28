import { test } from "node:test";
import assert from "node:assert/strict";
import { runs } from "../lib/runs.mjs";

const of = (xs, same, least) => runs(xs, (x) => x, same, least);

test("runs: equal steps in one, short ones singly, nothing lost", () => {
  assert.deepEqual(of([5, 6, 7, 8, 9]), [[5, 9, 1, 5]]);
  assert.deepEqual(of([3, 7, 11, 15, 16]), [
    [3, 15, 4, 4],
    [16, 16, 0, 1],
  ]);
  assert.deepEqual(of([1, 2, 9]), [
    [1, 1, 0, 1],
    [2, 2, 0, 1],
    [9, 9, 0, 1],
  ]);
  assert.deepEqual(of([]), []);
  const xs = [1, 2, 3, 4, 6, 8, 10, 12, 13, 20, 40];
  assert.equal(
    of(xs).reduce((n, r) => n + r[3], 0),
    xs.length,
  );
  // another value ends a run
  assert.deepEqual(
    of([1, 2, 3, 4, 5, 6, 7, 8], (x) => x > 4),
    [
      [1, 4, 1, 4],
      [5, 8, 1, 4],
    ],
  );
});
