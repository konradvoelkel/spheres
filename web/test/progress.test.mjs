import { test } from "node:test";
import assert from "node:assert/strict";
import { classOf, columns, numberOf, says, squares } from "../assets/progress-core.js";

// spheres S^2 and S^3 in the stems 0 to 2; the row of S^3 starts at stem 1
const two = {
  atlas: "classical_unstable",
  axes: ["k", "n"],
  rows: [
    [2, 0, "WLW"],
    [3, 1, "Wp"],
  ],
};
test("the columns of a bar count the groups of each stem", () => {
  const { first, held } = columns(two);
  assert.equal(first, 0);
  assert.deepEqual(held, [{ W: 1 }, { L: 1, W: 1 }, { W: 1, p: 1 }]);
  assert.equal(numberOf(held[1], "LWU"), 2);
  assert.equal(classOf("p"), "part");
});
test("a point of a bar or of the squares says what stands there", () => {
  assert.equal(
    says(two, "bar", 0.99, 0.5),
    "stem 2: 2 groups<br>1 wholly known, proved in the literature<br>1 partly known",
  );
  assert.equal(says(two, "squares", 0.5, 0.1), "π<sub>3</sub>(S<sup>2</sup>)<br>proved in Lean");
  assert.equal(says(two, "squares", 0.1, 0.9), "", "below S^2 in stem 0 there is nothing");
});
test("weights go upwards, and a sphere S^{p,q} is a block of its own", () => {
  const weights = {
    atlas: "c2_stable",
    axes: ["s", "w"],
    rows: [
      [0, 0, "WW"],
      [1, 1, "p"],
    ],
  };
  assert.equal(squares(weights).at.get("1,0")[0], "p");
  assert.equal(squares(weights).at.get("0,1")[0], "W");
  const four = {
    atlas: "motivic_unstable",
    axes: ["p", "q", "m", "b"],
    rows: [
      [2, 0, 0, 0, "W."],
      [3, 1, 0, 0, "p."],
    ],
  };
  const s = squares(four);
  assert.equal(s.at.size, 4);
  // S^{3,1}: one block to the right and one up; pi_{p+m+b-q,b} of it at m = b = 0
  assert.equal(s.at.get("3,0")[0], "p");
  assert.equal(
    says(four, "squares", 3.5 / s.cols, 0.5 / s.rows),
    "π<sub>2,0</sub>(S<sup>3,1</sup>)<br>partly known: only at some primes",
  );
});
