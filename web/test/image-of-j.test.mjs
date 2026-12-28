import test from "node:test";
import assert from "node:assert/strict";
import { exponentInJ, factorsOfJ, orderOfJ } from "../lib/image-of-j.mjs";

test("the orders of the image of J are those of the table (Ravenel 2003, Theorem 1.1.13; Hatcher, VBKT, p. 107)", () => {
  assert.deepEqual([1, 2, 3, 4, 5, 6].map(orderOfJ), [24, 240, 504, 480, 264, 65520]);
});

test("a_n is twice the denominator of B_2n / 2n", () => {
  // B_2 … B_20 as [numerator, denominator]
  const B = [
    [1, 6],
    [-1, 30],
    [1, 42],
    [-1, 30],
    [5, 66],
    [-691, 2730],
    [7, 6],
    [-3617, 510],
    [43867, 798],
    [-174611, 330],
  ];
  const gcd = (a, b) => (b ? gcd(b, a % b) : Math.abs(a));
  B.forEach(([p, q], i) => {
    const n = i + 1;
    assert.equal(orderOfJ(n), 2 * ((q * 2 * n) / gcd(p, q * 2 * n)), `n = ${n}`);
  });
});

test("the factors: 264 = 8 · 3 · 11, and 27 in stem 35", () => {
  assert.deepEqual(factorsOfJ(5), [
    [2, 3],
    [3, 1],
    [11, 1],
  ]);
  assert.equal(exponentInJ(3, 9), 3);
  assert.equal(exponentInJ(5, 3), 0);
});
