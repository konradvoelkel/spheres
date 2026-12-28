import { test } from "node:test";
import assert from "node:assert/strict";
import {
  fundamentalGroup,
  groupTex,
  invariantFactors,
  knownSum,
  partAt,
  sameGroup,
  sumGroups,
} from "../lib/real-forms.mjs";

test("a direct sum is written with its invariant factors", () => {
  assert.deepEqual(invariantFactors([2, 3, 4, 2]), [12, 2, 2]);
  assert.deepEqual(invariantFactors([289, 17, 4]), [1156, 17]);
  assert.equal(
    groupTex(
      sumGroups([
        [1, [2]],
        [0, [3, 4]],
      ]),
    ),
    "\\mathbb{Z}\\oplus \\mathbb{Z}/12\\oplus \\mathbb{Z}/2",
  );
  assert.equal(groupTex([2, []]), "\\mathbb{Z}^{2}");
  assert.equal(groupTex([0, [3, 4, 3, 4]]), "(\\mathbb{Z}/12)^{2}");
  assert.equal(groupTex([0, []]), "0");
  assert.ok(sameGroup([0, [12]], [0, [3, 4]]));
  assert.ok(!sameGroup([0, [4]], [0, [2, 2]]));
});

test("the part at a prime", () => {
  assert.deepEqual(partAt([1, [12, 5]], 2), [0, [4], [2]]);
  assert.deepEqual(partAt([1, [12, 5]], 3), [0, [3], [3]]);
  assert.equal(groupTex(partAt([2, [8]], 2)), "\\mathbb{Z}_{2}^{2}\\oplus \\mathbb{Z}/8");
});

test("a sum is known only where every summand is", () => {
  const a = { integral: [0, [12]] };
  assert.deepEqual(knownSum([a, a]), { integral: [0, [12, 12], []] });
  assert.deepEqual(knownSum([a, { 2: [0, [2], []] }]), { 2: [0, [4, 2], []] }); // nothing at 3, nothing integral
  assert.deepEqual(knownSum([a, {}]), {});
  assert.deepEqual(knownSum([]), { integral: [0, [], []] });
});

test("the fundamental group of K", () => {
  assert.equal(groupTex(fundamentalGroup({ quotient: 2 })), "\\mathbb{Z}/2");
  assert.equal(groupTex(fundamentalGroup({ circles: 1, quotient: 4 })), "\\mathbb{Z}");
  assert.equal(groupTex(fundamentalGroup({})), "0");
});
