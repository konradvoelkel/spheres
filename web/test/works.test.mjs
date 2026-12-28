import { test } from "node:test";
import assert from "node:assert/strict";
import { usesText, worksUsed } from "../lib/works.mjs";

const bundle = {
  references: [
    { id: "New2020", year: 2020, authors: ["N. New"], title: "New", read: "Read as arXiv v1." },
    { id: "Old1950", year: 1950, authors: ["O. Old"], title: "Old", read: "Not read yet." },
    { id: "Lost1960", year: 1960, authors: ["L. Lost"], title: "Lost", not_seen: { wanted: "x" } },
    { id: "Letter2026", year: 2026, authors: ["L. Etter"], title: "Letter", venue: "personal communication" },
  ],
  entries: [
    { id: "a", citations: [{ ref: "Old1950", role: "original", second_hand: true }, { ref: "New2020" }] },
    { id: "b", citations: [{ ref: "New2020" }, { ref: "New2020" }] },
  ],
  errata: [
    {
      id: "e",
      correction: { ref: "Old1950" },
      sources: [{ ref: "Old1950" }],
      resolution: { by: [{ ref: "New2020" }] },
    },
  ],
};

test("a work's row counts the items that cite it, not the citations", () => {
  const rows = worksUsed({ bundle, essays: { x: "see [Old](/refs/#ref-Old1950)" }, log: "`New2020` read." });
  assert.deepEqual(
    rows.map((r) => r.id),
    ["Old1950", "Lost1960", "New2020", "Letter2026"],
  );
  const [old, lost, fresh, letter] = rows;
  assert.deepEqual(old.uses, { values: 1, corrected: 1, essays: 1 });
  assert.deepEqual([old.original, old.secondHand, old.reading, old.logged], [1, 1, "not read", false]);
  assert.deepEqual(fresh.uses, { values: 2, corrects: 1 });
  assert.equal(usesText(fresh), "2 values or tables, 1 correction it settles");
  assert.equal(fresh.logged, true);
  assert.equal(usesText(lost), "nothing yet");
  assert.equal(lost.reading, "no copy");
  assert.equal(letter.letter, true);
});
