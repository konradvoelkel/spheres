// The signs, rails and board of the atlases (web/lib/signs.mjs, SPEC §13.30).
import test from "node:test";
import assert from "node:assert/strict";
import { board, familyOf, frame, isSphereAtlas, kindOf, sign, signBars, sprite } from "../lib/signs.mjs";

const IDS = [
  "classical_unstable",
  "classical_stable",
  "motivic_unstable",
  "motivic_stable",
  "eta_periodic",
  "c2_unstable",
  "c2_stable",
  "etale",
];
const count = (s, re) => (s.match(re) || []).length;

test("the theory is the number of bars, the kind their shape", () => {
  assert.deepEqual(
    IDS.map((id) => count(signBars(id), /<g /g)),
    [1, 1, 3, 3, 3, 2, 2, 1],
  );
  assert.deepEqual(IDS.map(kindOf), ["unstable", "stable", "unstable", "stable", "eta", "unstable", "stable", "dots"]);
  assert.equal(familyOf("eta_periodic"), "motivic");
  assert.equal(count(signBars("classical_stable"), /<rect/g), 1);
  assert.equal(count(signBars("classical_unstable"), /<rect/g), 3);
  assert.equal(count(signBars("etale"), /<circle/g), 4);
});

test("the signs differ without their colours", () => {
  const shapes = IDS.map((id) => signBars(id, () => "#000"));
  assert.equal(new Set(shapes).size, IDS.length);
});

test("the groups with an involution: rings in the bars of C₂", () => {
  for (const id of ["c2_su", "c2_spin", "c2_sp", "c2_exceptional"]) {
    assert.equal(kindOf(id), "group");
    assert.equal(familyOf(id), "c2");
    assert.equal(count(signBars(id), /<g /g), 2);
  }
});

test("the split groups: rings in the three motivic bars", () => {
  for (const id of ["motivic_sl", "motivic_sp", "motivic_spin", "motivic_exceptional"]) {
    assert.equal(kindOf(id), "group");
    assert.equal(familyOf(id), "motivic");
    assert.equal(count(signBars(id), /<g /g), 3);
    assert.equal(count(signBars(id), /<path/g), 9);
  }
  assert.equal(kindOf("motivic_unstable"), "unstable");
});

test("the spectra: the sign of the stable spheres, and not counted among the atlases of spheres", () => {
  assert.equal(signBars("classical_spectra"), signBars("classical_stable"));
  assert.ok(IDS.every(isSphereAtlas));
  for (const id of ["classical_spectra", "classical_su", "motivic_sl"]) assert.ok(!isSphereAtlas(id));
});

test("a page gets each drawing it uses once, and none it does not use", () => {
  assert.equal(sprite("<p>no atlas here</p>"), "");
  const s = sprite(sign("etale") + sign("c2_stable") + sign("etale"));
  assert.equal(count(s, /<symbol/g), 2);
  assert.match(s, /id="sg-etale"/);
});

test("the board: rows as they look, arrows only for recorded maps between neighbours", () => {
  const maps = [
    { from: "motivic_unstable", to: "c2_unstable", label: "C₂-realization" },
    { from: "motivic_unstable", to: "classical_unstable", label: "Complex realization" },
    { from: "c2_unstable", to: "classical_unstable", label: "Fixed points" },
    { from: "c2_unstable", to: "classical_unstable", label: "Underlying" },
    { from: "motivic_stable", to: "eta_periodic", label: "Inverting η" },
    { from: "motivic_unstable", to: "motivic_stable", label: "Stabilization" },
  ];
  const html = board(IDS, (id, at) => `<a data-atlas="${id}" style="${at}"></a>`, maps);
  assert.deepEqual(
    [...html.matchAll(/data-atlas="(\w+)"/g)].map((m) => m[1]),
    [
      "motivic_unstable",
      "c2_unstable",
      "classical_unstable",
      "etale",
      "eta_periodic",
      "motivic_stable",
      "c2_stable",
      "classical_stable",
    ],
  );
  assert.equal(count(html, /class="ar /g), 4);
  assert.match(html, /fixed points, underlying/);
  assert.doesNotMatch(html, /omplex realization/);
  assert.match(html, /←/);
  // an atlas that has no place yet still gets its button
  assert.match(
    board([...IDS, "new_atlas"], (id) => `<a data-atlas="${id}"></a>`, []),
    /data-atlas="new_atlas"/,
  );
});

test("the plate keeps a small η: its capital reads as H", () => {
  assert.match(frame("classical_spectra", "ko, ku, tmf · classical", ""), /<span>ko, ku, tmf<\/span> · classical/);
  assert.match(frame("eta_periodic", "Motivic · η inverted", "<h1>x</h1>"), /Motivic · <span>η<\/span> inverted/);
});
