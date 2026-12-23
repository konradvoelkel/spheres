// The drawings beside the headings of the areas (web/lib/backdrops.mjs, SPEC §13.51): what they claim to show.
import test from "node:test";
import assert from "node:assert/strict";
import { belt, DRAWINGS, extDrawing, gasket, octahedron, refsDrawing } from "../lib/backdrops.mjs";

const near = (a, b, e = 1e-9) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`);

test("every drawing: one ink, three strengths, finite numbers, small", () => {
  for (const [area, draw] of Object.entries(DRAWINGS)) {
    const svg = draw();
    assert.ok(!/NaN|Infinity|undefined/.test(svg), area);
    assert.deepEqual([...new Set(svg.match(/#[0-9a-f]{6}/g))], ["#007d7e"], area);
    assert.ok((svg.match(/<path/g) || []).length <= 3, area);
    assert.ok(svg.includes('stroke-width="2.8"'), `${area}: no heavy line`);
    assert.ok(svg.length < 150_000, `${area}: ${svg.length} bytes`);
  }
});

test("Lean: W³ − X² = 108 f⁴, and J is real on a mirror", () => {
  for (const t of [
    [0.3, 0.2],
    [-1.1, 0.7],
    [0.5, -1.9],
  ]) {
    const { w3, x2, f4 } = octahedron(t);
    const size = Math.hypot(...w3) + Math.hypot(...x2);
    for (const i of [0, 1]) near((w3[i] - x2[i] - 108 * f4[i]) / size, 0);
  }
  for (const t of [
    [0.4, 0],
    [0.4, 0.4],
    [Math.cos(1), Math.sin(1)],
  ]) {
    const { w3, f4 } = octahedron(t);
    near((w3[1] * f4[0] - w3[0] * f4[1]) / (Math.hypot(...w3) * Math.hypot(...f4)), 0);
  }
});

test("Contribute: no two circles overlap, none is there twice, all lie in the big one", () => {
  const [, ...circles] = gasket(40);
  assert.ok(circles.length > 50);
  for (const [i, [c, x, y]] of circles.entries()) {
    assert.ok(Math.hypot(x, y) + 1 / c < 1 + 1e-9);
    for (const [d, u, v] of circles.slice(i + 1)) assert.ok(Math.hypot(x - u, y - v) > 1 / c + 1 / d - 1e-9);
  }
});

test("Notes: the frame turns once at first and rests at the end, closed at every moment between", () => {
  for (const s of [0, 1, 4]) {
    near(belt(s, 0)[0], Math.cos(s));
    near(belt(s, 0)[1], Math.sin(s));
    near(belt(s, 1)[0], 1);
  }
  for (const h of [0, 0.3, 0.8, 1]) for (const i of [0, 1, 2]) near(belt(0, h)[i], belt(4 * Math.PI, h)[i]);
});

test("References: a spine for each source, the most cited one heavy; Ext: a point for each class", () => {
  const refs = Array.from({ length: 20 }, (_, i) => ({ id: `r${i}`, year: 1950 + i, uses: i === 7 ? 9 : 1 }));
  const [heavy, plain, fine] = [...refsDrawing(refs).matchAll(/ d="([^"]*)"/g)].map((m) => m[1].match(/M/g).length);
  assert.deepEqual([heavy, plain, fine], [1, 19 + 6, 3 * 20]);
  // 1, h0, h1, and a class killed by τ, which the classical chart does not have
  const rows = ["0,0,0,0,,0,0,", "0,1,0,0,,,,", "1,1,0,1,,,,", "3,4,0,3,1,,,"].map((r) => r.split(","));
  const svg = extDrawing(rows);
  assert.equal(svg.match(/<circle/g).length, 3);
  assert.equal(svg.match(/M[\d-]/g).length, 2);
});
