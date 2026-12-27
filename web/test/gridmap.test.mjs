import { test } from "node:test";
import assert from "node:assert/strict";
import { clampPan, FAR, fitZoom, markZoom, zoomAbout, rulerStep, MAX_Z } from "../assets/gridmap.js";

test("a world larger than the view cannot be pulled away from its edges; a smaller one sits at the top left", () => {
  assert.equal(clampPan(50, 800, 2000, 1), 0); // not past the left edge
  assert.equal(clampPan(-5000, 800, 2000, 1), -1200); // not past the right edge
  assert.equal(clampPan(-300, 800, 2000, 1), -300);
  assert.equal(clampPan(-300, 800, 2000, 0.2), 0); // 400 px wide in an 800 px view
});

test("the whole grid fits, never enlarged", () => {
  assert.equal(fitZoom(800, 600, 4000, 1000), 0.2);
  assert.equal(fitZoom(800, 600, 400, 300), 1);
});

test("zooming keeps the point under the pointer in place, within the limits", () => {
  const v = { z: 1, tx: -100, ty: -50 };
  const n = zoomAbout(v, 2, 200, 100, 0.1);
  assert.equal(n.z, 2);
  // the world point under (200, 100) before and after
  assert.equal((200 - v.tx) / v.z, (200 - n.tx) / n.z);
  assert.equal((100 - v.ty) / v.z, (100 - n.ty) / n.z);
  assert.equal(zoomAbout(v, 100, 0, 0, 0.1).z, MAX_Z);
  assert.equal(zoomAbout(v, 0.001, 0, 0, 0.1).z, 0.1);
});

test("ruler labels thin out when zoomed out", () => {
  assert.equal(rulerStep(70, 1, 26), 1);
  assert.equal(rulerStep(70, 0.2, 26), 2);
  assert.equal(rulerStep(70, 0.1, 26), 4);
});

test("zoomed out, the world starts below and right of rulers that reach over it", () => {
  assert.equal(clampPan(0, 800, 2000, 0.1, 20), 20); // 200 px wide: placed after the ruler
  assert.equal(clampPan(100, 800, 2000, 1, 0), 0);
});

test("the zoom the marks are drawn for has few values: each new one costs a style of the whole grid", () => {
  const values = new Set();
  for (let z = FAR; z > 0.05; z *= 0.97) {
    values.add(markZoom(z));
    // a stripe stays between 0.7 and 1.5 of its size
    assert.ok(z / markZoom(z) > 0.7 && z / markZoom(z) < 1.5);
  }
  assert.ok(values.size <= 5, String(values.size));
});
