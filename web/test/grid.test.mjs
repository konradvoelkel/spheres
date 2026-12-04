import { test } from "node:test";
import assert from "node:assert/strict";
import { parseState, serializeState, variantFor, layout, techClass, visible, counts, STATUSES } from "../assets/grid-core.js";

const bases = ["perfect_field", "C"];
const techs = ["a1_hurewicz", "contractions"];

test("state round-trips and rejects junk", () => {
  const st = parseState("?base=C&level=sections&tech=contractions,evil&status=proved&axes=top&hl=dim", bases, techs);
  assert.equal(st.base, "C");
  assert.deepEqual([...st.techs], ["contractions"]);
  assert.deepEqual([...st.statuses], ["proved"]);
  assert.equal(serializeState(st), "?base=C&level=sections&axes=top&hl=dim&status=proved&tech=contractions");
  const d = parseState("?base=<script>&level=x", bases, techs);
  assert.equal(d.base, "perfect_field");
  assert.equal(serializeState(d), "");
  assert.equal(d.statuses.size, STATUSES.length);
});

const cell = (m, t, v) => ({ m, t, k: m + t, v });

test("sections fall back to the sheaf value, flagged", () => {
  const c = cell(1, -2, { "sheaf|C": { h: 0, st: "proved", vf: "citation_checked" } });
  const st = parseState("?base=C&level=sections", bases, techs);
  assert.equal(variantFor(c, st).fallback, true);
  assert.equal(variantFor(c, parseState("?base=perfect_field", bases, techs)), null);
});

test("layout: topological axes shift by t", () => {
  const cs = [cell(0, 0, {}), cell(0, 2, {}), cell(-1, 1, {})];
  const mw = layout(cs, "mw", [-1, 3], [-2, 3]);
  assert.deepEqual(mw.xs, [-1, 0, 1, 2, 3]);
  assert.equal(mw.ys[0], 3);
  const top = layout(cs, "top", [-1, 3], [-2, 3]);
  assert.deepEqual(top.xs, [0, 2]);
  assert.ok(top.at.get("2,2"));
});

test("technique highlighting modes", () => {
  const v = { tp: ["a1_hurewicz"], tc: ["contractions"], st: "proved", vf: "citation_checked" };
  const sel = (hl, t) => ({ ...parseState(`?hl=${hl}&tech=${t}`, bases, techs) });
  assert.equal(techClass(v, sel("primary", "contractions")), "");
  assert.equal(techClass(v, sel("contrib", "contractions")), "hl");
  assert.equal(techClass({ ...v, tp: [] , tc: [] }, sel("dim", "contractions")), "dim");
  assert.equal(techClass(v, parseState("", bases, techs)), "");
});

test("visibility and counters", () => {
  const v1 = { tp: ["a1_hurewicz"], tc: [], st: "proved", vf: "unverified" };
  const v2 = { tp: [], tc: ["contractions"], st: "conjecture", vf: "citation_checked" };
  const cells = [cell(0, 0, { "sheaf|perfect_field": v1 }), cell(1, 0, { "sheaf|perfect_field": v2 })];
  const st = parseState("?tech=a1_hurewicz", bases, techs);
  assert.deepEqual(counts(cells, { x: { tp: ["a1_hurewicz"], tc: [] }, y: { tp: [], tc: [] } }, st),
    { shown: 2, hit: 1, itemHit: 1, items: 2 });
  assert.equal(visible(v1, parseState("?verif=checked", bases, techs)), false);
  assert.equal(visible(v2, parseState("?status=proved", bases, techs)), false);
});
