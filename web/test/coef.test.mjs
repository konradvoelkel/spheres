import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { applyCoef, asFg, coefView, groupHtml, invariantFactors, coefMark, markMatches } from "../assets/coef.js";
import { parseState, serializeState } from "../assets/grid-core.js";

const FIX = JSON.parse(readFileSync(new URL("../../tests/fixtures/coefficients.json", import.meta.url), "utf8"));

test("the shared cases agree with the Python half (tests/fixtures/coefficients.json)", () => {
  for (const c of FIX.cases) {
    const g = applyCoef(c.fg, c.coef, c.p, c.char);
    assert.deepEqual(g && asFg(g, c.coef, c.p), c.expect, JSON.stringify(c));
  }
});

test("the group functors on explicit groups", () => {
  // π^s_3 = ℤ/24: rationally 0, 2-locally ℤ/8, 3-adically ℤ/3
  assert.equal(groupHtml(applyCoef([0, [3, 8]], "Q", 2, null)), "0");
  assert.equal(groupHtml(applyCoef([0, [3, 8]], "loc", 2, null)), "ℤ/8");
  assert.equal(groupHtml(applyCoef([0, [3, 8]], "comp", 3, null)), "ℤ/3");
  assert.equal(groupHtml(applyCoef([1, [2, 2]], "loc", 2, null)), "ℤ<sub>(2)</sub> ⊕ (ℤ/2)<sup>2</sup>");
  assert.equal(groupHtml(applyCoef([2, []], "comp", 2, null)), "ℤ<sub>2</sub><sup>2</sup>");
  assert.equal(groupHtml(applyCoef([1, [3]], "Q", 2, null)), "ℚ");
  // [1/char]: characteristic 0 inverts nothing, 2 kills the 2-part, an unknown odd prime decides nothing about 3-torsion
  assert.equal(groupHtml(applyCoef([1, [3, 8]], "inv", 2, [1, null])), "ℤ ⊕ ℤ/24");
  assert.equal(groupHtml(applyCoef([1, [3, 8]], "inv", 2, [2, null])), "ℤ[1/2] ⊕ ℤ/3");
  assert.equal(groupHtml(applyCoef([1, [8]], "inv", 2, [null, 3])), "ℤ[1/p] ⊕ ℤ/8");
  assert.equal(applyCoef([0, [3]], "inv", 2, [null, 3]), null);
  assert.equal(applyCoef(null, "Q", 2, null), null); // GW(k), K^MW, `?`: nothing computed
  assert.equal(applyCoef([0, [], [2]], "comp", 2, null), null); // a 2-complete value is not integral
});

test("invariant factors", () => {
  assert.deepEqual(invariantFactors([3, 8]), [24]);
  assert.deepEqual(invariantFactors([2, 2, 3, 8]), [2, 2, 24]);
  assert.deepEqual(invariantFactors([]), []);
});

test("marks", () => {
  assert.equal(coefMark("comp", 2), "∧₂");
  assert.equal(coefMark("loc", 13), "ℤ₍₁₃₎");
  assert.ok(markMatches({ k: "completion", at: 2 }, "comp", 2));
  assert.ok(!markMatches({ k: "completion", at: 2 }, "comp", 3));
  assert.ok(!markMatches({ k: "completion", at: 2 }, "loc", 2)); // completed is not localized
  assert.ok(!markMatches({ k: "completion", at: 2, eta: true }, "comp", 2)); // completed at 2 and η is not ∧₂ (SPEC §13.29)
  assert.ok(markMatches({ k: "inversion" }, "inv", 2));
  assert.ok(!markMatches({ k: "inversion", at: [2, 3] }, "inv", 2)); // 2 and 3 inverted is not the view [1/char] (SPEC §13.41)
  assert.ok(markMatches({ k: "rationalization" }, "Q", 2)); // a rationalized value is proved for ⊗ℚ
  assert.ok(!markMatches({ k: "rationalization" }, "loc", 2));
});

const TWO = { k: "completion", at: 2, m: "∧₂" };

test("a cell in a coefficients view: proved, computed, none, and the warning", () => {
  const integral = { h: 0, pl: "Z/24", st: "proved", fg: [0, [3, 8]] };
  assert.equal(coefView(integral, "Z", 2, null), null);
  // computed by the atlas
  const c = coefView(integral, "comp", 2, null);
  assert.equal(c.kind, "computed");
  assert.equal(groupHtml(c.g), "ℤ/8");
  // proved for ∧₂ and agreeing: no warning
  const both = { ...integral, al: [{ h: 1, pl: "Z/8", st: "proved", lz: TWO, fg: [0, [8]] }] };
  const p = coefView(both, "comp", 2, null);
  assert.deepEqual([p.kind, p.x.h, p.warn], ["proved", 1, false]);
  // proved for ∧₂ and disagreeing: the warning
  const bad = { ...integral, al: [{ h: 1, pl: "Z/4", st: "proved", lz: TWO, fg: [0, [4]] }] };
  assert.equal(coefView(bad, "comp", 2, null).warn, true);
  // the 2-complete value says nothing at 3: computed there
  assert.equal(coefView(both, "comp", 3, null).kind, "computed");
  // a symbolic value: the integral value, with the reason
  const gw = { h: 2, pl: "GW(k)", st: "proved" };
  const n = coefView(gw, "Q", 2, null);
  assert.deepEqual([n.kind, n.x.h], ["none", 2]);
  assert.match(n.why, /not a finitely generated group given explicitly/);
  // only a localized value, of another kind: nothing integral to compute from
  const only = { h: 3, pl: "Z/8", st: "proved", lz: TWO, fg: [0, [8]] };
  const none = coefView(only, "Q", 2, null);
  assert.deepEqual([none.kind, none.x], ["none", null]); // not shown as if it were the integral value
  assert.match(none.why, /no integral value/);
  assert.equal(coefView(only, "comp", 2, null).kind, "proved");
  // a 2-complete ℤ₂ against the integral ℤ
  const z = { h: 0, pl: "Z", st: "proved", fg: [1, []], al: [{ h: 1, lz: TWO, fg: [0, [], [2]] }] };
  assert.equal(coefView(z, "comp", 2, null).warn, false);
});

const D = {
  bases: ["C", "F_q", "perfect_field"],
  levels: ["sections"],
  modes: { mw: ["m", "w"] },
  techniques: [],
  primes: [2, 3, 5, 7, 11],
  chars: { C: [1, null], F_q: [null, 3], perfect_field: null },
};

test("the coefficients view lives in the address bar", () => {
  const st = parseState("?coef=comp&p=3", D);
  assert.deepEqual([st.coef, st.p], ["comp", 3]);
  assert.equal(serializeState(st, D), "?coef=comp&p=3");
  assert.equal(serializeState(parseState("?coef=Q&p=3", D), D), "?coef=Q"); // p only where it matters
  assert.deepEqual([parseState("?coef=evil&p=4", D).coef, parseState("?coef=evil&p=4", D).p], ["Z", 2]);
  assert.equal(parseState("?coef=inv", D).coef, "inv");
  assert.equal(parseState("?coef=inv", { ...D, chars: { integral: null } }).coef, "Z"); // no base fixes a characteristic
  assert.equal(serializeState(parseState("", D), D), "");
});

test("a rationalized value is proved in the ℚ view, with ⚠ when the computed value differs", () => {
  const RAT = { k: "rationalization", m: "ℚ" };
  const integral = { h: 0, pl: "Z + Z/2", st: "proved", fg: [1, [2]] };
  const ok = coefView({ ...integral, al: [{ h: 1, pl: "Q", st: "proved", lz: RAT, fg: [1, []] }] }, "Q", 2, null);
  assert.deepEqual([ok.kind, ok.x.h, ok.warn], ["proved", 1, false]);
  const bad = coefView({ ...integral, al: [{ h: 1, pl: "Q + Q", st: "proved", lz: RAT, fg: [2, []] }] }, "Q", 2, null);
  assert.deepEqual([bad.kind, bad.warn], ["proved", true]);
});
