import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { extChart, extClasses, extName, inWeight, namedByTau, twoLength } from "../lib/ext.mjs";

const load = (n) => JSON.parse(readFileSync(new URL(`../../data/ext/${n}.json`, import.meta.url), "utf8"));
const classical = extClasses(load("classical-2"), load("iwx-classical-e2-2"));
const motivic = extClasses(load("motivic-c-2"), load("iwx-motivic-c-e2-2"));
const at = (cs, stem, f) => cs.filter((c) => c.stem === stem && c.f === f);

test("names as the literature writes them", () => {
  assert.equal(extName("P^2 h1"), "P²h₁");
  assert.equal(extName("τG"), "τG");
  assert.equal(extName("c1 g"), "c₁g");
});

test("a class has its published name where its degree has one class, else a product that is exactly that class", () => {
  assert.equal(at(classical, 0, 0)[0].label, "1");
  assert.equal(at(classical, 0, 2)[0].label, "h₀²");
  assert.equal(at(classical, 2, 2)[0].label, "h₁²");
  // h₀²h₂ = h₁³ classically; over ℂ it is τh₁³, so h₁³ is a class of its own
  assert.deepEqual([at(classical, 3, 3)[0].label, at(classical, 3, 3)[0].also].sort(), ["h₀²h₂", "h₁³"]);
  assert.equal(at(motivic, 3, 3).length, 1);
  assert.equal(at(motivic, 3, 3)[0].label, "h₁³");
  assert.equal(at(motivic, 4, 4)[0].kill, 1);
  assert.equal(at(classical, 14, 2)[0].label, "h₃²");
  assert.equal(at(classical, 22, 9)[0].label, "Ph₀d₀");
  assert.equal(at(classical, 9, 5)[0].label, "Ph₁");
  assert.equal(at(classical, 31, 8).length, 2);
  assert.ok(motivic.some((c) => c.label === "τg"));
  for (const c of [...classical, ...motivic]) assert.doesNotMatch(c.label ?? "", /h\d|\^|again/);
});

test("anchors are unique, and the classical table is the free part of the one over ℂ, in the same order", () => {
  for (const cs of [classical, motivic]) assert.equal(new Set(cs.map((c) => c.id)).size, cs.length);
  const free = motivic.filter((c) => c.kill === null);
  assert.deepEqual(
    free.map((c) => [c.stem, c.f]),
    classical.map((c) => [c.stem, c.f]),
  );
});

test("weights of a class, the length of a 2-primary part", () => {
  assert.deepEqual(
    [5, 4, 3].map((w) => inWeight(at(motivic, 4, 4)[0], w)),
    [false, true, false],
  );
  assert.equal(twoLength("Z/2 + (Z/4)^2 + Z/504"), 8);
  assert.equal(twoLength("0"), 0);
  assert.equal(twoLength("Z/3"), 0);
  assert.equal(twoLength("Z"), null);
  assert.equal(twoLength("Z/2 . Z/2"), null);
});

test("the chart has a circle for every class but the end of the h₀-tower, each linked to the table", () => {
  const svg = extChart(classical, 60);
  const ids = [...svg.matchAll(/href="#([^"]+)"/g)].map((m) => m[1]);
  const known = new Set(classical.map((c) => c.id));
  assert.ok(ids.every((id) => known.has(id) || id === "stem-0"));
  assert.equal(
    ids.filter((id) => !id.startsWith("c-0-") && id !== "stem-0").length,
    classical.filter((c) => c.stem > 0).length,
  );
  assert.doesNotMatch(svg, /NaN|undefined/);
});

test("a classical class without a name has that of the class over ℂ, at τ = 1", () => {
  const named = namedByTau(classical, motivic);
  assert.deepEqual(
    named
      .filter((c) => c.stem === 18 && c.f === 4)
      .map((c) => c.label)
      .sort(),
    ["f₀", "h₀²h₂h₄"],
  );
  assert.ok(named.filter((c) => !c.label).length <= 3);
  assert.ok(named.every((c) => c.over.stem === c.stem && c.over.f === c.f && !/τ/.test(c.label ?? "")));
});
