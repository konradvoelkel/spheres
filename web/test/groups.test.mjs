import { test } from "node:test";
import assert from "node:assert/strict";
import {
  cellValues,
  thinPage,
  knownKind,
  fitList,
  supNum,
  subNum,
  ordinal,
  sphereWords,
  locKey,
  primePowers,
  combinedBound,
  absorbed,
  asciiTex,
  shortTitle,
} from "../lib/groups.mjs";

const two = { kind: "completion", at: 2 };
const three = { kind: "completion", at: 3 };
const rat = { kind: "rationalization" };
/** A bundle cell: cands [origin, status, localization], and the views per base as [shown, ...others] (cand indices). */
function cell(cands, views) {
  const vals = (cs) =>
    cs.map((c) => ({
      c,
      latex: cands[c][3] ?? "0",
      plain: cands[c][4] ?? "0",
      status: cands[c][1],
      verification: "citation_checked",
    }));
  return {
    cands: cands.map(([origin, status, localization]) => ({ origin, origin_id: `${origin}_id`, status, localization })),
    view: {
      sections: Object.fromEntries(
        Object.entries(views).map(([b, cs]) => {
          const [s, ...o] = vals(cs);
          return [b, { ...s, ...(o.length ? { others: o } : {}) }];
        }),
      ),
    },
  };
}

test("digits, ordinals and the sphere's name", () => {
  assert.equal(supNum(10), "¹⁰");
  assert.equal(subNum(17), "₁₇");
  assert.equal(supNum(-1), "⁻¹");
  assert.deepEqual([0, 1, 2, 3, 4, 11, 12, 13, 17, 21, 22, 23, 101, 111, 127].map(ordinal), [
    "0th",
    "1st",
    "2nd",
    "3rd",
    "4th",
    "11th",
    "12th",
    "13th",
    "17th",
    "21st",
    "22nd",
    "23rd",
    "101st",
    "111th",
    "127th",
  ]);
  assert.equal(sphereWords(1), "the circle");
  assert.equal(sphereWords(10), "the 10-sphere");
  assert.deepEqual([null, two, rat, { kind: "inversion" }].map(locKey), ["Z", "completion:2", "Q", "inversion:"]);
});

test("a proved integral value stands alone", () => {
  const c = cell(
    [
      ["table", "proved", null, "\\mathbb{Z}/240", "Z/240"],
      ["family", "proved", rat],
      ["table", "proved", two, "\\mathbb{Z}/16", "Z/16"],
    ],
    { integral: [0, 1], two_primary: [2] },
  );
  const vs = cellValues(c, ["integral", "two_primary"], { two_primary: two });
  assert.deepEqual(
    vs.map((v) => v.key),
    ["Z"],
  );
  assert.equal(vs[0].x.plain, "Z/240");
  assert.equal(knownKind(vs), "integral");
  assert.equal(thinPage([vs]), false);
});

test("without an integral value: the primes in order, then the rational value", () => {
  // the 2-primary base's value carries the base's localization when the candidate names none
  const c = cell(
    [
      ["family", "proved", rat],
      ["table", "proved", three, "\\mathbb{Z}/3", "Z/3"],
      ["table", "proved", null, "\\mathbb{Z}/8", "Z/8"],
    ],
    { integral: [0, 1], two_primary: [2] },
  );
  const vs = cellValues(c, ["integral", "two_primary"], { two_primary: two });
  assert.deepEqual(
    vs.map((v) => v.key),
    ["completion:2", "completion:3", "Q"],
  );
  assert.equal(vs[0].base, "two_primary");
  assert.equal(knownKind(vs), "local");
});

test("an open integral value keeps what is known at the primes and rationally; the first value of a class wins", () => {
  const c = cell(
    [
      ["family", "open_unknown", null, "?", "?"],
      ["table", "proved", two, "\\mathbb{Z}/2", "Z/2"],
      ["entry", "proved", two, "\\mathbb{Z}/4", "Z/4"],
      ["family", "proved", rat],
    ],
    { integral: [0, 1, 2, 3] },
  );
  const vs = cellValues(c, ["integral"]);
  assert.deepEqual(
    vs.map((v) => [v.key, v.x.plain]),
    [
      ["Z", "?"],
      ["completion:2", "Z/2"],
      ["Q", "0"],
    ],
  );
  assert.equal(knownKind(vs), "local");
  assert.equal(knownKind(vs.filter((v) => v.key !== "completion:2")), "open");
});

test("a conditional integral value is shown with the proved local values, the rational one is left out", () => {
  const c = cell(
    [
      ["entry", "conditional", null, "\\mathbb{Z}/2", "Z/2"],
      ["table", "proved", two, "\\mathbb{Z}/2", "Z/2"],
      ["family", "proved", rat],
    ],
    { integral: [0, 1, 2] },
  );
  assert.deepEqual(
    cellValues(c, ["integral"]).map((v) => v.key),
    ["Z", "completion:2"],
  );
});

test("thin: only a vanishing rule or rational information, or nothing", () => {
  const vanish = cell([["rule_vanishing", "proved", null]], { integral: [0] });
  const ratOnly = cell([["family", "proved", rat]], { integral: [0] });
  const none = { cands: [], view: { sections: {} } };
  const rows = [vanish, ratOnly, none].map((c) => cellValues(c, ["integral"]));
  assert.equal(thinPage(rows), true);
  assert.equal(knownKind(rows[1]), "rational");
  assert.equal(knownKind(rows[2]), "none");
  assert.equal(
    thinPage([...rows, cellValues(cell([["table", "proved", two]], { integral: [0] }), ["integral"])]),
    false,
  );
});

test("fitList: whole items only, an ellipsis when cut, never longer than max", () => {
  const items = ["π₁ = ℤ", "π₂ = 0", "π₃ = ℤ/2", "π₄ = ℤ/24"];
  assert.equal(fitList("G: ", items, ".", 100), "G: π₁ = ℤ, π₂ = 0, π₃ = ℤ/2, π₄ = ℤ/24.");
  const cut = fitList("G: ", items, ".", 28);
  assert.equal(cut, "G: π₁ = ℤ, π₂ = 0, ….");
  assert.ok(cut.length <= 28);
  assert.equal(fitList("G: ", items, ".", 5), "G: .");
  assert.equal(fitList("G: ", [], " none.", 50), "G:  none.");
});

/** A bundle cell of open values with bounds: cands [origin_id, via, bounds, extra], all shown on "integral" in that order. */
function openCell(cands) {
  return {
    cands: cands.map(([origin_id, via, bounds, extra]) => ({
      origin: via ? "rule_iso" : "family",
      origin_id,
      via,
      bounds,
      status: "open_unknown",
      plain: "?",
      latex: "?",
      localization: null,
      group_kind: "abelian",
      ...extra,
    })),
    view: { sections: { integral: { c: 0, others: cands.slice(1).map((_, i) => ({ c: i + 1 })) } } },
  };
}

test("prime powers of an order", () => {
  assert.deepEqual(primePowers(1365), [3, 5, 7, 13]);
  assert.deepEqual(primePowers(72), [8, 9]);
  assert.deepEqual(primePowers(7), [7]);
});

test("Toda's bounds at single primes combine to one group (audit B2: π₂₆(S²) contains ℤ/1365)", () => {
  const c = openCell([
    ["imw", null, { nonzero: true, note: "nonzero (IMW)" }],
    ["hopf", "toda_p3", { contains: ["\\mathbb{Z}/3"] }],
    ["hopf", "toda_p5", { contains: ["\\mathbb{Z}/5"] }],
    ["hopf", "toda_p7", { contains: ["\\mathbb{Z}/7"] }],
    ["hopf", "toda_p13", { contains: ["\\mathbb{Z}/13"] }],
  ]);
  const cb = combinedBound(c, "integral");
  assert.equal(cb.latex, "\\mathbb{Z}/1365");
  assert.equal(cb.parts, "\\mathbb{Z}/3\\oplus\\mathbb{Z}/5\\oplus\\mathbb{Z}/7\\oplus\\mathbb{Z}/13");
  assert.deepEqual(cb.by, ["toda_p3", "toda_p5", "toda_p7", "toda_p13"]);
  // the shown value keeps its nonzero and its note; a cyclic bound of its own is taken over, with its note
  assert.deepEqual(absorbed({ nonzero: true, note: "nonzero (IMW)" }, cb), {
    nonzero: true,
    note: "nonzero (IMW)",
    contains: [],
  });
  assert.equal(absorbed({ contains: ["\\mathbb{Z}/3"], note: "the case p = 3" }, cb).note, undefined);
  assert.deepEqual(absorbed({ contains: ["\\KM_2/24", "\\mathbb{Z}/3"] }, cb).contains, ["\\KM_2/24"]);
  assert.equal(absorbed({ contains: ["x"] }, null).contains[0], "x");
});

test("no combined bound where nothing combines, the value is known, or the group is not abelian", () => {
  const z3 = (id) => [id, null, { contains: ["\\mathbb{Z}/3"] }];
  assert.equal(combinedBound(openCell([z3("a"), z3("b")]), "integral"), null); // ℤ/3 twice
  assert.equal(combinedBound(openCell([z3("a"), ["b", null, { contains: ["\\mathbb{Z}/15"] }]]), "integral"), null); // ℤ/15 has it all
  assert.equal(combinedBound(openCell([z3("a")]), "integral"), null);
  const known = openCell([z3("a"), ["b", null, { contains: ["\\mathbb{Z}/5"] }]]);
  known.cands[0] = { ...known.cands[0], status: "proved", plain: "Z/15", latex: "\\mathbb{Z}/15" };
  assert.equal(combinedBound(known, "integral"), null);
  // a value of a group not known to be abelian is left out: ℤ/3 alone remains
  assert.equal(
    combinedBound(
      openCell([z3("a"), ["b", null, { contains: ["\\mathbb{Z}/5"] }, { group_kind: "group" }]]),
      "integral",
    ),
    null,
  );
});

test("asciiTex: the TeX of a group as typed into a search box", () => {
  assert.equal(asciiTex("\\pi_{9,5}(S^{6,3})"), "pi_{9,5}(S^{6,3})");
  assert.equal(asciiTex("\\pi^s_{86}"), "pi^s_{86}");
  assert.equal(asciiTex("\\pi_{0,0}(\\mathbb{1})"), "pi_{0,0}(1)");
  assert.ok(!asciiTex("\\pi_{1,-1}(\\mathbb{1})\\,\\otimes\\mathbb{Z}").includes("\\"));
});

test("shortTitle: whole if it fits, else cut at a clause end outside brackets, else at a word with an ellipsis", () => {
  assert.equal(shortTitle("The first stem", 70), "The first stem");
  const long = "The second Milnor–Witt stem vanishes in weight above 4, odd characteristic, characteristic inverted";
  assert.equal(shortTitle(long, 70), "The second Milnor–Witt stem vanishes in weight above 4");
  // no clause end in reach: the whole title, never an ellipsis
  const whole = "Weight zero of an algebraically closed field of characteristic p positive and more";
  assert.equal(shortTitle(whole, 50), whole);
  assert.ok(!shortTitle("π₁,₀(𝟙) = Kᴹ₂/3, characteristic inverted over a field", 40).includes("…"));
});
