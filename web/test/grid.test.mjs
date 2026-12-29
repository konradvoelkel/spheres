import { test } from "node:test";
import assert from "node:assert/strict";
import { boundWords, glyphText, statusWords } from "../assets/words.js";
import {
  parseState,
  serializeState,
  variantFor,
  layout,
  techClass,
  visible,
  concludedHere,
  shownIn,
  counts,
  correspond,
  rowName,
  secondValue,
  cellShows,
  mergePrimes,
  boundNoun,
  boundsLine,
  orderText,
  htmlText,
  sitePath,
  FILTERS,
} from "../assets/grid-core.js";

const D = {
  bases: ["perfect_field", "C"],
  levels: ["sheaf", "sections"],
  modes: { mw: ["m", "t"], top: ["k", "t"] },
  techniques: ["a1_hurewicz", "contractions"],
};
const CL = { bases: ["integral"], levels: ["sections"], modes: { stem: ["k", "n"] }, techniques: [] };

test("state round-trips and rejects junk", () => {
  const st = parseState("?base=C&level=sheaf&tech=contractions,evil&status=proved&axes=top&hl=dim", D);
  assert.equal(st.base, "C");
  assert.deepEqual([...st.techs], ["contractions"]);
  assert.equal(serializeState(st, D), "?base=C&level=sheaf&axes=top&hl=dim&status=proved&tech=contractions");
  const d = parseState("?base=<script>&level=x", D);
  assert.equal(d.base, "perfect_field");
  assert.equal(d.level, "sections"); // sections first, even where the sheaf is listed first
  assert.equal(serializeState(d, D), "");
  assert.equal(d.statuses.size, FILTERS.length);
});

test("defaults follow the atlas", () => {
  const st = parseState("?level=sheaf&axes=mw", CL);
  assert.deepEqual([st.base, st.level, st.axes], ["integral", "sections", "stem"]);
  assert.equal(serializeState(st, CL), "");
});

test("an atlas may open on a base other than its first; the first is then one click and a query away", () => {
  const DC = { ...D, defaultBase: "C" };
  assert.equal(parseState("", DC).base, "C");
  assert.equal(serializeState(parseState("", DC), DC), "");
  assert.equal(serializeState(parseState("?base=perfect_field", DC), DC), "?base=perfect_field");
  // a default that is not one of the atlas's bases falls back to the first
  assert.equal(parseState("", { ...D, defaultBase: "R" }).base, "perfect_field");
});

const cell = (m, t, v) => ({ xy: { mw: [m, t], top: [m + t, t] }, v });

test("sections fall back to the sheaf value, flagged", () => {
  const c = cell(1, -2, { "sheaf|C": { h: 0, st: "proved", vf: "citation_checked" } });
  assert.equal(variantFor(c, parseState("?base=C&level=sections", D)).fallback, true);
  assert.equal(variantFor(c, parseState("?base=perfect_field", D)), null);
});

test("layout uses the atlas ranges", () => {
  const cs = [cell(0, 0, {}), cell(0, 2, {}), cell(-1, 1, {})];
  const ranges = { mw: { x: [-1, 3], y: [-2, 3] }, top: { x: [-3, 6], y: [-2, 3] } };
  const mw = layout(cs, "mw", ranges);
  assert.deepEqual(mw.xs, [-1, 0, 1, 2, 3]);
  assert.equal(mw.ys[0], 3);
  const top = layout(cs, "top", ranges);
  assert.equal(top.xs.length, 10);
  assert.ok(top.at.get("2,2"));
});

test("technique highlighting modes", () => {
  const v = { tp: ["a1_hurewicz"], tc: ["contractions"], st: "proved", vf: "citation_checked" };
  const sel = (hl, t) => parseState(`?hl=${hl}&tech=${t}`, D);
  assert.equal(techClass(v, sel("primary", "contractions")), "");
  assert.equal(techClass(v, sel("contrib", "contractions")), "hl");
  assert.equal(techClass({ ...v, tp: [], tc: [] }, sel("dim", "contractions")), "dim");
  assert.equal(techClass(v, parseState("", D)), "");
  assert.equal(techClass({ ...v, st: "open_unknown" }, sel("contrib", "contractions")), "", "an open cell uses none");
});

test("visibility and counters", () => {
  const v1 = { tp: ["a1_hurewicz"], tc: [], st: "proved", vf: "unverified" };
  const v2 = { tp: [], tc: ["contractions"], st: "conjecture", vf: "citation_checked" };
  const cells = [cell(0, 0, { "sheaf|perfect_field": v1 }), cell(1, 0, { "sheaf|perfect_field": v2 })];
  const st = parseState("?tech=a1_hurewicz", D);
  assert.deepEqual(counts(cells, { x: { tp: ["a1_hurewicz"], tc: [] }, y: { tp: [], tc: [] } }, st), {
    shown: 2,
    hit: 1,
    itemHit: 1,
    items: 2,
  });
  // a result that only contributes counts unless the main technique is asked for
  const items = { x: { tp: ["a1_hurewicz"], tc: [] }, y: { tp: [], tc: ["contractions"] } };
  const of = (q) => {
    const { hit, itemHit } = counts(cells, items, parseState(q, D));
    return [hit, itemHit];
  };
  assert.deepEqual(of("?tech=contractions&hl=primary"), [0, 0]);
  assert.deepEqual(of("?tech=contractions&hl=contrib"), [1, 1]);
  assert.deepEqual(of("?tech=contractions,a1_hurewicz&hl=contrib"), [2, 2]);
  assert.deepEqual(of(""), [0, 0]);
  assert.equal(visible(v1, parseState("?verif=checked", D)), false);
  assert.equal(visible(v2, parseState("?status=proved", D)), false);
});

test("proved in Lean and proved in the literature are filtered apart (Konrad, 2026-12-16)", () => {
  const lit = { st: "proved", vf: "citation_checked", pl: "Z" };
  const lean = { ...lit, lq: "lean-x" };
  const beside = { ...lit, al: [{ ...lean }] }; // the same value from another source has the Lean proof
  const other = { ...lit, al: [{ ...lean, pl: "Z/2" }] }; // another value has it
  const on = (q) => [lit, lean, beside, other].map((v) => visible(v, parseState(q, D)));
  assert.deepEqual(on("?status=lean"), [false, true, true, false]);
  assert.deepEqual(on("?status=literature"), [true, false, false, true]);
  assert.deepEqual(on("?status=proved"), [true, true, true, true]); // the links made before
  assert.deepEqual(on("?status=conjecture"), [false, false, false, false]);
  for (const q of ["?status=lean", "?status=literature", "?status=proved", "?status=proved,conjecture"])
    assert.equal(decodeURIComponent(serializeState(parseState(q, D), D)), q);
  // a value the atlas computes from a Lean-proved one is not itself proved in Lean
  const z = { ...lean, tp: [], tc: [], fg: [[0, 1]] };
  const st = parseState("?status=lean&coef=Q", D);
  const { x, computed } = shownIn(z, st, {});
  assert.equal(computed, true);
  assert.equal(visible(x, st, computed), false);
});

test("a value concluded here has a mark and a filter of its own (SPEC §5.5)", () => {
  const lit = { st: "proved", o: "entry", vf: "citation_checked", pl: "Z" };
  const own = { ...lit, ow: 1 };
  const stated = { ...own, al: [{ ...lit }] }; // another source of the cell states the same value
  const other = { ...own, al: [{ ...lit, pl: "Z/2" }, { ...own }, { ...lit, lz: { k: "completion" } }] };
  const lean = { ...own, lq: "lean-x" };
  const all = [lit, own, stated, other, lean];
  assert.deepEqual(all.map(concludedHere), [false, true, false, true, true]);
  assert.deepEqual(all.map(glyphText), ["✓", "∴", "✓", "∴", "∴"]); // cells.js writes "Lean" in place of the last
  const on = (q) => all.map((v) => visible(v, parseState(q, D)));
  assert.deepEqual(on("?status=own"), [false, true, false, true, false]);
  assert.deepEqual(on("?status=literature"), [true, false, true, false, false]);
  assert.deepEqual(on("?status=proved"), [true, true, true, true, true]);
  assert.equal(concludedHere({ ...own, st: "open_unknown" }), false);
});

test("the row of the stable group: named ∞, and last among the sizes", () => {
  assert.equal(rowName(26, { 26: "∞" }), "∞");
  assert.equal(rowName(-2, undefined), "-2");
  const link = (id) => ({ to: "classical_so", url: `/classical-so/#cell=${id}`, ab: "integral", val: null });
  const c = { links: [link("inf_3"), link("12_3"), link("5_3")] };
  const st = { base: "integral" };
  assert.equal(correspond(c, null, st, "classical_so").url, "/classical-so/#cell=5_3");
});

test("the corresponding cell in another atlas follows the recorded links", () => {
  const L = (to, id, r, extra = {}) => ({ to, url: `/x/#cell=${id}`, r, val: null, ab: null, ...extra });
  const id = (l) => l && l.url.split("#cell=")[1];
  const st = (base) => ({ base });
  // a motivic cell: complex and real realization land in different classical cells
  const c = {
    links: [
      L("classical_unstable", "1_2", 3, { dir: "out", ab: "R", abs: ["R"] }),
      L("classical_unstable", "3_6", 1, { dir: "out", ab: "C", abs: ["C", "R", "number_field"] }),
      L("motivic_stable", "_.3.1", 0, { dir: "out" }),
    ],
  };
  assert.equal(id(correspond(c, null, st("perfect_field"), "classical_unstable")), "3_6"); // map rank: complex first
  assert.equal(id(correspond(c, null, st("R"), "classical_unstable")), "1_2"); // the map from the base shown
  assert.equal(id(correspond(c, null, st("R"), "classical_unstable", "3_6")), "3_6"); // a round trip comes back
  assert.equal(correspond(c, null, st("C"), "etale"), null); // no link, no guess
  assert.equal(correspond(null, null, st("C"), "etale"), null);
  // a stable stem: many unstable cells stabilize to it, links unsorted as in the data
  const stem = {
    links: [
      L("classical_unstable", "7_10", 0, { dir: "in", val: 7 }),
      L("classical_unstable", "4_7", 0, { dir: "in", val: 1 }),
      L("classical_unstable", "5_8", 0, { dir: "in", val: 7 }),
    ],
  };
  assert.equal(id(correspond(stem, { h: 7 }, st("integral"), "classical_unstable")), "5_8"); // same value, smallest sphere
  assert.equal(id(correspond(stem, { h: 2 }, st("integral"), "classical_unstable")), "4_7"); // else the smallest indices
});

test("a localized value shows on a second line beside the integral one", () => {
  const two = { m: "∧₂", w: "2-complete value" };
  assert.equal(secondValue({ h: 0 }), null);
  assert.equal(secondValue({ h: 0, al: [{ h: 1 }] }), null); // an integral duplicate: no second line
  assert.equal(secondValue({ h: 0, al: [{ h: 1 }, { h: 2, lz: two }] }).h, 2); // the first localized one
  assert.equal(secondValue({ h: 0, lz: two, al: [{ h: 2, lz: two }] }), null); // main value already 2-complete
  assert.equal(secondValue({ h: 0, lz: two, al: [{ h: 3, lz: { m: "∧₃" } }] }).h, 3);
  // a localized zero is not a second line (π^s₁₂₆: "∧₅ 0" under "?"); the next localized value is
  assert.equal(secondValue({ h: 0, al: [{ h: 1, pl: "0", lz: { m: "∧₅" } }] }), null);
  assert.equal(
    secondValue({
      h: 0,
      al: [
        { h: 1, pl: "0", lz: { m: "∧₅" } },
        { h: 2, pl: "Z/2", lz: two },
      ],
    }).h,
    2,
  );
});

test("rationalized values stay in the ℚ view; a completed base is filled from the integral one (SPEC §4.11, §4.12)", () => {
  const Q = { k: "rationalization", m: "ℚ" };
  const TWO = { k: "completion", at: 2, m: "∧₂" };
  const D2 = {
    bases: ["integral", "two_primary"],
    levels: ["sections"],
    modes: { nk: ["k", "n"] },
    techniques: [],
    primes: [2, 3],
  };
  const fill = { two_primary: ["integral", 2] };
  const st = (q) => parseState(q, D2);
  // only a rationalized value: the grid shows nothing outside ℚ, the drawer keeps it
  const rat = { v: { "sections|integral": { h: 0, pl: "0", st: "proved", lz: Q, fg: [0, []] } } };
  assert.equal(cellShows(rat, st(""), fill).v, null);
  assert.equal(cellShows(rat, st(""), fill).full.h, 0);
  assert.equal(cellShows(rat, st("?coef=Q"), fill).v.h, 0);
  // a rationalized main value gives way to a 2-complete one
  const both = {
    v: {
      "sections|integral": { h: 0, pl: "0", st: "proved", lz: Q, al: [{ h: 1, pl: "(Z/2)^2", st: "proved", lz: TWO }] },
    },
  };
  assert.equal(cellShows(both, st(""), fill).v.h, 1);
  // and the other way round: a 2-complete main value gives way to the rationalized one in the ℚ view
  const turned = {
    v: {
      "sections|integral": { h: 1, pl: "(Z/2)^2", st: "proved", lz: TWO, al: [{ h: 0, pl: "0", st: "proved", lz: Q }] },
    },
  };
  assert.equal(cellShows(turned, st("?coef=Q"), fill).v.h, 0);
  assert.deepEqual(
    cellShows(turned, st("?coef=Q"), fill).v.al.map((x) => x.h),
    [1],
  );
  // no second line for a rationalized value
  assert.equal(secondValue({ h: 0, al: [{ h: 1, lz: Q }] }), null);
  // the 2-primary base, nothing of its own: the 2-completion of the integral value, computed
  const tor = { v: { "sections|integral": { h: 2, pl: "Z/24", st: "proved", fg: [0, [3, 8]] } } };
  const f = cellShows(tor, st("?base=two_primary"), fill).filled;
  assert.deepEqual([f.x.h, f.g.t, f.p], [2, [8], 2]);
  assert.equal(cellShows(tor, st("?base=two_primary&coef=Q"), fill).filled, null); // only in ℤ and ∧₂
  // a value of its own wins
  const own = { v: { ...tor.v, "sections|two_primary": { h: 3, pl: "Z/8", st: "proved", lz: TWO } } };
  assert.equal(cellShows(own, st("?base=two_primary"), fill).v.h, 3);
  assert.equal(cellShows(own, st("?base=two_primary"), fill).filled, null);
});

test("rules that differ only in the completion prime share one clause", () => {
  const T = {
    a: "Realization is an isomorphism in weight zero",
    g: "Realization is an isomorphism in the τ-local region, after 2-completion",
    s3: "Realization is an isomorphism in the τ-local region, after 3-completion (Stahn)",
    s5: "Realization is an isomorphism in the τ-local region, after 5-completion (Stahn)",
    o: "Something else after 3-completion",
  };
  const props = [
    ["isomorphism", "a"],
    ["isomorphism (after 2-completion)", "g"],
    ["isomorphism (after 3-completion)", "s3"],
    ["isomorphism (after 5-completion)", "s5"],
    ["injective (after 3-completion)", "o"],
  ];
  assert.deepEqual(
    mergePrimes(props, (by) => T[by]),
    [
      { what: "isomorphism", by: "a" },
      {
        what: "isomorphism (after p-completion)",
        title: "Realization is an isomorphism in the τ-local region",
        primes: [
          [2, "g"],
          [3, "s3"],
          [5, "s5"],
        ],
      },
      { what: "injective (after 3-completion)", by: "o" },
    ],
  );
  // a single rule after a completion stays as it was
  assert.deepEqual(
    mergePrimes([["isomorphism (after 2-completion)", "g"]], (by) => T[by]),
    [{ what: "isomorphism (after 2-completion)", by: "g" }],
  );
});

test("bounds: one line, the bare 'nonzero' left out when the note says it (audit A2)", () => {
  assert.equal(
    boundsLine(true, [], "nonzero (Ivanov–Mikhailov–Wu, Theorem 1)"),
    "nonzero (Ivanov–Mikhailov–Wu, Theorem 1)",
  );
  assert.equal(boundsLine(true, [], "<em>nonzero</em>: contains the class"), "<em>nonzero</em>: contains the class");
  assert.equal(boundsLine(true, [], "by odd torsion"), "nonzero — by odd torsion");
  assert.equal(boundsLine(true, ["contains Z/1365"], "nonzero (IMW)"), "nonzero (IMW); contains Z/1365");
  assert.equal(boundsLine(true, ["contains Z/3"], null), "nonzero; contains Z/3");
  assert.equal(
    boundsLine(false, ["contains Z/3", "surjects onto Z/2"], "note"),
    "contains Z/3; surjects onto Z/2 — note",
  );
  assert.equal(boundsLine(false, [], null), "");
});

test("htmlText: tags out, no < left, whatever comes in", () => {
  assert.equal(htmlText('π<sub>3</sub>(S<sup class="a">2</sup>) &lt; x'), "π3(S2) &lt; x");
  assert.equal(htmlText("a<b>b</b>c", { gap: " " }), "a b c");
  for (const s of ["<scr<b>ipt>x", "<<b>script>x", "<scr<scriptipt>", "a < b", "x<script"])
    assert.ok(!htmlText(s).includes("<"), s);
  assert.equal(htmlText("a<style>b{}</style>c<SCRIPT src=x>d</script>e", { skip: ["style", "script"] }), "ace");
});

test("sitePath: always a path on this site", () => {
  for (const p of ["/", "/classical-stable/e/x/", "/open/#cell-a-1"]) assert.equal(sitePath(p), p);
  for (const p of ["javascript:alert(1)", "//example.org/x", "/\\\\example.org", "https://example.org"])
    assert.match(sitePath(p), /^\/[^/\\]/);
  // browsers drop tabs and line breaks in an address, so what counts is where the link leads
  for (const p of ["\t//example.org/x", "\n/\t/example.org", "\\\t\\example.org", " //example.org", "//example.org"]) {
    assert.equal(new URL(sitePath(p), "https://spheres.test/").host, "spheres.test", JSON.stringify(p));
  }
});

test("the order of a group in words", () => {
  assert.equal(orderText({ p: 2, log_min: 8, log_max: 8 }), "2-primary torsion of order $2^{8}$");
  assert.equal(orderText({ p: 2, log_min: 6, log_max: 8 }), "2-primary torsion of order between $2^{6}$ and $2^{8}$");
  assert.equal(orderText({ p: 2, log_max: 3 }), "2-primary torsion of order at most $2^{3}$");
  assert.equal(orderText({ p: 3, log_min: 2 }), "3-primary torsion of order at least $3^{2}$");
  assert.equal(orderText({ p: 3, log_min: 1, log_max: 1 }), "3-primary torsion of order $3$");
  assert.equal(orderText({ p: 2, log_max: 0 }), "no 2-primary torsion");
});

test("an open group with a settled bound: open and settled are two statements (SPEC §5.2)", () => {
  const exact = orderText({ p: 2, log_min: 6, log_max: 6 });
  const range = orderText({ p: 2, log_min: 6, log_max: 8 });
  assert.equal(boundNoun([exact, orderText({ p: 2, log_max: 0 })], false), "order");
  for (const r of [range, orderText({ p: 2, log_min: 6 }), orderText({ p: 2, log_max: 6 })])
    assert.equal(boundNoun([exact, r], false), "order bounds");
  assert.equal(boundNoun([exact], true), "bound"); // more than an order
  assert.equal(boundNoun([], false), ""); // only a note

  const open = { st: "open_unknown", pl: "?", bd: [[], [], null, 0, exact] };
  assert.equal(boundWords(open), "; its order is proved in the literature");
  assert.equal(boundWords({ ...open, ow: 1 }), "; its order is concluded here from the sources cited");
  assert.equal(
    boundWords({ ...open, bd: [[], [], null, 0, range] }),
    "; the bounds on its order are proved in the literature",
  );
  assert.match(boundWords({ ...open, bd: [[3], [], null, 0] }), /^; the bound under “Known” is proved/);
  for (const none of [{ ...open, bd: [[], [], "a note", 0] }, { st: "open_unknown" }, { ...open, st: "proved" }])
    assert.equal(boundWords(none), "");
  // the value itself stays open, in words, glyph and filter, also where the atlas concludes the bound
  const own = { ...open, ow: 1, vf: "citation_checked" };
  assert.equal(statusWords(own), "open / unknown");
  assert.equal(glyphText(own), "?");
  assert.equal(visible(own, parseState("?status=own", CL)), false);
  assert.equal(visible(own, parseState("?status=open_unknown", CL)), true);
});
