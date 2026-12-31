// Wild guesses never contradict what the atlas knows of the same group (Konrad, 2026-12-16).
import { test } from "node:test";
import assert from "node:assert/strict";
import { contradiction, corrected, factsOf, fgOfTex, guessOf, texOfFg } from "../lib/guess.mjs";

const Z = (n) => `\\mathbb{Z}/${n}`;
const primeAt = (b) => (b === "two_primary" ? 2 : null);
const open = (bounds, more = {}) => ({ bases: ["integral"], status: "open_unknown", latex: "?", bounds, ...more });
const proved = (latex, localization = null, bases = ["integral"]) => ({ bases, status: "proved", latex, localization });
const at = (p) => ({ kind: "completion", at: p });
const link = (value, more = {}) => ({
  map: "stab_classical",
  dir: "out",
  at_base: "integral",
  bases: ["integral"],
  value,
  value_status: "proved",
  props: [],
  ...more,
});
const guess = (cell, base = "integral") => guessOf(cell.links || [], factsOf(cell, base, primeAt));

test("groups: read and written", () => {
  assert.deepEqual(fgOfTex("\\mathbb{Z}^{2}\\oplus(\\mathbb{Z}/6)^{2}"), [2, [2, 3, 2, 3]]);
  assert.deepEqual(fgOfTex("\\mathbb{Z}_{2}\\oplus\\mathbb{Z}/4"), [1, [4]]);
  assert.deepEqual(fgOfTex("\\mathbb{Q}"), [1, []]);
  for (const x of ["\\GWsh^{1}_{2}", "K^{(5)}_{7}\\otimes\\mathbb{Q}", "\\mathbb{Z}/2^{\\nu_2(q^{2}-1)}", "?"])
    assert.equal(fgOfTex(x), null, x);
  assert.equal(
    texOfFg([1, [3, 4, 2, 2]]),
    "\\mathbb{Z}\\oplus \\mathbb{Z}/4\\oplus (\\mathbb{Z}/2)^{2}\\oplus \\mathbb{Z}/3",
  );
  assert.equal(texOfFg([0, []]), "0");
});

test("π₂₇(S⁴): the known 2-primary part and ℤ/1365 are both in the guess", () => {
  const cell = {
    cands: [
      ...[3, 5, 7, 13].map((p) => open({ contains: [Z(p)] })),
      proved(`${Z(4)}\\oplus${Z(8)}`, at(2)),
      proved("0", { kind: "rationalization" }),
    ],
    links: [link([16, 8, 2, 9, 3, 5, 7, 13].map(Z).join("\\oplus"))],
  };
  const g = guess(cell);
  assert.equal(g.latex, [8, 4, 9, 3, 5, 7, 13].map(Z).join("\\oplus "));
  assert.equal(g.how, "corrected");
  assert.match(contradiction(fgOfTex(`${Z(4)}\\oplus${Z(8)}`), factsOf(cell, "integral", primeAt)), /does not contain/);
  // without a link: only what is known
  assert.equal(guess({ ...cell, links: [] }).latex, [8, 4, 3, 5, 7, 13].map(Z).join("\\oplus "));
});

test("every kind of fact counts", () => {
  const no = (cell, g, base) => assert.ok(contradiction(fgOfTex(g), factsOf(cell, base || "integral", primeAt)), g);
  const ok = (cell, g, base) =>
    assert.equal(contradiction(fgOfTex(g), factsOf(cell, base || "integral", primeAt)), null);
  const two = { cands: [proved(`(${Z(2)})^{10}\\oplus${Z(4)}`, at(2), ["two_primary"]), open({ contains: [Z(3)] })] };
  no(two, `${Z(8)}\\oplus${Z(3)}`); // the 2-primary base's value
  ok(two, `(${Z(2)})^{10}\\oplus${Z(4)}\\oplus${Z(9)}`);
  no(two, `(${Z(2)})^{10}\\oplus${Z(4)}\\oplus${Z(3)}`, "two_primary"); // no 3-torsion in a 2-primary part
  no({ cands: [proved("\\mathbb{Q}", { kind: "rationalization" })] }, Z(2));
  no({ cands: [proved("0", { kind: "rationalization" })] }, "\\mathbb{Z}");
  no({ cands: [open({ nonzero: true })] }, "0");
  const onto = { cands: [open({ surjects_onto: [`${Z(8)}\\oplus${Z(2)}`] })] };
  no(onto, `${Z(4)}\\oplus${Z(4)}`);
  ok(onto, `\\mathbb{Z}\\oplus${Z(2)}`);
  no({ cands: [open({ contains: [`(${Z(3)})^{2}`] })] }, Z(9)); // cyclic: no (ℤ/3)²
  const selick = { cands: [], constraints: [{ status: "proved", bases: ["integral"], primes: "odd", e: 1 }] };
  no(selick, Z(9));
  ok(selick, `${Z(8)}\\oplus${Z(3)}`);
  const epi = { cands: [], links: [link(Z(24), { props: [{ property: "surjective", status: "proved" }] })] };
  no(epi, Z(2));
  ok(epi, "\\mathbb{Z}");
});

test("what cannot be compared gets no guess, or the one known bound", () => {
  assert.equal(
    guess({ cands: [proved("K^{(5)}_{7}\\otimes\\mathbb{Q}", { kind: "rationalization" })], links: [link("0")] }),
    null,
  );
  assert.equal(
    guess({ cands: [open({ surjects_onto: ["\\GWsh^{1}_{2}"] })], links: [link("\\mathbb{Z}")] }).latex,
    "\\GWsh^{1}_{2}",
  );
  assert.equal(guess({ cands: [open({ surjects_onto: ["\\KMW_{2q-j}\\otimes\\mathbb{Q}"] })] }), null);
  assert.equal(guess({ cands: [open({ contains: [Z(3)] })], links: [link("\\mathbf{GW}(k)")] }).latex, Z(3));
  // nothing known: the other atlas's value as it is, else ℤ/2
  assert.equal(guess({ cands: [], links: [link("\\mathbf{GW}(k)")] }).latex, "\\mathbf{GW}(k)");
  assert.equal(guess({ cands: [] }).latex, Z(2));
  // a rationalized value says nothing about torsion
  assert.equal(
    guess({ cands: [], links: [link("0", { value_localization: { kind: "rationalization" } })] }).latex,
    Z(2),
  );
});

test("corrected() agrees with the facts, whatever it starts from", () => {
  const groups = [
    "0",
    "\\mathbb{Z}",
    Z(2),
    Z(4),
    Z(9),
    `(${Z(3)})^{2}`,
    `${Z(24)}\\oplus${Z(2)}`,
    `\\mathbb{Z}\\oplus${Z(12)}`,
  ];
  for (const c of groups)
    for (const s of groups)
      for (const g of groups)
        for (const base of ["integral", "two_primary"]) {
          const f = factsOf({ cands: [open({ contains: [c], surjects_onto: [s], nonzero: true })] }, base, primeAt);
          assert.equal(contradiction(corrected(fgOfTex(g), f), f), null, [c, s, g, base].join(" | "));
        }
});

test("a guess has an order that the atlas knows", () => {
  const o = (lo, hi, p = 2) => ({ order: { p, log_min: lo, log_max: hi } });
  // too small: enlarged by ℤ/2; too large: the largest summand cut down
  assert.equal(guess({ cands: [open(o(3, 3))], links: [link(Z(2))] }).latex, `(${Z(2)})^{3}`);
  assert.equal(
    guess({ cands: [open(o(3, 3))], links: [link(`${Z(16)}\\oplus${Z(2)}`)] }).latex,
    `${Z(4)}\\oplus ${Z(2)}`,
  );
  // but never below what the group contains; the other primes stay
  const cell = { cands: [open({ contains: [Z(8)], ...o(3, 4) })], links: [link(`${Z(16)}\\oplus(${Z(6)})^{3}`)] };
  const g = fgOfTex(guess(cell).latex);
  assert.deepEqual(
    [g[1].filter((q) => q % 3 === 0).length, contradiction(g, factsOf(cell, "integral", primeAt))],
    [3, null],
  );
  // no link: ℤ/2 only where it fits
  assert.equal(guess({ cands: [open(o(1, 1))] }).latex, Z(2));
  assert.equal(guess({ cands: [open(o(0, 0))] }).latex, "0");
  // the integral base's 3-torsion says nothing on the 2-primary base
  assert.equal(factsOf({ cands: [open(o(2, 2, 3))] }, "two_primary", primeAt).orders.length, 0);
  for (const t of [[], [2], [4, 2], [16, 8, 2], [2, 2, 2, 2, 2]])
    for (let lo = 0; lo < 6; lo++)
      for (let hi = lo; hi < 7; hi++) {
        const f = factsOf({ cands: [open(o(lo, hi))] }, "integral", primeAt);
        assert.equal(contradiction(corrected([0, t], f), f), null, `${t} ${lo} ${hi}`);
      }
});

test("a linked value under a condition is not a fact about the group", () => {
  const cell = { cands: [], links: [link(Z(8), { props: [{ property: "iso", status: "proved" }] })] };
  assert.equal(factsOf(cell, "integral", primeAt).onto.length, 1);
  cell.links[0].requires = ["contains_alg_closed"];
  const f = factsOf(cell, "integral", primeAt);
  assert.deepEqual([f.onto, f.contains], [[], []]);
});
