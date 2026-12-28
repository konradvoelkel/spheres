import { test } from "node:test";
import assert from "node:assert/strict";
import {
  byItem,
  companionAnchor,
  proofLabel,
  proofShort,
  stmtCode,
  linkDecls,
  representative,
  atlasSummary,
  hasLeanPage,
  itemRows,
  leanAnchor,
  leanDefAnchor,
  provedRows,
  shortDecl,
} from "../lib/lean.mjs";

const st = (key, item, kind, atlas, head, needs = [], extra = {}) => ({
  key,
  item,
  kind,
  atlas,
  head,
  needs,
  file: `lean/AtlasOfSpheres/${atlas}.lean`,
  proof: "sorry",
  audit: null,
  ...extra,
});
const LN = {
  statements: [
    st("t.n2_i3", "t", "table", "cu", "theorem t.n2_i3 :\n    Nonempty (Additive (SpherePi 2 3) ≃+ ℤ)"),
    st("t.n3_i3", "t", "table", "cu", "theorem t.n3_i3 :\n    X", [], { audit: "sorry" }),
    st(
      "fam",
      "fam",
      "family",
      "cu",
      "theorem fam (i : ℤ) (h : i ≥ 2) :\n    Nonempty (Additive (SpherePi 1 i.toNat) ≃+ Unit)",
    ),
    st("e1", "e1", "entry", "ms", "theorem e1 (k : Type*) :\n    Nonempty ((StablePi k 1 0).sections ≃+ ZMod 2)", [
      "AbSheaf",
      "StablePi",
    ]),
    st("mr", "mr", "map_rule", "cu", "theorem mr :\n    Y", ["AtlasMap"]),
  ],
  skipped: [{ key: "t.n1_i0", item: "t", kind: "table", atlas: "cu", reason: "π_0 is not a group", category: "index" }],
  // open values without a bound: nothing to state, counted apart from the missing statements
  open: [
    { key: "open1", item: "open1", kind: "entry", atlas: "ms", reason: "the value is open", category: "open" },
    { key: "t.n9_i20", item: "t", kind: "table", atlas: "cu", reason: "the value is open", category: "open" },
  ],
  companions: [{ name: "gw_real", items: ["e1", "open1"] }],
};

test("anchors have no dots, so they work as CSS selectors and fragment targets", () => {
  assert.equal(leanAnchor("toda_unstable_table.n3_i5"), "lean-toda_unstable_table-n3_i5");
});

test("proof labels never claim more than the audit or the file says", () => {
  // sorry is "proof not yet formalized" everywhere, never "not proved yet" beside "proved in the literature" (SEO audit 2026-12-07)
  assert.equal(proofLabel({ proof: "sorry", audit: null }), "proof not yet formalized");
  assert.equal(proofLabel({ proof: "sorry", audit: "sorry" }), "proof not yet formalized");
  assert.equal(proofLabel({ proof: "edited", audit: null }), "proof edited, not audited");
  assert.equal(proofLabel({ proof: "edited", audit: "proved modulo placeholders" }), "proved modulo placeholders");
  assert.equal(proofLabel({ proof: "missing", audit: null }), "not in the Lean files");
  for (const p of ["sorry", "edited", "missing"]) assert.doesNotMatch(proofLabel({ proof: p, audit: null }), /^proved/);
});

test("a missing proof is not called unformalized where the literature has none", () => {
  const sorry = { proof: "sorry", audit: "sorry" };
  assert.match(proofLabel({ ...sorry, status: "conjecture" }), /^conjecture/);
  assert.match(proofLabel({ ...sorry, status: "announced" }), /^announced/);
  assert.equal(proofLabel({ ...sorry, status: "proved" }), "proof not yet formalized");
  // a bound: the item is open, its statement is proved in the literature
  assert.equal(proofLabel({ ...sorry, status: "open_unknown" }), "proof not yet formalized");
  assert.equal(proofLabel({ proof: "edited", audit: "proved", status: "announced" }), "proved");
});

test('a cell says whether its statement is proved; only the audit\'s "proved" counts', () => {
  assert.equal(proofShort({ proof: "edited", audit: "proved" }), "✓ proved in Lean");
  assert.equal(proofShort({ proof: "sorry", audit: "sorry" }), "proof not yet formalized");
  assert.equal(proofShort({ proof: "sorry", audit: null }), "proof not yet formalized");
  assert.equal(proofShort({ proof: "edited", audit: null }), "proof edited, not audited");
  assert.equal(proofShort({ proof: "edited", audit: "proved modulo placeholders" }), "proved modulo placeholders");
});

test('the statement shows its proof as the file holds it, sorry as sorry (Konrad, 2026-12-07: "by …" read as nothing)', () => {
  const head = "theorem t.n1_i1 :\n    Nonempty (Additive (SpherePi 1 1) ≃+ ℤ)";
  assert.equal(
    stmtCode({ head, proof: "edited", proof_text: "  exact spherePi_one_one" }, false),
    `${head} := by\n  exact spherePi_one_one`,
  );
  assert.equal(stmtCode({ head, proof: "sorry" }, false), `${head} := by\n  sorry`);
  assert.equal(stmtCode({ head, proof: "missing", doc: "/-- d -/" }, true), `/-- d -/\n${head} := by\n  …`);
});

test("adapter names link to their source: whole names only, the longest first", () => {
  assert.equal(leanDefAnchor("Sphere.pt"), "lean-def-Sphere-pt");
  const names = ["Sphere", "Sphere.pt", "SpherePi", "stableStemι"];
  assert.equal(
    linkDecls("HomotopyGroup.Pi i (Sphere n) (Sphere.pt n)", names),
    'HomotopyGroup.Pi i (<a href="#lean-def-Sphere">Sphere</a> n) (<a href="#lean-def-Sphere-pt">Sphere.pt</a> n)',
  );
  assert.equal(
    linkDecls("MotSphere k TauCeti.Sphere2 SpherePi' stableStemιx", names),
    "MotSphere k TauCeti.Sphere2 SpherePi' stableStemιx",
  );
  assert.equal(linkDecls("(stableStemι k j)", names), '(<a href="#lean-def-stableStemι">stableStemι</a> k j)');
  assert.equal(linkDecls("x", []), "x");
  // an item page links the names to the glossary on /lean/ instead of repeating it
  assert.equal(linkDecls("(Sphere n)", names, "/lean/"), '(<a href="/lean/#lean-def-Sphere">Sphere</a> n)');
});

test("statements and skips by item", () => {
  const { statements, skipped } = byItem(LN);
  assert.deepEqual(
    statements.t.map((s) => s.key),
    ["t.n2_i3", "t.n3_i3"],
  );
  assert.equal(skipped.open1[0].category, "open");
});

test("companions by the items they back; their anchors have no dots or primes", () => {
  const { companions } = byItem(LN);
  assert.deepEqual(
    companions.e1.map((c) => c.name),
    ["gw_real"],
  );
  assert.deepEqual(
    companions.open1.map((c) => c.name),
    ["gw_real"],
  );
  assert.equal(byItem({ statements: [], skipped: [] }).companions.e1, undefined);
  assert.equal(companionAnchor("K.two'"), "lean-companion-K-two-");
});

test("the representative prefers an entry, then a family, then the shortest of its kind", () => {
  assert.equal(representative(LN.statements.filter((s) => s.atlas === "ms")).key, "e1");
  assert.equal(representative(LN.statements.filter((s) => s.atlas === "cu")).key, "fam");
  assert.equal(representative(LN.statements.filter((s) => s.kind === "table")).key, "t.n3_i3");
  assert.equal(representative([]), null);
});

test("per atlas: kinds, statements, skipped items; rows group a table's cells", () => {
  assert.deepEqual(atlasSummary(LN, "cu"), {
    statements: 4,
    kinds: { table: 2, family: 1, map_rule: 1 },
    skipped: 1,
    open: 1,
  });
  assert.deepEqual(atlasSummary(LN, "ms"), { statements: 1, kinds: { entry: 1 }, skipped: 0, open: 1 });
  // two items with a statement, a map rule not counted: a page of its own; with one item none
  assert.equal(hasLeanPage(LN, "cu"), true);
  assert.equal(hasLeanPage(LN, "ms"), false);
  assert.equal(hasLeanPage(LN, "none"), false);
  const rows = itemRows(LN, "cu", ["entry", "family", "rule", "table"]);
  assert.deepEqual(
    rows.map((r) => [r.item, r.statements.length, r.skipped, r.open]),
    [
      ["fam", 1, 0, 0],
      ["t", 2, 1, 1],
    ],
  );
});

test("doc strings: Lean's Unicode notation becomes TeX, names stay code", async () => {
  const { docTex, docParts } = await import("../lib/lean.mjs");
  assert.equal(docTex("S^{p,q} = S^{p-q}_s ∧ 𝔾ₘ^{∧q}"), "S^{p,q} = S^{p-q}_s \\wedge  \\mathbb{G}_{m}^{\\wedge q}");
  assert.equal(docTex("π^{C₂}_{s,w}"), "\\pi^{C_{2}}_{s,w}");
  assert.equal(docTex("πᵢ(Sⁿ)^∧_ℓ"), "\\pi_{i}(S^{n})^\\wedge_\\ell");
  assert.equal(docTex("𝐊^{MW}_n"), "\\mathbf{K}^{MW}_n");
  assert.equal(docTex("k"), "k");
  for (const code of ["Spec k", "name", "-1", "GW~(k)"]) assert.equal(docTex(code), null, code);
  assert.deepEqual(docParts("the `C₂`-equivariant stem over `Spec k`."), [
    ["text", "the "],
    ["tex", "C_{2}", "C₂"],
    ["text", "-equivariant stem over "],
    ["code", "Spec k"],
    ["text", "."],
  ]);
});

test("the proved list takes only the audit's word, grouped by item", () => {
  const P = {
    statements: [
      st("t.n1_i1", "t", "table", "cu", "X", [], { audit: "proved", decl: "AtlasOfSpheres.CU.t.n1_i1" }),
      st("t.n1_i2", "t", "table", "cu", "X", [], { audit: "proved", decl: "AtlasOfSpheres.CU.t.n1_i2" }),
      st("e1", "e1", "entry", "ms", "X", [], { audit: "proved modulo placeholders", decl: "AtlasOfSpheres.MS.e1" }),
      st("e2", "e2", "entry", "ms", "X", [], { proof: "edited" }),
      st("e3", "e3", "entry", "ms", "X", [], { audit: "sorry" }),
    ],
  };
  const [proved] = provedRows(P);
  assert.equal(proved.audit, "proved");
  assert.deepEqual(
    proved.items.map(([id, xs]) => [id, xs.map((x) => x.key)]),
    [["t", ["t.n1_i1", "t.n1_i2"]]],
  );
  assert.equal(shortDecl("AtlasOfSpheres.CU.t.n1_i1", "t"), "n1_i1");
  assert.equal(shortDecl("AtlasOfSpheres.MS.e1", "e1"), "AtlasOfSpheres.MS.e1");
});
