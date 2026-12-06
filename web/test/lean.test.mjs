import { test } from "node:test";
import assert from "node:assert/strict";
import { byItem, proofLabel, representative, atlasSummary, itemRows, placeholderRows, leanAnchor, phAnchor } from "../lib/lean.mjs";

const st = (key, item, kind, atlas, head, needs = [], extra = {}) =>
  ({ key, item, kind, atlas, head, needs, file: `lean/AtlasOfSpheres/${atlas}.lean`, proof: "sorry", audit: null, ...extra });
const LN = {
  statements: [
    st("t.n2_i3", "t", "table", "cu", "theorem t.n2_i3 :\n    Nonempty (Additive (SpherePi 2 3) ≃+ ℤ)"),
    st("t.n3_i3", "t", "table", "cu", "theorem t.n3_i3 :\n    X", [], { audit: "sorry" }),
    st("fam", "fam", "family", "cu", "theorem fam (i : ℤ) (h : i ≥ 2) :\n    Nonempty (Additive (SpherePi 1 i.toNat) ≃+ Unit)"),
    st("e1", "e1", "entry", "ms", "theorem e1 (k : Type*) :\n    Nonempty ((StablePi k 1 0).sections ≃+ ZMod 2)", ["AbSheaf", "StablePi"]),
    st("mr", "mr", "map_rule", "cu", "theorem mr :\n    Y", ["AtlasMap"]),
  ],
  skipped: [{ key: "t.n1_i0", item: "t", kind: "table", atlas: "cu", reason: "π_0 is not a group", category: "index" },
    { key: "open1", item: "open1", kind: "entry", atlas: "ms", reason: "the value is open", category: "open" }],
  placeholders: [
    { name: "StableStem", instance_of: [], statements: 2, items: {} },
    { name: "StableStem.group", instance_of: ["StableStem"], statements: 2, items: {} },
    { name: "C2Pi", instance_of: [], statements: 0, items: {} },
  ],
};

test("anchors have no dots, so they work as CSS selectors and fragment targets", () => {
  assert.equal(leanAnchor("toda_unstable_table.n3_i5"), "lean-toda_unstable_table-n3_i5");
  assert.equal(phAnchor("AbSheaf.sectionsGroup"), "ph-AbSheaf-sectionsGroup");
});

test("proof labels never claim more than the audit or the file says", () => {
  assert.equal(proofLabel({ proof: "sorry", audit: null }), "sorry");
  assert.equal(proofLabel({ proof: "sorry", audit: "sorry" }), "sorry (audited)");
  assert.equal(proofLabel({ proof: "edited", audit: null }), "proof edited, not audited");
  assert.equal(proofLabel({ proof: "edited", audit: "proved modulo placeholders" }), "proved modulo placeholders");
  assert.equal(proofLabel({ proof: "missing", audit: null }), "not in the Lean files");
  for (const p of ["sorry", "edited", "missing"]) assert.doesNotMatch(proofLabel({ proof: p, audit: null }), /^proved/);
});

test("statements and skips by item", () => {
  const { statements, skipped } = byItem(LN);
  assert.deepEqual(statements.t.map((s) => s.key), ["t.n2_i3", "t.n3_i3"]);
  assert.equal(skipped.open1[0].category, "open");
});

test("the representative prefers an entry, then a family, then the shortest of its kind", () => {
  assert.equal(representative(LN.statements.filter((s) => s.atlas === "ms")).key, "e1");
  assert.equal(representative(LN.statements.filter((s) => s.atlas === "cu")).key, "fam");
  assert.equal(representative(LN.statements.filter((s) => s.kind === "table")).key, "t.n3_i3");
  assert.equal(representative([]), null);
});

test("per atlas: kinds, placeholder-free statements, skipped items; rows group a table's cells", () => {
  assert.deepEqual(atlasSummary(LN, "cu"), { statements: 4, kinds: { table: 2, family: 1, map_rule: 1 }, mathlibOnly: 3, skipped: 1 });
  const rows = itemRows(LN, "cu", ["entry", "family", "rule", "table"]);
  assert.deepEqual(rows.map((r) => [r.item, r.statements.length, r.skipped]), [["fam", 1, 0], ["t", 2, 1]]);
});

test("instance placeholders fold into the placeholder whose group they give", () => {
  const rows = placeholderRows(LN);
  assert.deepEqual(rows.map((r) => r.name), ["StableStem", "C2Pi"]);
  assert.deepEqual(rows[0].companions.map((c) => c.name), ["StableStem.group"]);
});

test("placeholder docs: Lean's Unicode notation becomes TeX, names stay code", async () => {
  const { docTex, docParts } = await import("../lib/lean.mjs");
  assert.equal(docTex("S^{p,q} = S^{p-q}_s ∧ 𝔾ₘ^{∧q}"), "S^{p,q} = S^{p-q}_s \\wedge  \\mathbb{G}_{m}^{\\wedge q}");
  assert.equal(docTex("π^{C₂}_{s,w}"), "\\pi^{C_{2}}_{s,w}");
  assert.equal(docTex("πᵢ(Sⁿ)^∧_ℓ"), "\\pi_{i}(S^{n})^\\wedge_\\ell");
  assert.equal(docTex("𝐊^{MW}_n"), "\\mathbf{K}^{MW}_n");
  assert.equal(docTex("k"), "k");
  for (const code of ["Spec k", "name", "-1", "GW~(k)"]) assert.equal(docTex(code), null, code);
  assert.deepEqual(docParts("the `C₂`-equivariant stem over `Spec k`."),
    [["text", "the "], ["tex", "C_{2}", "C₂"], ["text", "-equivariant stem over "], ["code", "Spec k"], ["text", "."]]);
});
