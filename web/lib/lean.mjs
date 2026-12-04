// The Lean track as the site shows it: pure helpers over build/lean.json (scripts/atlas/lean_report.py).
// No HTML here except anchors; web/build.mjs renders.

/** Anchor of a statement on its item page (dots in table-cell keys would need escaping in selectors). */
export const leanAnchor = (key) => `lean-${key.replace(/\./g, "-")}`;
/** Anchor of a placeholder's row on /lean/. */
export const phAnchor = (name) => `ph-${name.replace(/\./g, "-")}`;

export const KIND_ORDER = ["entry", "family", "rule", "table", "map_rule"];
export const KIND_WORDS = { entry: ["entry", "entries"], family: ["family", "families"], rule: ["rule", "rules"],
  table: ["table cell", "table cells"], map_rule: ["map rule", "map rules"] };

/** Statements and skipped items by item id. */
export function byItem(LN) {
  const statements = {}, skipped = {};
  for (const s of LN.statements) (statements[s.item] ??= []).push(s);
  for (const s of LN.skipped) (skipped[s.item] ??= []).push(s);
  return { statements, skipped };
}

/**
 * What is known of a statement's proof, without claiming more: the audit's classification where the
 * audit ran on it, otherwise what the file holds below ATLAS-PROOF.
 */
export function proofLabel(s) {
  if (s.audit) return s.audit === "sorry" ? "sorry (audited)" : s.audit;
  if (s.proof === "sorry") return "sorry";
  if (s.proof === "edited") return "proof edited, not audited";
  return "not in the Lean files";
}

/** One statement to show for an atlas: an entry, else a family, a rule, a table cell; the shortest of its kind. */
export function representative(statements) {
  for (const k of KIND_ORDER) {
    const ss = statements.filter((s) => s.kind === k);
    if (ss.length) return ss.reduce((a, b) => (b.head.length < a.head.length ? b : a));
  }
  return null;
}

/** Per atlas: statements by kind, how many need no placeholder, how many items were skipped. */
export function atlasSummary(LN, atlasId) {
  const ss = LN.statements.filter((s) => s.atlas === atlasId);
  const kinds = {};
  for (const s of ss) kinds[s.kind] = (kinds[s.kind] || 0) + 1;
  return {
    statements: ss.length,
    kinds,
    mathlibOnly: ss.filter((s) => !s.needs.length).length,
    skipped: LN.skipped.filter((s) => s.atlas === atlasId).length,
  };
}

/** Rows of an atlas's stub list: one per item (a table's cells together), in kind order, then by id. */
export function itemRows(LN, atlasId, kinds = KIND_ORDER) {
  const rows = new Map();
  for (const s of LN.statements) {
    if (s.atlas !== atlasId || !kinds.includes(s.kind)) continue;
    const r = rows.get(s.item) || { item: s.item, kind: s.kind, statements: [], files: new Set(), needs: new Set(), skipped: 0 };
    r.statements.push(s);
    r.files.add(s.file);
    s.needs.forEach((n) => r.needs.add(n));
    rows.set(s.item, r);
  }
  for (const s of LN.skipped) {
    if (s.atlas !== atlasId || !kinds.includes(s.kind) || !rows.has(s.item)) continue;
    rows.get(s.item).skipped += 1;
  }
  return [...rows.values()].sort((a, b) => KIND_ORDER.indexOf(a.kind) - KIND_ORDER.indexOf(b.kind) || a.item.localeCompare(b.item));
}

/** The placeholders that are not only a group structure for another one, with those folded in. */
export function placeholderRows(LN) {
  const companions = {};
  for (const p of LN.placeholders) for (const of of p.instance_of) (companions[of] ??= []).push(p);
  return LN.placeholders.filter((p) => !p.instance_of.length).map((p) => ({ ...p, companions: companions[p.name] || [] }));
}
