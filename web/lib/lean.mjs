// The Lean track as the site shows it: pure helpers over build/lean.json (scripts/atlas/lean_report.py).
// No HTML here except anchors; web/build.mjs renders.

/** Anchor of a statement on its item page (dots in table-cell keys would need escaping in selectors). */
export const leanAnchor = (key) => `lean-${key.replace(/\./g, "-")}`;
/** Anchor of a definition or lemma of the non-generated adapter (TauCeti.lean) on the page that shows it. */
export const companionAnchor = (name) => `lean-companion-${name.replace(/[.']/g, "-")}`;

export const leanDefAnchor = (name) => `lean-def-${name.replace(/[.']/g, "-")}`;
/** Anchor of a placeholder's row on /lean/. */
export const phAnchor = (name) => `ph-${name.replace(/\./g, "-")}`;

export const KIND_ORDER = ["entry", "family", "rule", "table", "map_rule"];
export const KIND_WORDS = { entry: ["entry", "entries"], family: ["family", "families"], rule: ["rule", "rules"],
  table: ["table cell", "table cells"], map_rule: ["map rule", "map rules"] };

/** Statements and skipped items by item id. */
export function byItem(LN) {
  const statements = {}, skipped = {}, companions = {};
  for (const s of LN.statements) (statements[s.item] ??= []).push(s);
  for (const s of LN.skipped) (skipped[s.item] ??= []).push(s);
  for (const c of LN.companions || []) for (const id of c.items) (companions[id] ??= []).push(c);
  return { statements, skipped, companions };
}

/**
 * What is known of a statement's proof, without claiming more: the audit's classification where the
 * audit ran on it, otherwise what the file holds below ATLAS-PROOF.
 */
// A `sorry` is "proof not yet formalized" everywhere (Konrad, 2026-12-07): "not proved yet (sorry)" beside "proved in
// the literature" read as a contradiction (SEO audit 2026-12-07: 208 rows on /lean/).
export function proofLabel(s) {
  if (s.audit) return s.audit === "sorry" ? "proof not yet formalized" : s.audit;
  if (s.proof === "sorry") return "proof not yet formalized";
  if (s.proof === "edited") return "proof edited, not audited";
  return "not in the Lean files";
}

/** The few words a table cell's Lean link says: whether its statement is proved. They name Lean, since text extracted
 * from a table loses the column header and "not proved yet" beside a value would read as an open problem (SEO audit
 * 2026-12-07; Konrad: "not yet formalized"). */
export function proofShort(s) {
  return s.audit === "proved" ? "✓ proved in Lean" : proofLabel(s);
}

/**
 * The statements the audit counts as proved, grouped by atlas item in file order (Konrad, 2026-12-07: all that is
 * proved in one place). Only the audit's word counts: an edited proof without an audit is not listed.
 */
export const PROVED_KINDS = [["proved", "Proved"], ["proved modulo placeholders", "Proved modulo placeholders"]];
export function provedRows(LN) {
  return PROVED_KINDS.map(([audit, head]) => {
    const statements = LN.statements.filter((s) => s.audit === audit);
    return { audit, head, statements, items: Object.entries(Object.groupBy(statements, (s) => s.item)) };
  });
}

/** A declaration's name after its item, e.g. `n1_i1` for `AtlasOfSpheres.ClassicalUnstable.toda_unstable_table.n1_i1`. */
export function shortDecl(decl, item) {
  const i = decl.lastIndexOf(`.${item}.`);
  return i < 0 ? decl : decl.slice(i + item.length + 2);
}

/** The Lean text of a statement: the generated head and the proof below ATLAS-PROOF as the file holds it. */
export function stmtCode(s, withDoc) {
  const proof = s.proof === "edited" && s.proof_text ? s.proof_text : s.proof === "sorry" ? "  sorry" : "  …";
  return `${withDoc && s.doc ? `${s.doc}\n` : ""}${s.head} := by\n${proof}`;
}

/** Escaped Lean text with the adapter's names (`names`) linked to their definition: on the same page, or on the page
 *  `page` (the glossary on /lean/, which item pages link instead of repeating it). */
export function linkDecls(html, names, page = "") {
  if (!names?.length) return html;
  const alt = [...names].sort((a, b) => b.length - a.length).map((n) => n.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")).join("|");
  return html.replace(new RegExp(`(?<![\\p{L}\\p{N}_.'])(${alt})(?![\\p{L}\\p{N}_'])`, "gu"), (n) => `<a href="${page}#${leanDefAnchor(n)}">${n}</a>`);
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

// ---- placeholder doc strings: Lean's Unicode notation in backticks, rendered as math where it is math ----
const SUB = { "₀": "0", "₁": "1", "₂": "2", "₃": "3", "₄": "4", "₅": "5", "₆": "6", "₇": "7", "₈": "8", "₉": "9",
  "ₐ": "a", "ₑ": "e", "ₒ": "o", "ₓ": "x", "ₕ": "h", "ₖ": "k", "ₗ": "l", "ₘ": "m", "ₙ": "n", "ₚ": "p", "ₛ": "s", "ₜ": "t",
  "ᵢ": "i", "ⱼ": "j" };
const SUP = { "⁰": "0", "¹": "1", "²": "2", "³": "3", "⁴": "4", "⁵": "5", "⁶": "6", "⁷": "7", "⁸": "8", "⁹": "9", "ⁿ": "n", "ⁱ": "i" };
const SYM = { "∧": "\\wedge ", "⊗": "\\otimes ", "→": "\\to ", "π": "\\pi ", "ℓ": "\\ell ", "ℤ": "\\mathbb{Z}", "ℙ": "\\mathbb{P}",
  "ℚ": "\\mathbb{Q}", "ℝ": "\\mathbb{R}", "ℂ": "\\mathbb{C}", "ℕ": "\\mathbb{N}", "𝟙": "\\mathbf{1}", "≥": "\\geq ", "≤": "\\leq ",
  "≃": "\\simeq ", "×": "\\times " };
const MATHY = /[\^_\\∧⊗→πℓℤℙℚℝℂℕ𝟙≃₀-₉ₐ-ₜᵢⱼ⁰-⁹¹²³ⁿⁱ]|[\u{1D400}-\u{1D419}\u{1D538}-\u{1D551}]/u;

/** A backticked span of a placeholder doc as TeX, or null where it is code (a name, `Spec k`). One letter is math. */
export function docTex(span) {
  if (!MATHY.test(span) && !/^[A-Za-z]$/.test(span)) return null;
  if (/[~`$]/.test(span)) return null;
  let out = "";
  const chars = [...span];
  for (let i = 0; i < chars.length; i++) {
    const ch = chars[i];
    const cp = ch.codePointAt(0);
    if (SUB[ch] || SUP[ch]) {   // a run of sub- or superscripts is one group
      const map = SUB[ch] ? SUB : SUP;
      let run = "";
      while (i < chars.length && map[chars[i]]) run += map[chars[i++]];
      i--;
      out += `${map === SUB ? "_" : "^"}{${run}}`;
    } else if (SYM[ch]) out += SYM[ch];
    else if (cp >= 0x1d400 && cp <= 0x1d419) out += `\\mathbf{${String.fromCharCode(65 + cp - 0x1d400)}}`;
    else if (cp >= 0x1d538 && cp <= 0x1d551) out += `\\mathbb{${String.fromCharCode(65 + cp - 0x1d538)}}`;
    else if (cp > 0x7f && ch !== "'") return null;   // anything else non-ASCII: leave it as code
    else out += ch;
  }
  return out.replace(/ +([_^}),\]])/g, "$1").trim();
}

/** A placeholder doc cut into ["text", s], ["tex", s, original] and ["code", s] parts. */
export function docParts(doc) {
  const out = [];
  const re = /`([^`]+)`/g;
  let last = 0;
  for (const m of String(doc ?? "").matchAll(re)) {
    if (m.index > last) out.push(["text", doc.slice(last, m.index)]);
    const t = docTex(m[1]);
    out.push(t === null ? ["code", m[1]] : ["tex", t, m[1]]);
    last = m.index + m[0].length;
  }
  if (last < String(doc ?? "").length) out.push(["text", String(doc).slice(last)]);
  return out;
}
