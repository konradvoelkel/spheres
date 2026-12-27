// Parts of an item page: value, bounds, base, related items.
import { esc, inline, tex } from "../lib/md.mjs";
import { boundsLine, orderText } from "../assets/grid-core.js";
import { templateTex, templateText } from "../lib/raw-formula.mjs";
import { B, bases, V } from "./bundle.mjs";
import { metaText } from "./text.mjs";
import { atlasWords, baseLabel, itemLink } from "./links.mjs";
import { locMark } from "./console.mjs";

// ---------- item pages ----------
/** The value in display math with its extension, generators and bounds; `inAnswer`: the answer sentence above gives
 *  the value and its bounds, so only the extension and the generators follow. */
export function valueBlock(it, rendered, inAnswer = false) {
  const v = it.value;
  let out = inAnswer ? "" : `<div class="value">${tex(rendered.latex, true, `value ${it.id}`)}</div>`;
  if (v.extension) {
    const x = v.extension;
    out +=
      `<p>Extension: subobject ${tex(x.sub, false, it.id)}, quotient ${tex(x.quotient, false, it.id)}` +
      (x.central !== undefined ? `, ${x.central ? "central" : "not central"}` : "") +
      `${x.split ? `, split: ${x.split}` : ""}.${x.note ? ` ${inline(x.note, it.id)}` : ""}</p>`;
  }
  if (v.generators?.length)
    out +=
      "<p>Generators: " +
      v.generators.map((g) => tex(g.latex, false, it.id) + (g.note ? ` (${inline(g.note, it.id)})` : "")).join(", ") +
      "</p>";
  if (v.bounds && !inAnswer) out += `<p>Known: ${boundsHtml(v.bounds, it.id)}</p>`;
  return out;
}
/** "contains ℤ/24; surjects onto ℤ/2 — note" for a value's bounds; a family's templates are shown as written, its note with
 *  the parameters as letters. */
export function boundsHtml(b, where, template = false, extra = []) {
  const f = (x) => {
    const formula = template ? templateTex(x) : x;
    return formula === null ? `<code>${esc(x)}</code>` : tex(formula, false, where);
  };
  return boundsLine(
    !!b.nonzero,
    [
      ...extra,
      ...(b.contains || []).map((x) => `contains ${f(x)}`),
      ...(b.surjects_onto || []).map((x) => `surjects onto ${f(x)}`),
      ...(b.order ? [inline(orderText(b.order), where)] : []),
    ],
    b.note ? inline(template ? templateText(b.note) : b.note, where) : null,
    b.note,
  );
}
export function baseFacts(it) {
  const req = it.base.requires || [];
  const loc = it.localization || bases[it.base.id]?.localization;
  const lm = locMark(loc);
  return (
    `${baseLabel(it.base.id)}` +
    (req.length
      ? `, with ${req.map((r) => inline(V.requirements.find((x) => x.id === r).label, it.id)).join(", ")}`
      : "") +
    (lm ? `; <strong>localized</strong>: ${esc(lm.w)}${loc.note ? ` (${inline(loc.note, it.id)})` : ""}` : "")
  );
}
export function relatedList(it) {
  const parts = [];
  for (const d of it.derived_from || []) {
    const id = d.entry || d.family || d.rule || d.table;
    parts.push(`derived from ${itemLink(id)} by ${esc(d.via)}`);
  }
  for (const c of it.conditional_on || []) parts.push(`conditional on ${itemLink(c)}`);
  if (it.supersedes) parts.push(`supersedes ${itemLink(it.supersedes)}`);
  return parts.length ? `<ul>${parts.map((x) => `<li>${x}</li>`).join("")}</ul>` : "";
}
// Titles and descriptions of item pages. Two items of the same title (one rule in two atlases) get their atlas.
const titleCount = {};
for (const it of [...B.entries, ...B.families, ...B.rules, ...B.tables])
  titleCount[metaText(it.title)] = (titleCount[metaText(it.title)] || 0) + 1;
export const itemTitle = (it) =>
  metaText(it.title) + (titleCount[metaText(it.title)] > 1 ? ` (${atlasWords(it.atlas)})` : "");

/** "Also written pi_{9,5}(S^{6,3})": the plain-text spelling of the group, as it is typed into a search box (SEO
 *  report 2026-12-09). */
export const alsoWritten = (...forms) =>
  `<p class="legend also-written">Also written ${forms.map((f) => `<code>${esc(f)}</code>`).join(", ")}.</p>`;
