// The links of a cell along the maps to other atlases, with what is known of the map there.
import { mergePrimes } from "../assets/grid-core.js";
import { strongest } from "../lib/map-props.mjs";
import { esc, tex } from "../lib/md.mjs";
import { plainLabel, plural } from "./text.mjs";
import { V } from "./bundle.mjs";
import { atlasTag, baseLabel, cellUrl, itemUrl, kindOf, titlePlain } from "./links.mjs";
import { afterText, propLabel, propWords } from "./badges.mjs";
import { locMark } from "./console.mjs";
import { mainRef } from "./templates.mjs";

// The strongest statements about the map, each with the work that proves it; weaker ones and further sources wait behind a
// fold, as in the drawer (web/lib/map-props.mjs). Rules that differ only in the completion prime share one clause
// (grid-core.js mergePrimes): "an isomorphism (after p-completion), for p = 2, 3, 5, 7".
function propsText(props) {
  const { main, more } = strongest(props, afterText);
  const title = (by) => {
    const [, it] = kindOf(by);
    return it ? titlePlain(it) : by;
  };
  const link = (by, text) =>
    `<a href="${itemUrl(by)}" title="${esc(`${title(by)} (${by})`)}">${esc(text ?? mainRef(kindOf(by)[1]) ?? title(by))}</a>`;
  const words = (ps) =>
    mergePrimes(
      ps.map((p) => [propWords(p), p.by]),
      title,
    )
      .map((e) =>
        e.primes
          ? `${esc(e.what)}, for p = ${e.primes.map(([p, by]) => link(by, String(p))).join(", ")}`
          : `${esc(e.what)} (${link(e.by)})`,
      )
      .join("; ");
  return (
    `<span class="legend">— ${words(main)}</span>` +
    (more.length
      ? ` <details class="more-sources"><summary>${plural(more.length, "more statement")}</summary>${words(more)}</details>`
      : "")
  );
}

/** What the maps say about a cell: one line per map, atlas, base and what is recorded about the map, naming every cell
 *  it reaches there; cells with the same value share it ("π₆₂(S¹), π₆₅(S⁴), … = 0"). SEO audit 2026-12-07: one line per
 *  cell, each repeating four rules for p = 2, 3, 5, 7, made 55 % of the text of π₆₁ˢ's page. A localized value carries
 *  its mark, as in the drawer ("⊗ℚ 0", "∧₃ ℤ/3"). As in the drawer, the links about whose map nothing is recorded wait
 *  behind a fold. */
export function linksHtml(links, where) {
  // a value that needs more of the field than the base it is read on gives
  const dagger = (x) => {
    if (!x.requires) return "";
    const needs = x.requires.map((r) => plainLabel(V.requirements.find((q) => q.id === r).label)).join(", ");
    return `<sup title="only with: ${esc(needs)}">†</sup>`;
  };
  if (!links || !links.length) return "<p>No link to another atlas carries a value or a recorded property yet.</p>";
  // On /open/ the values are plain Unicode text (ℤ/32⊕ℤ/4⊕…): 1,300 such lines in KaTeX's markup were half of the
  // page and took it over the 2 MB a page may have (2026-12-07, after the first-stem families).
  const fm =
    where === "open" ? (s) => `<span class="plain-math">${esc(plainLabel(s))}</span>` : (s) => tex(s, false, where);
  const groups = new Map();
  for (const l of links) {
    const k = JSON.stringify([
      l.dir,
      l.label,
      l.atlas,
      l.at_base || null,
      (l.props || []).map((p) => [p.by, propLabel(p), afterText(p)]),
    ]);
    if (!groups.has(k)) groups.set(k, []);
    groups.get(k).push(l);
  }
  const line = (ls) => {
    const l = ls[0];
    const arrow = l.dir === "out" ? "→" : "←";
    const base = l.at_base ? ` (over ${baseLabel(l.at_base)})` : "";
    const byVal = new Map();
    for (const x of ls) {
      const v = JSON.stringify([x.value || "", locMark(x.value_localization)?.m || "", x.requires || []]);
      if (!byVal.has(v)) byVal.set(v, []);
      byVal.get(v).push(x);
    }
    const valueOf = (x) => {
      // the mark, unless the value says it already (K^{(1)}_{63}⊗ℚ)
      const lm = /\\otimes\s*\\mathbb\{Q\}/.test(x.value) ? null : locMark(x.value_localization);
      return (
        " = " +
        (lm
          ? `<span class="legend" title="${esc(lm.w)}">${lm.k === "rationalization" ? "⊗ℚ" : esc(lm.m)}</span> `
          : "") +
        `${fm(x.value)}` +
        dagger(x)
      );
    };
    const cells = [...byVal.values()]
      .map(
        (xs) =>
          xs
            .map((x) => `<a href="${cellUrl(x.atlas, x.page, x.target, x.source)}">${esc(plainLabel(x.group_tex))}</a>`)
            .join(", ") + (xs[0].value ? valueOf(xs[0]) : ""),
      )
      .join("; ");
    return (
      `<li>${arrow} <strong>${esc(plainLabel(l.label))}</strong>${base}, <span class="legend">in ` +
      `${atlasTag(l.atlas)}</span>: ${cells}` +
      `${l.props?.length ? ` ${propsText(l.props)}` : ""}</li>`
    );
  };
  const gs = [...groups.values()];
  const known = gs.filter((ls) => ls[0].props?.length);
  const bare = gs.filter((ls) => !ls[0].props?.length);
  const nBare = bare.reduce((n, ls) => n + ls.length, 0);
  return (
    (known.length ? `<ul class="links">${known.map(line).join("")}</ul>` : "") +
    (bare.length
      ? `<details class="more"><summary>${known.length ? "And " : ""}${plural(nBare, "link")} about whose map ` +
        `nothing is recorded</summary><ul class="links">${bare.map(line).join("")}</ul></details>`
      : "")
  );
}
