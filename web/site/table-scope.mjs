// Which groups a table holds, in words: for its page's answer and for its description in search results.
import { isSphereAtlas } from "../lib/signs.mjs";
import { minus } from "./about-values.mjs";
import { atlases } from "./bundle.mjs";
import { plainLabel } from "./text.mjs";

/** The Lie group of a cell of SU(n), SO(n), Sp(n) or the exceptional groups, or the spectrum: "SO(10)", "G₂", "tmf". */
export const groupName = (c) => plainLabel(c.group_tex.replace(/^.*?\}\((.*)\)$/, "$1"));
/** One cell for each Lie group or spectrum of a table, in the order of their numbers (`t`: the index that holds it). */
export const byRow = (cs, t) =>
  [...new Map(cs.map((c) => [c.target[t], c])).values()].sort((x, y) => x.target[t] - y.target[t]);
/** "G₂", "G₂ and F₄", "SO(10) to SO(16)". */
const listed = (xs) => (xs.length > 2 ? `${xs[0]} to ${xs.at(-1)}` : xs.join(" and "));
/** ", for n from 1 to 8 and stems k from −1 to 11"; "" for a table with more indices. */
export function tableScope(t) {
  const a = atlases[t.atlas];
  const cs = t.cells_rendered;
  const sk = a.source_keys;
  const tk = a.target_keys;
  const span = (v, xs) => {
    const lo = Math.min(...xs);
    const hi = Math.max(...xs);
    return lo === hi ? `${v} = ${minus(lo)}` : `${v} from ${minus(lo)} to ${minus(hi)}`;
  };
  if (!cs.length) return "";
  return !isSphereAtlas(t.atlas)
    ? `, for ${listed(byRow(cs, tk[0]).map(groupName))}, in ${span(
        `degree ${sk[0] === "a" ? "i" : sk[0]}`,
        cs.map((c) => (sk[0] === "a" ? c.source.a - c.source.b : c.source[sk[0]])), // the split groups are indexed by (a, b), i = a − b
      )}`
    : sk.length === 1 && tk.length === 1
      ? `, for ${span(
          tk[0],
          cs.map((c) => c.target[tk[0]]),
        )} and stems ${span(
          "k",
          cs.map((c) => c.source[sk[0]] - c.target[tk[0]]),
        )}`
      : sk.length === 1 && !tk.length
        ? `, in stems ${span(
            sk[0],
            cs.map((c) => c.source[sk[0]]),
          )}`
        : "";
}
