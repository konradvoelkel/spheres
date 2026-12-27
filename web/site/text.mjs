// Plain text from labels with $math$: for <title>, descriptions, aria labels and the drawer.
import { htmlText } from "../assets/grid-core.js";

// A note in a tooltip: its $…$ in Unicode, the rest as written (plainLabel on the whole note made the entry id
// classical_stable_pi_51_two_primary into "classicalₛtableₚi₅1…": UX review 2026-12-07).
export const plainMath = (s) =>
  String(s)
    .replace(/\$([^$]*)\$/g, (m) => plainLabel(m))
    .replace(/`/g, "");

const UNI = [
  // \bar\kappa has a macron and keeps the space after it ("κ has order 8", it was "κhas": SEO audit 2026-12-09)
  [/\\bar\s*\\kappa(?![a-zA-Z])\s*/g, "κ\u0304 "],
  // whole commands first, so that \beta and \zeta are not read as \b + η (UX review 2026-12-06: "ℓ-completion … is -ℤℓ"
  // had lost its ⊗)
  ...[
    ["otimes", "⊗"],
    ["oplus", "⊕"],
    ["times", "×"],
    ["to", "→"],
    ["infty", "∞"],
    ["cong", "≅"],
    ["simeq", "≃"],
    ["zeta", "ζ"],
    ["theta", "θ"],
    ["beta", "β"],
    ["rho", "ρ"],
    ["Rightarrow", "⇒"],
    ["sum", "∑"],
    ["cup", "∪"],
    ["langle", "⟨"],
    ["rangle", "⟩"],
    ["Theta", "Θ"],
    ["iota", "ι"],
    ["alpha", "α"],
    ["gamma", "γ"],
    ["mu", "μ"],
    ["Sigma", "Σ"],
    ["Omega", "Ω"],
    ["Phi", "Φ"],
    // (SEO audit 2026-12-07: "ν∈π₃,₂𝟙" had become "νπ₃,₂𝟙", "ψᵏ" "ᵏ", "M²→⋯" "M²→")
    ["in", "∈"],
    ["psi", "ψ"],
    ["phi", "ϕ"],
    ["varphi", "φ"],
    ["lambda", "λ"],
    ["delta", "δ"],
    ["epsilon", "ϵ"],
    ["varepsilon", "ε"],
    ["omega", "ω"],
    ["chi", "χ"],
    ["xi", "ξ"],
    ["kappa", "κ"],
    ["Gamma", "Γ"],
    ["Delta", "Δ"],
    ["Lambda", "Λ"],
    ["Pi", "Π"],
    ["Psi", "Ψ"],
    ["cdots", "⋯"],
    ["ldots", "…"],
    ["dots", "…"],
    ["cdot", "⋅"],
    ["circ", "∘"],
    ["partial", "∂"],
    ["ast", "∗"],
    ["pm", "±"],
    ["subseteq", "⊆"],
    ["subset", "⊂"],
    ["setminus", "∖"],
    ["vee", "∨"],
    ["approx", "≈"],
    ["sim", "∼"],
    ["ne", "≠"],
    ["mid", "∣"],
    ["twoheadrightarrow", "↠"],
    ["hookrightarrow", "↪"],
    ["rightarrow", "→"],
    ["leftarrow", "←"],
    ["mapsto", "↦"],
    ["emptyset", "∅"],
  ].map(([c, u]) => [new RegExp(`\\\\${c}(?![a-zA-Z])\\s*`, "g"), u]),
  // the macros of katex-macros.json (SEO audit 2026-12-07: "$\KM_{n+2}/24$ inside …" lost its K, "a $\Gm$-torsor" its 𝔾ₘ)
  ...[
    ["KMW", "Kᴹᵂ"],
    ["KM", "Kᴹ"],
    ["GWsh", "GW"],
    ["GW", "GW"],
    ["W", "W"],
    ["Gm", "𝔾ₘ"],
  ].map(([c, u]) => [new RegExp(`\\\\${c}(?![a-zA-Z])`, "g"), u]),
  [/\\colon\s*/g, ": "],
  [/\\[,;: ]\s*/g, " "], // the spaces of a formula
  [/\\!/g, ""],
  [/\\mathbb\{A\}/g, "𝔸"],
  [/\\mathbb\{P\}/g, "ℙ"],
  [/\\mathbb\{G\}/g, "𝔾"],
  [/\\mathbb\{C\}/g, "ℂ"],
  [/\\mathbb\{R\}/g, "ℝ"],
  [/\\mathbb\{Z\}/g, "ℤ"],
  [/\\mathbb\{F\}/g, "𝔽"],
  [/\\mathbb\{H\}/g, "ℍ"],
  [/\\mathbb\{O\}/g, "𝕆"],
  [/\\smallsetminus\s*/g, "∖"],
  [/\\wedge\s*/g, "∧"],
  [/\\geq?(?![a-zA-Z])\s*/g, "≥"],
  [/\\leq?(?![a-zA-Z])\s*/g, "≤"],
  [/\\neq\s*/g, "≠"],
  [/\\frac\s*(?:\{([^{}]*)\}|(\w))\s*(?:\{([^{}]*)\}|(\w))/g, "$1$2/$3$4"],
  [/\\tau/g, "τ"],
  [/\\eta/g, "η"],
  [/\\pi/g, "π"],
  [/\\nu/g, "ν"],
  [/\\sigma/g, "σ"],
  [/\\ell/g, "ℓ"],
  [/\\operatorname\{([^}]*)\}(?=[()_])/g, "$1"],
  [/\\operatorname\{([^}]*)\}/g, "$1 "],
  [/\\math(?:rm|bf)\{([^}]*)\}/g, "$1"],
  [/\^1/g, "¹"],
  [/\^2/g, "²"],
  [/\^3/g, "³"],
  [/C_2/g, "C₂"],
  // an accent changes the object (σ̄ is not σ, F̄ is not F, π̂ is the completed group): a combining mark on the letter, once
  // every letter above is in Unicode (SEO audit 2026-12-16)
  ...[
    ["bar|overline", "\u0304"],
    ["hat|widehat", "\u0302"],
    ["tilde|widetilde", "\u0303"],
  ].map(([c, u]) => [new RegExp(`\\\\(?:${c})(?![a-zA-Z])\\s*(?:\\{\\s*(\\p{L})\\s*\\}|(\\p{L}))`, "gu"), `$1$2${u}`]),
  [/\\pmod\s*\{?(\w+)\}?/g, " (mod $1)"],
  [/\\bmod\s*/g, " mod "],
  [/\\equiv\s*/g, "≡ "],
];
/** Readable plain text from a label with $math$: for <title>, aria labels and the drawer. */
export const clip = (s, n) => (s.length <= n ? s : `${s.slice(0, s.lastIndexOf(" ", n - 1))}…`);
// Sub- and superscripts in Unicode where a character has one (π₃,₂, 𝔾ₘ, (ℙ¹)∧ⁿ); others stay as they are.
export const SUB = Object.fromEntries(
  [..."0123456789+-=()aeoxhklmnpstijruv"].map((c, i) => [c, [..."₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎ₐₑₒₓₕₖₗₘₙₚₛₜᵢⱼᵣᵤᵥ"][i]]),
);
export const SUP = Object.fromEntries(
  [..."0123456789+-=()niabcdekmts"].map((c, i) => [c, [..."⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁼⁽⁾ⁿⁱᵃᵇᶜᵈᵉᵏᵐᵗˢ"][i]]),
);
const PLAIN = new Map(); // the same few thousand labels are asked for again and again
export function plainLabel(md) {
  if (!PLAIN.has(md)) PLAIN.set(md, toPlain(md));
  return PLAIN.get(md);
}
/** The braces that are printed, as in $\{h_5n\}$, set aside until those that only group are gone. */
const keepBraces = (s) => s.replace(/\\\{/g, "\u0004").replace(/\\\}/g, "\u0005");
function toPlain(md) {
  let s = keepBraces(String(md))
    .replace(/\$/g, "")
    .replace(/\\mathbb\{1\}/g, "𝟙");
  for (const [re, to] of UNI) s = s.replace(re, to);
  // a script of several characters of which one has no Unicode form keeps its _ or ^, in parentheses, as in descText:
  // π^(C₂)₁₅,₁₂, not "πC₂₁₅,₁₂" (2026-12-16)
  s = s.replace(/([_^])(?:\{([^{}]*)\}|([^\s{}\\]))/g, (m, op, grp, one) => {
    const script = op === "_" ? SUB : SUP;
    const chars = [...(grp ?? one)];
    if (chars.length > 1 && !chars.every((ch) => script[ch] || /[\s,∧]/.test(ch))) return `${op}(${chars.join("")})`;
    return chars.map((ch) => script[ch] ?? ch).join("");
  });
  return s
    .replace(/\\[a-zA-Z]+/g, "")
    .replace(/[{}]/g, "")
    .replace(/\u0004/g, "{")
    .replace(/\u0005/g, "}")
    .replace(/\s+/g, " ")
    .trim();
}
/** Like plainLabel, for <title> and meta descriptions: keeps the group of a multi-character index, so that
 *  S^{2,1} and π_{n+1} stay what a reader would type (plainLabel gives S²,¹ and πₙ₊₁). */
export function metaText(md) {
  let s = keepBraces(String(md))
    // a space after a formula stays when its last command takes the spaces behind it ("ℝP^∞ — the")
    .replace(/\$([^$]*)\$(?=\s)/g, "$1\u0003")
    .replace(/\$/g, "")
    .replace(/\\mathbb\{1\}/g, "𝟙");
  for (const [re, to] of UNI) s = s.replace(re, to);
  s = s.replace(/\u0003/g, "");
  s = s
    .replace(/\\[a-zA-Z]+/g, "")
    .replace(/([_^])\{([^{}]*)\}/g, (m, op, x) =>
      [...x.trim()].length > 1 ? `${op}\u0001${x.trim()}\u0002` : op + x.trim(),
    );
  return s
    .replace(/[{}]/g, "")
    .replace(/[\u0001\u0004]/g, "{")
    .replace(/[\u0002\u0005]/g, "}")
    .replace(/\s+/g, " ")
    .trim();
}
/** For titles and meta descriptions, after metaText: no braces in a search result (SEO audit 2026-12-07, 197 had them).
 *  A group index goes to Unicode where each of its characters has one (π₃,₂, S²,¹, π₁₇₊ₖ; a smash power ∧ stays on the
 *  line: 𝔾_m∧³), else into parentheses (S^(n+σ)). */
export const descText = (s) =>
  s
    .replace(/([_^])\{([^{}]*)\}/g, (m, op, x) => {
      const t = op === "_" ? SUB : SUP;
      return [...x].every((ch) => t[ch] || ch === "," || ch === "∧")
        ? [...x].map((ch) => t[ch] || ch).join("")
        : `${op}(${x})`;
    })
    // an index of one character without braces: G_2, S^2
    .replace(/([_^])([0-9A-Za-z*])(?![0-9A-Za-z])/g, (m, op, x) => (op === "_" ? SUB : SUP)[x] ?? m)
    .replace(/[{}]/g, "");
/** The scripts descText leaves (π^(C₂)₁₅,₁₂, S^(n+σ), K_M), written with <sup> and <sub>: for escaped text in a heading,
 *  where there is room for them. */
export const scriptsHtml = (s) =>
  s.replace(/([_^])(?:\(((?:[^()]|\([^()]*\))*)\)|([0-9A-Za-z*∞∧]))/g, (m, op, group, one) => {
    const t = op === "_" ? "sub" : "sup";
    return `<${t}>${group ?? one}</${t}>`;
  });
/** Plain <sub>/<sup> in a page's HTML (π<sub>17</sub>(S<sup>10</sup>) on the group pages) with TeX's _ and ^ before them in
 *  hidden <u class="tx"> (style.css), as plainmath.mjs writes its formulas: extracted text reads π_{17}(S^{10}), not
 *  "π17(S10)" (SEO audit 2026-12-07). A script that already starts with such a mark is left alone. */
const scriptMark = (op, x) =>
  [...htmlText(x).replace(/&[a-z#0-9]+;/g, "x")].length > 1
    ? `<u class="tx">${op}{</u>${x}<u class="tx">}</u>`
    : `<u class="tx">${op}</u>${x}`;
export const markScripts = (html) =>
  html.replace(
    /<(sub|sup)>(?!<u)([\s\S]*?)<\/\1>/g,
    (m, t, x) => `<${t}>${scriptMark(t === "sub" ? "_" : "^", x)}</${t}>`,
  );

export const cap = (s) => s.charAt(0).toUpperCase() + s.slice(1);

export const plural = (n, one, many = `${one}s`) => `${n} ${n === 1 ? one : many}`;

export const sizeText = (n) =>
  n >= 1048576 ? `${(n / 1048576).toFixed(1)} MB` : `${Math.max(1, Math.round(n / 1024))} kB`;
export const fmtN = (n) => n.toLocaleString("en");

export const lcFirst = (t) => t.replace(/^(The|A|An) /, (m) => m.toLowerCase());

/** As many whole sentences as fit in `max` characters ("" if the first does not). */
export const sentencesFit = (text, max) => {
  let out = "";
  for (const x of text.split(/(?<=[.!?])\s+(?=[\p{Lu}\d])/u)) {
    const next = out ? `${out} ${x}` : x;
    if (next.length > max) break;
    out = next;
  }
  return out;
};

/** `s` with every match of `re` removed, again and again until no match is left. */
export function untilStable(s, re) {
  for (let prev = null; prev !== s;) {
    prev = s;
    s = s.replace(re, "");
  }
  return s;
}
