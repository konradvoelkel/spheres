// Simple inline formulas as plain HTML in KaTeX's fonts (M10 "pages of sane size", Konrad 2026-12-06).
// KaTeX's markup for ℤ/2 ⊕ ℤ/24 is about 2 kB (positioned spans for the look, MathML for screen readers); the grids
// have thousands of such values, and that markup was two thirds of every atlas page. This module writes the same
// characters in the same fonts (the classes of katex.min.css: mathnormal, mathbb, mathbf, amsrm), TeX's spacing
// between atoms as empty spans, and sub- and superscripts as <sub>/<sup> (style.css, ".katex.ktx").
//
// It reads a small part of LaTeX: letters, digits, the operators and relations of group values and indices, Greek
// letters, \mathbb \mathbf \mathrm \operatorname, groups, sub- and superscripts, primes, \bar \tilde \hat over one letter,
// \pmod \bmod, \, \; \quad. Anything else (\frac, \text, \colon, a bar over two letters, ...) returns null, and the caller renders it with KaTeX.
// plainTex(src) returns { html, shape } or null; shape is the formula's structure as compareShape() writes it for
// KaTeX's MathML, so that md.mjs can check every plain formula against KaTeX and fall back on any difference.

import katex from "katex";
import { htmlText } from "../assets/grid-core.js";

// The italic correction KaTeX adds after a math-italic letter (margin-right, e.g. 0.13889em after F), as KaTeX writes it;
// a subscript right after the letter is pulled back by it.
const italicCache = new Map();
function italic(ch, src) {
  if (!italicCache.has(ch)) {
    const m = /class="mord mathnormal" style="margin-right:([0-9.]+)em;?"/.exec(katex.renderToString(src));
    italicCache.set(ch, m ? m[1] : null);
  }
  return italicCache.get(ch);
}
const italicSpan = (ch, src) => {
  const ic = italic(ch, src);
  return {
    html: `<span class="mathnormal"${ic ? ` style="margin-right:${ic}em"` : ""}>${ch}</span>`,
    ic: ic ? Number(ic) : 0,
  };
};
/** An accent over one letter: its place in KaTeX's own layout, as the distance from the end of the letter and the rise, in em. */
const ACCENTS = { bar: "ˉ", tilde: "~", hat: "^" };
const accentCache = new Map();
function accentAt(name, src) {
  const key = `${name} ${src}`;
  if (!accentCache.has(key)) {
    const [letter] = symbolsOf(src);
    const markup = katex.renderToString(`\\${name}{${src}}`);
    const at =
      /<span style="top:(-?[\d.]+)em;?"><span class="pstrut" style="height:([\d.]+)em;?"><\/span><span class="accent-body" style="left:(-?[\d.]+)em;?">/.exec(
        markup,
      );
    accentCache.set(
      key,
      at && letter
        ? {
            left: +(Number(at[3]) - (letter.width + letter.italic) / 2).toFixed(4),
            top: +(Number(at[1]) + Number(at[2])).toFixed(4),
          }
        : null,
    );
  }
  return accentCache.get(key);
}
/** The characters of a formula with their measures, from KaTeX's tree. */
function symbolsOf(src) {
  const out = [];
  const visit = (n) => (n.text && n.width !== undefined ? out.push(n) : (n.children ?? []).forEach(visit));
  visit(katex.__renderToDomTree(src, { output: "html" }));
  return out;
}
// A script's plain-text form for text extracted from the page (search engines, readers' copy and paste; SEO audit
// 2026-12-07: π_{61}^s = 0 came out as "πs61=0"): TeX's "_" or "^" before it, braces around more than one character,
// in visually hidden <u> elements (style.css ".ktx u"; short, since /open/ has thousands of scripts). Screen readers read
// them too, as a reader of TeX would: "π underscore 61".
const TX = (t) => `<u>${t}</u>`;
const mark = (op, inner) =>
  [...htmlText(inner).replace(/&[a-z#0-9]+;/g, "x")].length > 1
    ? `${TX(`${op}{`)}${inner}${TX("}")}`
    : `${TX(op)}${inner}`;
// scripts are set at 0.7 of the size around them (style.css): a length of the outer size in their own em
const inScript = (em) => +(em / 0.7).toFixed(4);

// [character, atom class, font]: font "i" math italic (KaTeX_Math), "n" upright (KaTeX_Main), "a" KaTeX_AMS
const SYM = {
  infty: ["∞", "ord", "n"],
  ell: ["ℓ", "ord", "n"],
  emptyset: ["∅", "ord", "n"],
  partial: ["∂", "ord", "n"],
  oplus: ["⊕", "bin", "n"],
  otimes: ["⊗", "bin", "n"],
  times: ["×", "bin", "n"],
  cdot: ["⋅", "bin", "n"],
  wedge: ["∧", "bin", "n"],
  vee: ["∨", "bin", "n"],
  setminus: ["∖", "bin", "n"],
  smallsetminus: ["∖", "bin", "a"],
  circ: ["∘", "bin", "n"],
  pm: ["±", "bin", "n"],
  to: ["→", "rel", "n"],
  rightarrow: ["→", "rel", "n"],
  leftarrow: ["←", "rel", "n"],
  gets: ["←", "rel", "n"],
  cong: ["≅", "rel", "n"],
  simeq: ["≃", "rel", "n"],
  le: ["≤", "rel", "n"],
  leq: ["≤", "rel", "n"],
  ge: ["≥", "rel", "n"],
  geq: ["≥", "rel", "n"],
  equiv: ["≡", "rel", "n"],
  sim: ["∼", "rel", "n"],
  approx: ["≈", "rel", "n"],
  in: ["∈", "rel", "n"],
  subset: ["⊂", "rel", "n"],
  subseteq: ["⊆", "rel", "n"],
  neq: ["≠", "rel", "n"],
  ne: ["≠", "rel", "n"],
  twoheadrightarrow: ["↠", "rel", "a"],
  mid: ["∣", "rel", "n"],
  nmid: ["∤", "rel", "a"],
  langle: ["⟨", "open", "n"],
  rangle: ["⟩", "close", "n"],
  "{": ["{", "open", "n"],
  "}": ["}", "close", "n"],
};
const GREEK = {
  alpha: "α",
  beta: "β",
  gamma: "γ",
  delta: "δ",
  epsilon: "ϵ",
  varepsilon: "ε",
  zeta: "ζ",
  eta: "η",
  theta: "θ",
  iota: "ι",
  kappa: "κ",
  lambda: "λ",
  mu: "μ",
  nu: "ν",
  xi: "ξ",
  pi: "π",
  rho: "ρ",
  sigma: "σ",
  tau: "τ",
  upsilon: "υ",
  phi: "ϕ",
  varphi: "φ",
  chi: "χ",
  psi: "ψ",
  omega: "ω",
};
for (const [k, c] of Object.entries(GREEK)) SYM[k] = [c, "ord", "i"];
for (const [k, c] of Object.entries({
  Gamma: "Γ",
  Delta: "Δ",
  Theta: "Θ",
  Lambda: "Λ",
  Xi: "Ξ",
  Pi: "Π",
  Sigma: "Σ",
  Upsilon: "Υ",
  Phi: "Φ",
  Psi: "Ψ",
  Omega: "Ω",
}))
  SYM[k] = [c, "ord", "n"];
// single characters: class and the character shown
const CHAR = {
  "+": ["bin", "+"],
  "-": ["bin", "−"],
  "*": ["bin", "∗"],
  "=": ["rel", "="],
  "<": ["rel", "<"],
  ">": ["rel", ">"],
  ":": ["rel", ":"],
  "(": ["open", "("],
  "[": ["open", "["],
  ")": ["close", ")"],
  "]": ["close", "]"],
  ",": ["punct", ","],
  ";": ["punct", ";"],
  "/": ["ord", "/"],
  ".": ["ord", "."],
  "|": ["ord", "∣"],
  "!": ["close", "!"],
  "?": ["close", "?"],
};
// explicit spaces: spacer class
const SPACE = { ",": "s1", ":": "s2", ";": "s3", "!": "sn", quad: "s4", qquad: "s5" };
// TeX's spacing between atoms (TeXbook ch. 18): 1 thin, 2 medium, 3 thick; negative: only in display and text style
const ORDER = ["ord", "op", "bin", "rel", "open", "close", "punct"];
const TABLE = [
  [0, 1, -2, -3, 0, 0, 0],
  [1, 1, 0, -3, 0, 0, 0],
  [-2, -2, 0, 0, -2, 0, 0],
  [-3, -3, 0, 0, -3, 0, 0],
  [0, 0, 0, 0, 0, 0, 0],
  [0, 1, -2, -3, 0, 0, 0],
  [-1, -1, 0, -1, -1, -1, -1],
];
const SPACER = ["", "s1", "s2", "s3"];

const escHtml = (s) => s.replace(/[&<>]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;" })[c]);

class Unsupported extends Error {}
const no = () => {
  throw new Unsupported();
};

function tokens(src) {
  const out = [];
  for (let i = 0; i < src.length;) {
    const c = src[i];
    if (/\s/.test(c)) {
      i++;
      continue;
    }
    if (c === "\\") {
      const m = /^\\([a-zA-Z]+|.)/.exec(src.slice(i));
      if (!m) no();
      out.push("\\" + m[1]);
      i += m[0].length;
      continue;
    }
    out.push(c);
    i++;
  }
  return out;
}

/**
 * An atom: { cls, html, shape, sub?, sup? }. shape: the characters with their font ("i:x", "n:2", "b:Z" bold,
 * "d:Z" double-struck) and the scripts as _{…} ^{…}, the same way compareShape() reads KaTeX's MathML.
 */
function parse(toks, macros) {
  let i = 0;
  let inScripts = 0; // how many scripts deep
  const peek = () => toks[i];
  const take = () => toks[i++];
  // the argument of \mathbb and its kin: letters and digits only
  const word = () => {
    const t = take();
    if (t === "{") {
      let s = "";
      while (peek() !== "}") {
        const x = take();
        if (x === undefined || !/^[A-Za-z0-9]$/.test(x)) no();
        s += x;
      }
      take();
      return s;
    }
    if (t === undefined || !/^[A-Za-z0-9]$/.test(t)) no();
    return t;
  };
  const fontShape = (s, f) => [...s].map((c) => `${f}:${c}`).join("");

  function atom() {
    const t = take();
    if (t === "{") {
      const inner = list("}");
      take();
      return { cls: "ord", html: inner.html, shape: inner.shape, group: true };
    }
    if (/^[A-Za-z]$/.test(t)) {
      const x = italicSpan(t, t);
      return { cls: "ord", html: x.html, shape: `i:${t}`, ic: x.ic };
    }
    if (/^[0-9]$/.test(t)) return { cls: "ord", html: t, shape: `n:${t}` };
    if (CHAR[t]) return { cls: CHAR[t][0], html: escHtml(CHAR[t][1]), shape: `n:${CHAR[t][1]}` };
    if (!t || t[0] !== "\\") no();
    const name = t.slice(1);
    if (macros[t]) no(); // expanded before parsing; a macro with arguments is not read here
    if (name in SPACE) return { cls: "space", html: `<span class="${SPACE[name]}"></span>`, shape: "" };
    if (SYM[name]) {
      const [ch, cls, f] = SYM[name];
      if (f === "i") {
        const x = italicSpan(ch, t);
        return { cls, html: x.html, shape: `i:${ch}`, ic: x.ic };
      }
      return { cls, html: f === "a" ? `<span class="amsrm">${ch}</span>` : escHtml(ch), shape: `n:${ch}` };
    }
    if (name === "mathbb") {
      const w = word();
      // KaTeX_AMS has the letters only; KaTeX shows \mathbb{1} as an upright 1, and so do we
      return {
        cls: "ord",
        html: w.replace(/[A-Za-z]+/g, (x) => `<span class="mathbb">${x}</span>`),
        shape: [...w].map((c) => (/[0-9]/.test(c) ? `n:${c}` : `d:${c}`)).join(""),
      };
    }
    if (name === "mathbf") {
      const w = word();
      return { cls: "ord", html: `<span class="mathbf">${w}</span>`, shape: fontShape(w, "b") };
    }
    if (name === "mathrm") {
      const w = word();
      return { cls: "ord", html: w, shape: fontShape(w, "n") };
    }
    // \mathbin{.} of an extension (ℤ/24.(ℤ/2)): the argument with the class named
    if (name === "mathbin" || name === "mathrel" || name === "mathord") {
      const x = atom();
      if (x.cls === "space") no();
      delete x.ic;
      return { ...x, cls: { mathbin: "bin", mathrel: "rel", mathord: "ord" }[name] };
    }
    if (ACCENTS[name]) {
      const braced = peek() === "{";
      if (braced) take();
      const src = take();
      if (braced && take() !== "}") no();
      const [ch, f] = /^[A-Za-z]$/.test(src ?? "") ? [src, "i"] : (SYM[src?.slice(1)] ?? no()).toSpliced(1, 1);
      if (src[0] === "\\" && SYM[src.slice(1)][1] !== "ord") no();
      const at = f === "a" ? null : accentAt(name, src);
      if (!at) no();
      const x = f === "i" ? italicSpan(ch, src) : { html: ch, ic: 0 };
      const mark_ = `<b style="left:${at.left}em${at.top ? `;top:${at.top}em` : ""}">${ACCENTS[name]}</b>`;
      return { cls: "ord", html: `${x.html}${mark_}`, shape: `${f}:${ch}^^${ACCENTS[name]}`, ic: x.ic };
    }
    // "(mod 4)" after its space of 8 mu, and "mod" as an operator, with 1 mu more on each side than TeX's others; not in scripts
    if (name === "pmod") {
      if (inScripts) no();
      const inner = atom(); // a group or one character
      return {
        cls: "close",
        html: `<span class="s8"></span>(mod<span class="s6"></span>${inner.html})`,
        shape: `n:(${fontShape("mod", "n")}${inner.shape}n:)`,
        wrap: true,
      };
    }
    if (name === "bmod") {
      if (inScripts) no();
      return { cls: "bin", html: '<span class="s0"></span>mod<span class="s0"></span>', shape: fontShape("mod", "n") };
    }
    if (name === "operatorname") {
      const w = word();
      return { cls: "op", html: w, shape: fontShape(w, "n") };
    }
    return no();
  }

  function scripted() {
    const a = atom();
    if (a.cls === "space") return a;
    for (;;) {
      const t = peek();
      if (t === "'") {
        if (a.sup) no();
        let primes = "";
        while (peek() === "'") primes += take() && "′";
        a.sup = { html: primes, shape: [...primes].map((c) => `n:${c}`).join(""), prime: true };
        continue;
      }
      if (t !== "^" && t !== "_") break;
      take();
      const k = t === "^" ? "sup" : "sub";
      if (a[k]) no();
      if (peek() === "{") {
        take();
        inScripts++;
        a[k] = list("}", true);
        inScripts--;
        take();
      } else {
        const x = atom();
        if (x.cls === "space") no();
        a[k] = { html: x.html, shape: x.shape };
      }
    }
    return a;
  }

  /** A list of atoms up to `end` (or the end of the formula), with TeX's spacing; script: in a sub- or superscript. */
  function list(end, script = false) {
    const atoms = [];
    while (i < toks.length && peek() !== end) {
      if (peek() === "}") no();
      atoms.push(scripted());
    }
    if (end && peek() !== end) no();
    // a binary operator without an operand on its left or right is an ordinary symbol (TeXbook, rules 5 and 6)
    const real = atoms.filter((a) => a.cls !== "space");
    real.forEach((a, k) => {
      if (a.cls !== "bin") return;
      const prev = real[k - 1]?.cls;
      const next = real[k + 1]?.cls;
      if (
        !prev ||
        ["bin", "op", "rel", "open", "punct"].includes(prev) ||
        !next ||
        ["rel", "close", "punct"].includes(next)
      )
        a.cls = "ord";
    });
    // At the top level a line may break after a relation or a binary operator, as KaTeX allows in inline math, and after
    // a comma (a list {26,48,72,…} is wider than a phone; UX review 2026-12-07): the
    // formula becomes unbreakable segments joined by <wbr> (style.css lets such a formula wrap, except in the grid).
    const top = end === undefined && !script;
    const segs = [];
    let html = "";
    let shape = "";
    let last = null;
    for (const a of atoms) {
      if (a.cls === "space") {
        html += a.html;
        last = null;
        continue;
      }
      if (last) {
        const sp = TABLE[ORDER.indexOf(last.cls)][ORDER.indexOf(a.cls)];
        if (sp > 0 || (sp < 0 && !script)) html += `<span class="${SPACER[Math.abs(sp)]}"></span>`;
        if (
          top &&
          (a.wrap || (["rel", "bin", "punct"].includes(last.cls) && !["rel", "bin", "close", "punct"].includes(a.cls)))
        ) {
          segs.push(html);
          html = "";
        }
      }
      html += a.html;
      shape += a.shape;
      // a subscript right after an italic letter starts under the letter's italic correction
      const subOpen = a.ic ? `<sub style="margin-left:-${inScript(a.ic)}em">` : "<sub>";
      if (a.sub && a.sup) {
        html += `<span class="ss"><sup>${raised(a.sup)}</sup>${subOpen}${mark("_", a.sub.html)}</sub></span>`;
        shape += `_{${a.sub.shape}}^{${a.sup.shape}}`;
      } else if (a.sup) {
        html += `<sup>${raised(a.sup)}</sup>`;
        shape += `^{${a.sup.shape}}`;
      } else if (a.sub) {
        html += `${subOpen}${mark("_", a.sub.html)}</sub>`;
        shape += `_{${a.sub.shape}}`;
      }
      last = a;
    }
    if (segs.length) html = [...segs, html].map((h) => `<span class="kb">${h}</span>`).join("<wbr>");
    return { html, shape };
  }

  /** A superscript with its "^" for extracted text; primes are read as they are. */
  function raised(sup) {
    return sup.prime ? sup.html : mark("^", sup.html);
  }

  const out = list(undefined);
  if (i !== toks.length) no();
  return out;
}

/** Expand the argument-free macros of katex-macros.json, as KaTeX does. */
function expand(src, macros) {
  let s = src;
  for (let n = 0; n < 5; n++) {
    const t = s.replace(/\\[a-zA-Z]+/g, (m) => (macros[m] !== undefined && !/#/.test(macros[m]) ? macros[m] : m));
    if (t === s) break;
    s = t;
  }
  return s;
}

export function plainTex(src, macros = {}) {
  try {
    const { html, shape } = parse(tokens(expand(src, macros)), macros);
    if (!html) return null;
    return { html: `<span class="katex ktx">${html}</span>`, shape };
  } catch (e) {
    if (e instanceof Unsupported) return null;
    throw e;
  }
}

// ---------- KaTeX's MathML, read the same way ----------
const ENT = { amp: "&", lt: "<", gt: ">", quot: '"', "#39": "'" };
const VARIANT = { "double-struck": "d", bold: "b", normal: "n", italic: "i" };

/** The shape of KaTeX's MathML (from renderToString with output htmlAndMathml), for comparison with plainTex's. */
export function compareShape(katexHtml) {
  const m = /<semantics>([\s\S]*?)<annotation/.exec(katexHtml);
  if (!m) return null;
  // a tiny tree of the MathML: elements and text
  const root = { tag: "root", attrs: "", kids: [] };
  const stack = [root];
  for (const t of m[1].match(/<[^>]+>|[^<]+/g) || []) {
    if (t.startsWith("</")) {
      stack.pop();
      continue;
    }
    if (t.startsWith("<")) {
      const [, tag, attrs] = /^<([\w-]+)([^>]*?)\/?>$/.exec(t);
      const node = { tag, attrs, kids: [] };
      stack[stack.length - 1].kids.push(node);
      if (!t.endsWith("/>")) stack.push(node);
      continue;
    }
    stack[stack.length - 1].kids.push(t.replace(/&(amp|lt|gt|quot|#39);/g, (x, k) => ENT[k]));
  }
  const walk = (n, variant) => {
    if (typeof n === "string") {
      return [...n.replace(/[\s​⁡⁢⁣]/g, "")]
        .map((c) => {
          // a single letter in <mi> is italic unless the element says otherwise; digits in a double-struck <mn> are upright
          const v =
            variant === "mi1" ? (/^[A-Za-z]$/.test(c) || Object.values(GREEK).includes(c) ? "i" : "n") : variant;
          return `${v === "d" && /[0-9]/.test(c) ? "n" : v}:${c}`;
        })
        .join("");
    }
    const mv = /mathvariant="([^"]+)"/.exec(n.attrs)?.[1];
    let v = mv ? (VARIANT[mv] ?? "?") : variant;
    if (!mv && n.tag === "mi") v = [...n.kids.join("")].length === 1 ? "mi1" : "n";
    if (!mv && ["mn", "mo", "mtext"].includes(n.tag)) v = "n";
    const k = n.kids.map((x) => walk(x, v));
    if (n.tag === "msub") return `${k[0]}_{${k[1]}}`;
    if (n.tag === "msup") return `${k[0]}^{${k[1]}}`;
    if (n.tag === "msubsup") return `${k[0]}_{${k[1]}}^{${k[2]}}`;
    if (n.tag === "mover") return `${k[0]}^^${n.kids[1].kids?.join("") ?? ""}`;
    if (n.tag === "mspace") return "";
    return k.join("");
  };
  return walk(root, "n");
}
