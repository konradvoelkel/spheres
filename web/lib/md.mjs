// Markdown-lite with math, enough for statements, sketches and the text pages.
// Blocks: # headings, paragraphs, "- " lists, "| " tables, $$ display math $$.
// Inline: $math$, `code`, **bold**, *em*, [text](url). Everything else is escaped.
import katex from "katex";
import { readFileSync } from "node:fs";
import { plainTex, compareShape } from "./plainmath.mjs";
import { htmlText } from "../assets/grid-core.js";

const MACROS = JSON.parse(readFileSync(new URL("../katex-macros.json", import.meta.url), "utf8"));
const cache = new Map();
// How the inline formulas were written: as plain HTML in KaTeX's fonts (plainmath.mjs), or by KaTeX.
const stats = { plain: 0, katex: 0, mismatch: [] };

export function esc(s) {
  return String(s ?? "").replace(
    /[&<>"']/g,
    (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" })[c],
  );
}

/** \allowbreak after each comma at brace depth 0 that is followed by explicit space (\, \: \; or "\ "). */
export function allowBreaks(src) {
  let out = "";
  let depth = 0;
  for (let i = 0; i < src.length; i++) {
    const c = src[i];
    if (c === "\\") {
      out += c + (src[i + 1] ?? "");
      i++;
      continue;
    }
    if (c === "{") depth++;
    if (c === "}") depth--;
    out += c;
    if (c === "," && depth === 0 && /^\\[,:; ]/.test(src.slice(i + 1))) out += "\\allowbreak";
  }
  return out;
}

const texAttr = (s) => s.replace(/&/g, "&amp;").replace(/"/g, "&quot;").replace(/</g, "&lt;");

/** Render LaTeX with KaTeX in strict mode; any error fails the build with its context. */
export function tex(src, display = false, where = "") {
  const key = (display ? "D" : "I") + src;
  if (cache.has(key)) return cache.get(key);
  let html;
  try {
    // KaTeX checks every formula (strict), also the ones written as plain HTML below
    html = katex.renderToString(src, {
      displayMode: display,
      throwOnError: true,
      strict: "error",
      macros: { ...MACROS },
      output: "htmlAndMathml",
    });
  } catch (e) {
    throw new Error(`KaTeX failed${where ? " in " + where : ""}: ${e.message}\n  source: ${src}`);
  }
  // A simple inline formula as plain HTML (M10 "pages of sane size"), if it has the structure and the fonts of
  // KaTeX's own reading of it (its MathML); otherwise KaTeX's markup.
  const plain = display ? null : plainTex(src, MACROS);
  if (plain && plain.shape === compareShape(html)) {
    // the source rides along, so that a copied formula pastes as TeX (download.js), as KaTeX's own markup does from
    // its MathML annotation
    html = plain.html.replace('<span class="katex ktx">', `<span class="katex ktx" data-tex="${texAttr(src)}">`);
    stats.plain++;
  } else {
    if (plain) stats.mismatch.push(src);
    stats.katex++;
    // KaTeX breaks inline math only after relations and operators; a long list {a,\,b,\,…} also after its commas
    // (a phone's line is narrower than many such sets: UX review 2026-12-07)
    const brk = display ? src : allowBreaks(src);
    if (brk !== src)
      html = katex
        .renderToString(brk, {
          displayMode: false,
          throwOnError: true,
          strict: "error",
          macros: { ...MACROS },
          output: "htmlAndMathml",
        })
        .replaceAll("\\allowbreak", ""); // a copied formula pastes as it was written
    html = unNot(html);
  }
  cache.set(key, html);
  return html;
}

/**
 * KaTeX draws \neq and \not\equiv as a private-use glyph (U+E020) laid over "=" or "≡"; text extracted from the page
 * then reads "x =0" (SEO audit 2026-12-07). The negated relation as one character instead: ≠, ≢.
 */
export function unNot(html) {
  return html.replace(
    /<span class="mrel">\uE020<\/span>([\s\S]*?)<span class="mrel">([=≡])<\/span>/g,
    (_, between, rel) => `<span class="mrel"></span>${between}<span class="mrel">${rel === "=" ? "≠" : "≢"}</span>`,
  );
}

export function texCount() {
  return cache.size;
}

/** { plain, katex, mismatch: [sources] }: how many formulas plainmath.mjs wrote, how many KaTeX. */
export function texStats() {
  return stats;
}

function inlineText(s) {
  let out = esc(s);
  out = out.replace(/\*\*(.+?)\*\*/g, "<strong>$1</strong>");
  out = out.replace(/(^|[^*\w])\*([^*\s][^*]*?)\*(?![*\w])/g, "$1<em>$2</em>");
  out = out.replace(
    /\[([^\]]+)\]\(((?:https?:\/\/|\/(?!\/)|\.\.?\/|#)[^)\s]*)\)/g,
    (_m, t, u) => `<a href="${u}">${t}</a>`,
  );
  return out;
}

/** Inline markdown: math and code are cut out first so * and _ inside them stay literal, and put back last, so that a
 *  link, bold or emphasis may have a formula inside it (the news page showed "[$C_2$-equivariant …](/c2-stable/)"). */
export function inline(src, where = "") {
  const s = String(src ?? "");
  const cut = [];
  let i = 0;
  let text = "";
  const keep = (html) => {
    text += `\u0001${cut.push(html) - 1}\u0002`;
  };
  while (i < s.length) {
    if (s.startsWith("$$", i)) {
      const j = s.indexOf("$$", i + 2);
      if (j < 0) throw new Error(`unclosed $$ in ${where}: ${s}`);
      keep(tex(s.slice(i + 2, j), true, where));
      i = j + 2;
      continue;
    }
    if (s[i] === "$") {
      const j = s.indexOf("$", i + 1);
      if (j < 0) throw new Error(`unclosed $ in ${where}: ${s}`);
      keep(tex(s.slice(i + 1, j), false, where));
      i = j + 1;
      continue;
    }
    if (s[i] === "`") {
      const j = s.indexOf("`", i + 1);
      if (j < 0) {
        text += s[i++];
        continue;
      }
      keep(`<code>${esc(s.slice(i + 1, j))}</code>`);
      i = j + 1;
      continue;
    }
    text += s[i++];
  }
  return inlineText(text).replace(/\u0001(\d+)\u0002/g, (_m, k) => cut[Number(k)]);
}

export function slug(s) {
  return htmlText(String(s).toLowerCase())
    .replace(/[^a-z0-9]+/g, "-")
    .replace(/^-|-$/g, "");
}

/** Block markdown. `vars` replaces {{name}} before parsing; a leftover {{...}} is an error.
 *  A value given as {html: "..."} is trusted, pre-built HTML: it is put in after the markdown is
 *  rendered, so it is neither parsed nor escaped; alone in its paragraph it stands as a block, without <p>. Plain
 *  values are text and get escaped as usual. */
export function blocks(src, where = "", vars = {}) {
  const raw = [];
  let s = String(src ?? "").replace(/\{\{(\w+)\}\}/g, (m, k) => {
    if (!(k in vars)) return m;
    const v = vars[k];
    if (v && typeof v === "object" && "html" in v) {
      raw.push(v.html);
      return `\u0000RAW${raw.length - 1}\u0000`;
    }
    return String(v);
  });
  const left = s.match(/\{\{\w+\}\}/);
  if (left) throw new Error(`unfilled placeholder ${left[0]} in ${where}`);
  const lines = s.replace(/\r/g, "").split("\n");
  const out = [];
  let i = 0;
  while (i < lines.length) {
    const line = lines[i];
    if (!line.trim()) {
      i++;
      continue;
    }
    const h = line.match(/^(#{1,3})\s+(.*)$/);
    if (h) {
      const lvl = h[1].length;
      out.push(`<h${lvl} id="${slug(h[2])}">${inline(h[2], where)}</h${lvl}>`);
      i++;
      continue;
    }
    if (line.trim() === "$$") {
      const j = lines.indexOf("$$", i + 1);
      if (j < 0) throw new Error(`unclosed display math in ${where}`);
      out.push(`<div class="display">${tex(lines.slice(i + 1, j).join("\n"), true, where)}</div>`);
      i = j + 1;
      continue;
    }
    if (/^- /.test(line)) {
      const items = [];
      while (i < lines.length && /^(- |  )/.test(lines[i])) {
        if (lines[i].startsWith("- ")) items.push(lines[i].slice(2));
        else items[items.length - 1] += " " + lines[i].trim();
        i++;
      }
      out.push(`<ul>${items.map((x) => `<li>${inline(x, where)}</li>`).join("")}</ul>`);
      continue;
    }
    if (/^\|/.test(line)) {
      const rows = [];
      while (i < lines.length && /^\|/.test(lines[i])) rows.push(lines[i++]);
      const cells = (r) =>
        r
          .replace(/^\||\|$/g, "")
          .split("|")
          .map((c) => c.trim());
      const head = cells(rows[0]);
      const body = rows.slice(2).map(cells);
      out.push(
        '<div class="tablewrap"><table><thead><tr>' +
          head.map((c) => `<th scope="col">${inline(c, where)}</th>`).join("") +
          "</tr></thead><tbody>" +
          body.map((r) => `<tr>${r.map((c) => `<td>${inline(c, where)}</td>`).join("")}</tr>`).join("") +
          "</tbody></table></div>",
      );
      continue;
    }
    const para = [];
    while (i < lines.length && lines[i].trim() && !/^(#{1,3}\s|- |\||\$\$$)/.test(lines[i])) para.push(lines[i++]);
    // a block of pre-built HTML alone on its lines (a <pre>, a box) is not wrapped in a paragraph
    const one = para.join(" ").trim();
    out.push(/^\u0000RAW\d+\u0000$/.test(one) ? one : `<p>${inline(one, where)}</p>`);
  }
  return out.join("\n").replace(/\u0000RAW(\d+)\u0000/g, (_m, i) => raw[Number(i)]);
}

/** A locator as HTML: its $...$ typeset; the rest is plain text, in which "_" and "*" are characters, not Markdown. */
export const locatorHtml = (s, where) =>
  String(s)
    .split(/(\$[^$]+\$)/)
    .map((x, i) => (i % 2 ? inline(x, where) : esc(x)))
    .join("");
