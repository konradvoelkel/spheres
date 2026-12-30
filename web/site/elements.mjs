// The named elements of a stable stem and how they multiply (SPEC §3.13, §6.4). At the prime 2 the classes and orders are the
// atlas's own computation (data/ext/low-stems-2.json); names and hidden products are read in the sources cited.
import { esc, inline, tex } from "../lib/md.mjs";
import { B } from "./bundle.mjs";
import { dataDate } from "./dates.mjs";
import { className, EXT } from "./ext.mjs";
import { foldRow } from "./frame.mjs";
import { SPHERE_CELLS, sphereUrl, stemUrl } from "./group-index.mjs";
import { citeInline } from "./sources.mjs";
import { plural, untilStable } from "./text.mjs";

const TABLES = (B.element_tables || []).filter((t) => t.atlas === "classical_stable");
const RELATIONS = (B.relations || []).filter((r) => r.atlas === "classical_stable");
const AT = new Map();
for (const t of TABLES)
  for (const e of t.elements) for (const n of [e.name, ...(e.aliases || [])]) AT.set(n, { ...e, k: e.source.k });

/** Names of a source that agree with an element of a stem page only up to other elements. */
const CALLED = new Map(
  TABLES.flatMap((t) => t.elements.flatMap((e) => (e.called || []).map((c) => [c.name, AT.get(e.name)]))),
);

/** The stem a relation lands in: the sum of its terms' stems, one more for a bracket. */
const landing = (r) => r.of.reduce((s, n) => s + AT.get(n).k, r.kind === "toda_bracket" ? 1 : 0);
const factor = (n) => (/[+]/.test(n) ? `(${n})` : n);
/** "\\eta^3" for \\eta times \\eta^2: powers of one element are written as one power. */
const timesTex = (r) => {
  const [a, b] = r.of.map((n) => /^(\\(?:bar)?\\?[a-z]+)(?:\^(\d))?$/.exec(n));
  return a && b && a[1] === b[1] ? `${a[1]}^${(+a[2] || 1) + (+b[2] || 1)}` : r.of.map(factor).join("\\cdot ");
};
const productTex = (r) => `${timesTex(r)}=${r.equals}`;
// "h0^3 h4" of the data and "h₀³h₄" of the page's label, both as "h03h4"
const plain = (s) => untilStable(s.normalize("NFKD"), /<[^>]*>/g).replace(/[\s^]/g, "");
const EXT_AT = new Map(EXT.classical.classes.map((c) => [`${c.stem},${c.f},${plain(c.label ?? "")}`, c]));

/** The class that detects an element, linked to its line on the page of the table. */
function classHtml(e) {
  if (!e.detected_by) return e.order === "infinite" ? "" : "odd prime";
  const here = EXT.classical.classes.filter((c) => c.stem === e.k && c.f === e.filtration);
  const c = here.length === 1 ? here[0] : EXT_AT.get(`${e.k},${e.filtration},${plain(e.detected_by.class)}`);
  if (!c && e.k >= 30) return classTex(e.detected_by.class); // beyond our table, or two classes in one place with other names
  if (!c) throw new Error(`elements: no class ${e.detected_by.class} in stem ${e.k}, filtration ${e.filtration}`);
  return `<a href="${EXT.classical.path}#${c.id}">${className(c)}</a>`;
}

/** "D h1 g^2" as Δh₁g²: the names of the data of Isaksen, Wang and Xu. */
const classTex = (s) =>
  tex(
    s
      .split(" ")
      .filter((w) => !/^t(\^\d+)?$/.test(w)) // a power of τ, which is 1 here
      .map((w) =>
        w
          .replace(/^D(?=\^|$)/, "\\Delta ")
          .replace(/([a-zA-Z])(\d+(?:,\d+)?)/g, "$1_{$2}")
          .replace(/\^(\d+)/, "^{$1}"),
      )
      .join(""),
  );

/** What an element is: a word on it, or the Toda bracket that defines it. */
function whatHtml(e) {
  const names = [e.name, ...(e.aliases || [])];
  const bs = RELATIONS.filter((r) => r.kind === "toda_bracket" && names.includes(r.equals));
  return [
    ...(e.aliases || []).filter((a) => !/_\{?\d|^\\epsilon$/.test(a)).map((a) => tex(`=${a}`)),
    ...(e.called || []).map(
      (c) => `called ${tex(c.name)} in the unstable groups, up to ${inline(c.up_to, "elements")}`,
    ),
    ...(e.note ? [inline(e.note, "elements")] : []),
    ...(bs.length
      ? [
          `in the Toda bracket${bs.length > 1 ? "s" : ""} ${bs.map((r) => tex(`\\langle ${r.of.join(",")}\\rangle`)).join(", ")}`,
        ]
      : []),
  ].join("; ");
}

/** The spectra whose unit map sends the element to something that is not zero: "ko, tmf". */
const seenBy = (e) => ["ko", "tmf"].filter((x) => e.unit_images?.[x]).join(", ");

const generators = (k) =>
  TABLES.flatMap((t) => t.elements.filter((e) => e.source.k === k && e.basis).map((e) => ({ ...e, k, t })));

/** One line for the drawer and for the page of a table: the generators of a stem with their orders. */
export function generatorsLine(k) {
  const mine = generators(k);
  if (!mine.length) return "";
  const list = mine.map((e) => tex(e.name) + (e.order === "infinite" ? "" : ` (order ${e.order})`)).join(", ");
  return `${list}. <a href="${stemUrl(k)}#generators">What they are</a>`;
}

// The generators over ℂ (`realizes_to`): a row stands in the highest weight of its element, and its multiples by τ belong
// to the lower weights if it realizes to a classical basis element, or for the powers of τ below `tau_torsion`.
const OVER_C = (B.element_tables || []).filter((t) => t.atlas === "motivic_stable" && t.base.id === "C");
const OVER_R = (B.element_tables || []).filter((t) => t.atlas === "motivic_stable" && t.base.id === "R");
const CLASSICAL_BASIS = new Map(TABLES.flatMap((t) => t.elements.filter((e) => e.basis).map((e) => [e.name, e.order])));
const gcd = (a, b) => (b ? gcd(b, a % b) : a);
/** The order of the element in the weight w: that of a multiple by τ is the order of the classical element, where that is smaller. */
const orderIn = (e, w) => {
  const o = e.source.w > w ? CLASSICAL_BASIS.get(e.realizes_to) : undefined;
  return typeof o === "number" && typeof e.order === "number" ? gcd(e.order, o) : e.order;
};
const tauTimes = (k, name) =>
  k ? (name === "\\iota" ? "" : `\\,${name}`).replace(/^/, k === 1 ? "\\tau" : `\\tau^{${k}}`) : name;

// The rows over ℂ end in a stem. Above it the atlas has a group only where complex realization is an isomorphism onto the
// classical stem completed at 2 (s > 0 and 2w ≤ s + 2, rule `gheorghe_isaksen_tau_local_betti`), and the generators are
// the lifts of the classical ones at 2.
const LAST_OVER_C = Math.max(...OVER_C.flatMap((t) => t.elements.map((e) => e.source.s)));
const powerOfTwo = (n) => Number.isInteger(n) && (n & (n - 1)) === 0;
function realizationLine(s, w) {
  const mine = 2 * w <= s + 2 ? generators(s).filter((e) => powerOfTwo(e.order)) : [];
  if (!mine.length) return "";
  const list = mine.map((e) => `${tex(e.name)} (order ${e.order})`).join(", ");
  return `the lifts under complex realization of ${list}, for the group completed at 2. <a href="${stemUrl(s)}#generators">What they are</a>`;
}

/** One line for the drawer: the generators of a stem over ℂ in one weight. */
export function motivicLine(s, w) {
  if (s > LAST_OVER_C) return realizationLine(s, w);
  const mine = OVER_C.flatMap((t) => t.elements).filter(
    (e) =>
      e.basis &&
      e.source.s === s &&
      (e.source.w === w ||
        (e.source.w > w && (CLASSICAL_BASIS.has(e.realizes_to) || w > e.source.w - (e.tau_torsion ?? 1)))),
  );
  if (!mine.length) return "";
  const list = mine.map(
    (e) => tex(tauTimes(e.source.w - w, e.name)) + (e.order === "infinite" ? "" : ` (order ${orderIn(e, w)})`),
  );
  return `${list.join(", ")}, for the group completed at 2`;
}

/** The same over ℝ, where τ is no element and each group has its own rows. */
export function realLine(s, w) {
  const mine = OVER_R.flatMap((t) => t.elements).filter((e) => e.basis && e.source.s === s && e.source.w === w);
  if (!mine.length) return "";
  return `${mine.map((e) => tex(e.name) + (e.order === "infinite" ? "" : ` (order ${e.order})`)).join(", ")}, for the group completed at 2`;
}

// The unstable groups at 2 and at the odd primes to 19 (SPEC §6.5): Toda's generators with the element each suspends to.
const primeOf = (t) => (t.base.id === "two_primary" ? 2 : t.localization?.at);
const UNSTABLE = (B.element_tables || []).filter((t) => t.atlas === "classical_unstable" && primeOf(t));
const BORN = new Map(
  UNSTABLE.flatMap((t) =>
    t.elements.map((e) => [
      `${primeOf(t)} ${e.name}`,
      { ...e, n: e.target.n, k: e.source.i - e.target.n, t, p: primeOf(t) },
    ]),
  ),
);
/** The stems of the groups of a sphere that the tables leave out (`left_out`), as the group or its generators are not known. */
const missing = (n, p) =>
  UNSTABLE.filter((t) => primeOf(t) === p)
    .flatMap((t) => (t.left_out || []).filter((r) => r.n.includes(n)).map((r) => r.k))
    .sort((a, b) => a - b);
const PRIMES = [...new Set(UNSTABLE.map(primeOf))].sort((a, b) => a - b);
const BY_SPHERE = Map.groupBy(BORN.values(), (e) => `${e.n} ${e.p}`);
const onSphere = (n, p, k) => (BY_SPHERE.get(`${n} ${p}`) ?? []).filter((e) => k === undefined || e.k === k);
const STEMS = [...new Set([...BORN.values()].map((e) => e.k))];
/** "2\\nu_5" as [[2, "\\nu_5"]], a sum as its terms, "0" as []. */
const combination = (s, p) =>
  (s === "0" ? [] : BORN.has(`${p} ${s}`) ? [s] : s.split(/\+(?![^()]*\))/)).map((x) => {
    const m = /^(\d+)(.+)$/.exec(x);
    return BORN.has(`${p} ${x}`) || !m ? [1, x] : [+m[1], m[2]];
  });
/** The names of an unstable source in the stems from 30 on, that are not matched with a generator of the stem's page, with their orders. */
const FOREIGN = new Map();
/** The η₄ of Miyauchi and Mukai lies in stem 32; it is η₅ where η_j lies in stem 2^j, as our η₄ of stem 16 does. Toda's μ of stem 75 is x₇₅, as μ lies in stem 9. */
const RENAMED = { "32 \\eta_4": "\\eta_5", "75 \\mu": "x_{75}" };
const stableOrder = (name) => FOREIGN.get(name) ?? AT.get(name).order;
/** The name without the sphere: "\\alpha_1(5)" is "\\alpha_1", "\\nu_5" is "\\nu", and "\\mu_{3,27}", μ₃ on S²⁷, is "\\mu_3". */
const stableName = (name, p) =>
  p > 2
    ? name.replace(/\(\d+\)/g, "") // Toda's α₁(5) at odd primes, where the index is part of the name
    : name
        .replace(/_\{(\d+),\d+\}/g, "@$1")
        .replace(/_(\{\d+\}|\d)/g, "")
        .replace(/@(\d+)/g, "_$1");
/** Whether the suspension of an element is left out, as the groups of the next sphere are not known (stem 33 on S⁹). */
const leftOut = (e) => !e.suspends_to && e.n < e.k + 2;
/** The stable element an unstable one becomes, as a Map from names to coefficients; empty where it dies on the way, null where that is not known. */
function stably(e) {
  if (leftOut(e)) return null;
  const sum = new Map();
  if (!e.suspends_to) {
    const name = RENAMED[`${e.k} ${stableName(e.name, e.p)}`] ?? stableName(e.name, e.p);
    const known = AT.get(name) ?? CALLED.get(name);
    if (known?.k === e.k) return sum.set(known.name, 1); // the name its page has, not an alias
    if (known || e.k < 30) throw new Error(`elements: ${name} is an element of stem ${known?.k}, not ${e.k}`);
    FOREIGN.set(name, e.order);
    return sum.set(name, 1);
  }
  for (const [m, up] of combination(e.suspends_to, e.p)) {
    const st = stably(BORN.get(`${e.p} ${up}`));
    if (!st) return null;
    for (const [name, c] of st) sum.set(name, ((sum.get(name) || 0) + m * c) % stableOrder(name));
  }
  for (const [name, c] of sum) if (!c) sum.delete(name);
  return sum;
}
const order = (e) => (e.order === "infinite" ? "∞" : e.order);
/** Whether the stable image is known only up to other elements, those the page of the stem names. */
const upTo = (e) =>
  e.suspends_to
    ? combination(e.suspends_to, e.p).some(([, up]) => upTo(BORN.get(`${e.p} ${up}`)))
    : CALLED.has(stableName(e.name, e.p));
const image = (e, st) => (upTo(e) ? "\\equiv " : "") + sumTex(st);
const sumTex = (sum) => [...sum].map(([name, c]) => (c === 1 ? name : `${c}${name}`)).join("+");

// The generators of SU(3), SU(4) and Sp(2) at the prime 2 (SPEC §6.5).
const GROUPS = Map.groupBy(
  (B.element_tables || [])
    .filter((t) => t.atlas === "classical_su" || t.atlas === "classical_sp")
    .flatMap((t) => t.elements.map((e) => ({ ...e, atlas: t.atlas }))),
  (e) => `${e.atlas} ${e.target.n} ${e.source.i}`,
);

/** One line for the drawer and for the page of a table: the generators of a group of SU(n) or Sp(n), with the relations that decide the extension. */
export function lieGroupLine(atlas, n, i) {
  const mine = GROUPS.get(`${atlas} ${n} ${i}`);
  if (!mine) return "";
  const said = mine.filter((e) => e.note).map((e) => `${tex(e.name)}: ${inline(e.note, "elements")}`);
  const list = mine
    .map(
      (e) =>
        tex(e.name) +
        (e.aliases || []).map((a) => `, also written ${tex(a)}`).join("") +
        (e.order === "infinite" ? " (infinite order)" : ` (order ${e.order})`),
    )
    .join("; ");
  return `${mine.every((e) => e.order === "infinite") ? "" : "at the prime 2: "}${list}${said.length ? `. ${said.join("; ")}` : ""}`;
}

const anchor = (p) => (p === 2 ? "generators" : `generators-at-${p}`);

/** The drawer's line for an unstable group. */
export function unstableLine(n, k) {
  return PRIMES.map((p) => [p, onSphere(n, p, k)])
    .filter(([, mine]) => mine.length)
    .map(([p, mine]) => {
      const list = mine
        .map((e) => tex(e.name) + (e.order === "infinite" ? " (infinite order)" : ` (order ${e.order})`))
        .join(", ");
      return `at the prime ${p}: ${list}. <a href="${sphereUrl(n)}#${anchor(p)}">What they are</a>`;
    })
    .join(" ");
}

/** The sections on the page of a sphere. */
export function sphereElementsHtml(n) {
  const odd = PRIMES.filter((p) => p > 2 && onSphere(n, p).length);
  return (
    (onSphere(n, 2).length ? `<h2 id="${anchor(2)}">Generators at the prime 2</h2>\n${sectionHtml(n, 2)}` : "") +
    boundaryHtml(n) +
    (odd.length
      ? '<h2 id="generators-odd">Generators at the odd primes</h2>\n' +
        odd
          .map((p) =>
            foldRow({
              id: anchor(p),
              title: `At the prime ${p}`,
              tags: plural(onSphere(n, p).length, "generator"),
              body: sectionHtml(n, p),
            }),
          )
          .join("\n") +
        "\n"
      : "")
  );
}

/** The map Δ of the EHP sequence into the groups of a sphere, and the composites of generators that have another name. */
function boundaryHtml(n) {
  const tables = UNSTABLE.filter((t) => t.boundary);
  const here = (r) => r.target.n === n;
  const delta = tables.flatMap((t) => t.boundary.filter(here));
  const composites = tables.flatMap((t) => (t.composites ?? []).filter(here));
  if (!delta.length && !composites.length) return "";
  const source = (t) => citeInline([{ ref: t.citations[0].ref }], esc("elements"));
  const table = (head, rows) =>
    `<div class="tablewrap"><table class="groups elements"><thead><tr><th scope="col">k</th><th scope="col">${head}</th><th scope="col">Value</th>` +
    `<th scope="col">Where</th><th scope="col">Note</th></tr></thead><tbody>${rows
      .map(
        ([r, name]) =>
          `<tr><td>${r.source.i - n}</td><th scope="row">${tex(name)}</th><td>${tex(r.equals)}</td><td>${esc(r.locator)}</td><td>${r.note ? inline(r.note, "elements") : ""}</td></tr>`,
      )
      .join("")}</tbody></table></div>\n`;
  return (
    (delta.length
      ? `<h2 id="boundary">The boundary map at the prime 2</h2>\n<p>The map Δ: π<sub>i+2</sub>(S<sup>${2 * n + 1}</sup>) → π<sub>i</sub>(S<sup>${n}</sup>) on the generators, up to sign, ` +
        "for the stems k = i − n from 1 to 7. Its image is what suspension sends to 0, and its kernel consists of the Hopf invariants of elements on the next sphere. " +
        `Left out are the k where one of the two groups is zero at 2. Read in ${tables.map(source).join(", ")}.</p>\n` +
        table(
          "Element",
          delta.map((r) => [r, `\\Delta(${r.of})`]),
        )
      : "") +
    (composites.length
      ? `<h2 id="composites">Composites with another name</h2>\n<p>Two generators composed, the second one first, up to sign. Read in ${tables.map(source).join(", ")}.</p>\n` +
        table(
          "Composite",
          composites.map((r) => [r, r.of.join("\\circ ")]),
        )
      : "")
  );
}

function sectionHtml(n, p) {
  const mine = onSphere(n, p);
  if (!mine.length) return "";
  const cites = new Map(mine.flatMap((e) => e.t.citations).map((c) => [`${c.ref} ${c.locator}`, c]));
  const gaps = missing(n, p);
  // the stems from 90 on have generators but no row in the table of groups of the page
  const rows = new Set((SPHERE_CELLS.get(n) || []).map((c) => c.source.i));
  const last = Math.max(...gaps, ...STEMS.filter((k) => onSphere(Math.min(n, k + 2), p, k).length));
  const hopf = mine.some((e) => e.hopf_invariant);
  return (
    `<p>The ${p}-primary part of each group with 1 ≤ k ≤ ${last} is the direct sum of the cyclic groups generated by the elements listed with it. ` +
    (gaps.length ? `Left out, as we do not know the group or its generators: k = ${gaps.join(", ")}. ` : "") +
    "Suspension leads to the next sphere, and from there on to the stable groups. " +
    (hopf
      ? "An element whose Hopf invariant is not 0 is new on this sphere, as a suspension has Hopf invariant 0. " +
        "The table has the Hopf invariant where a source states it. "
      : "") +
    (mine.some((e) => /Δ|\\Delta/.test(e.name + (e.note || "")))
      ? `Δ is the boundary map π<sub>i+2</sub>(S<sup>${2 * n + 1}</sup>) → π<sub>i</sub>(S<sup>${n}</sup>); its image is what suspension sends to 0. `
      : "") +
    `${n - 2 >= 1 ? `For k ≤ ${Math.min(n - 2, last)} the groups are stable already.` : ""}</p>\n` +
    '<div class="tablewrap"><table class="groups elements"><thead><tr><th scope="col">k</th><th scope="col">Element</th>' +
    '<th scope="col">Order</th><th scope="col">Suspends to</th><th scope="col">Stably</th>' +
    (hopf ? '<th scope="col">Hopf invariant</th>' : "") +
    `<th scope="col">What it is</th></tr></thead><tbody>${mine
      .map((e) => {
        const st = stably(e);
        return (
          `<tr><td>${rows.has(n + e.k) ? `<a href="#pi-${n + e.k}">${e.k}</a>` : e.k}</td><th scope="row">${tex(e.name)}</th><td>${order(e)}</td>` +
          `<td>${e.suspends_to ? tex(e.suspends_to) : leftOut(e) ? "not listed" : "stable"}</td>` +
          `<td>${!st ? "" : !st.size ? "0" : [...st.keys()].every((x) => AT.has(x)) ? `<a href="${stemUrl(e.k)}#generators">${tex(image(e, st))}</a>` : tex(image(e, st))}</td>` +
          `${hopf ? `<td>${e.hopf_invariant ? tex(e.hopf_invariant) : ""}</td>` : ""}<td>${e.note ? inline(e.note, "elements") : ""}</td></tr>`
        );
      })
      .join("")}</tbody></table></div>\n` +
    `<p class="legend">${hopf ? "Hopf invariants are up to sign. " : ""}${
      mine.some((e) => [...(stably(e) ?? new Map()).keys()].some((x) => !AT.has(x)))
        ? "From stem 30 on some stable elements have the names of the source; we have not matched them with the generators on the pages of the stems. "
        : ""
    }${mine.some((e) => stably(e)?.size && upTo(e)) ? "≡ means equal up to the elements that the page of the stem names. " : ""}Read in: ${citeInline(
      [...cites.values()].map(({ note: _, ...c }) => c),
      esc("elements"),
    )}</p>\n`
  );
}

/** On the page of a stem: the spheres on which its 2-primary elements appear first, those with a Hopf invariant. */
export function bornHtml(k) {
  const mine = [...BORN.values()].filter((e) => e.k === k && e.hopf_invariant);
  if (!mine.length) return "";
  const lis = mine.map((e) => {
    const st = stably(e);
    return (
      `<li>on <a href="${sphereUrl(e.n)}#generators">S<sup>${e.n}</sup></a>: ${tex(e.name)}, with Hopf invariant ${tex(e.hopf_invariant)}; ` +
      `${!st ? "its stable image is not known to us" : st.size ? `stably ${tex(image(e, st))}` : "stably zero"}</li>`
    );
  });
  return `<p>Where the elements at the prime 2 come from, sphere by sphere:</p><ul>${lis.join("")}</ul>\n`;
}

export function elementsHtml(k) {
  const mine = generators(k);
  if (!mine.length) return "";
  const two = mine.some((e) => e.detected_by);
  const seen = mine.some(seenBy);
  const products = RELATIONS.filter((r) => r.kind === "product");
  const here = products.filter((r) => landing(r) === k);
  const [zero, some] = [here.filter((r) => r.equals === "0"), here.filter((r) => r.equals !== "0")];
  // where the generators of this stem lead: the nonzero products with one of them as a factor
  const on = products.filter((r) => r.equals !== "0" && landing(r) !== k && r.of.some((n) => AT.get(n).k === k));
  const list = (rs) => rs.map((r) => tex(productTex(r))).join(", ");
  const link = (j) => `<a href="${stemUrl(j)}">stem ${j}</a>`;
  const cites = new Map(
    [...mine.flatMap((e) => e.t.citations), ...here.flatMap((r) => r.citations)].map((c) => [
      `${c.ref} ${c.locator}`,
      c,
    ]),
  );
  return (
    `<h2 id="generators">Generators</h2>\n` +
    `<p>${mine.length === 1 ? "The group is cyclic, generated by" : "The group is the direct sum of the cyclic groups generated by"} ` +
    `${mine.map((e) => tex(e.name)).join(", ")}.` +
    (two && k >= 30
      ? ` At the prime 2 the <a href="/ext/">Adams classes</a>, the orders and the hidden extensions by 2 are read from the data of ${citeInline([{ ref: "IsaksenWangXu2022AdamsData" }], esc("elements"))}. ` +
        "A class fixes an element only up to elements of higher filtration; {x} is an element detected by x."
      : two
        ? ' At the prime 2 the <a href="/ext/">Adams classes</a>, and with them the orders, are <a href="/data/ext/low-stems-2.json">our own ' +
          "computation</a>. The names come from the sources, and so does what the classes do not show. A class fixes an element only up to " +
          "elements of higher filtration."
        : "") +
    "</p>\n" +
    (seen
      ? '<p id="seen-by">“Seen by” names the <a href="/classical-spectra/">spectra</a> ko and tmf where the unit map from the sphere sends the element to ' +
        "something that is not zero; an empty place means that the image is zero or that we do not know.</p>\n"
      : "") +
    '<div class="tablewrap"><table class="groups elements"><thead><tr><th scope="col">Element</th><th scope="col">Order</th>' +
    `${seen ? '<th scope="col">Seen by</th>' : ""}` +
    `<th scope="col">Adams class</th><th scope="col">What it is</th></tr></thead><tbody>${mine
      .map(
        (e) =>
          `<tr><th scope="row">${tex(e.name)}</th><td>${e.order === "infinite" ? "∞" : e.order}</td>${seen ? `<td>${seenBy(e)}</td>` : ""}<td>${classHtml(e)}</td>` +
          `<td>${whatHtml(e)}</td></tr>`,
      )
      .join("")}</tbody></table></div>\n` +
    (some.length ? `<p>Products that land here: ${list(some)}.</p>\n` : "") +
    (zero.length ? `<p>Products that are zero here: ${zero.map((r) => tex(timesTex(r))).join(", ")}.</p>\n` : "") +
    (on.length
      ? `<p>From here on: ${on.map((r) => `${tex(productTex(r))} in ${link(landing(r))}`).join(", ")}.</p>\n`
      : "") +
    bornHtml(k) +
    `<p class="legend">Read in: ${citeInline(
      [...cites.values()].map(({ note: _, ...c }) => c),
      esc("elements"),
    )}</p>\n`
  );
}

/** The newest date of the element tables that have an element with `on`: what a sphere's or a stem's page shows of them. */
export const elementsDate = (on) =>
  dataDate((B.element_tables || []).filter((t) => /^classical_(un)?stable$/.test(t.atlas) && t.elements.some(on)));
