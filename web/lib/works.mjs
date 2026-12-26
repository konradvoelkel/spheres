// The works the atlas really uses, and what for: one row per reference, counted from its citations. Pure; the page
// /notes/history/works/ and the command line (web/works.mjs) both read these rows.

/** What a citation in a section of the data is for. Sections not named here (the grids, the Lean statements) repeat others. */
const USE_OF = {
  entries: "values",
  families: "values",
  tables: "values",
  relations: "elements",
  element_tables: "elements",
  rules: "rules",
  sequences: "rules",
  map_rules: "maps",
  notes: "notes",
  problems: "problems",
};
const VOCABULARY_USE = { maps: "maps", techniques: "techniques", sheaves: "definitions" };
/** The uses in the order in which a row names them, each with its singular and plural. */
export const USES = {
  values: ["value or table", "values or tables"],
  elements: ["relation or list of elements", "relations or lists of elements"],
  rules: ["rule", "rules"],
  maps: ["map", "maps"],
  techniques: ["technique", "techniques"],
  definitions: ["definition", "definitions"],
  problems: ["problem", "problems"],
  corrected: ["correction to it", "corrections to it"],
  corrects: ["correction it settles", "corrections it settles"],
  compared: ["comparison of sources", "comparisons of sources"],
  notes: ["note", "notes"],
  essays: ["essay", "essays"],
};

/** Every object with a `ref` inside x: a citation, wherever it stands in an item. */
function* citations(x) {
  if (Array.isArray(x)) for (const y of x) yield* citations(y);
  else if (x && typeof x === "object") {
    if (typeof x.ref === "string") yield x;
    for (const y of Object.values(x)) yield* citations(y);
  }
}
/** How much of a work was read, in one word, from its record. */
export const readingOf = (r) =>
  r.not_seen ? "no copy" : !r.read ? "not recorded" : /^Not read/.test(r.read) ? "not read" : "read";
export const isLetter = (r) => r.venue === "personal communication";

/**
 * The rows, from the oldest work to the newest. `essays` is {slug: Markdown}; `log` the text of the log of checks (log-of-checks.mjs).
 * uses: how many items of each kind cite the work; original, secondHand: citations marked so; logged: whether the log
 * of checks names it. A work that nothing cites has no uses.
 */
export function worksUsed({ bundle, essays = {}, log = "" }) {
  const items = new Map(bundle.references.map((r) => [r.id, {}]));
  const marks = new Map(bundle.references.map((r) => [r.id, { original: 0, secondHand: 0 }]));
  const use = (ref, kind, id) => items.has(ref) && (items.get(ref)[kind] ??= new Set()).add(id);
  const scan = (item, kind) => {
    for (const c of citations(item)) {
      if (!items.has(c.ref)) continue;
      use(c.ref, kind, item.id);
      if (c.role === "original") marks.get(c.ref).original++;
      if (c.second_hand) marks.get(c.ref).secondHand++;
    }
  };
  for (const [section, kind] of Object.entries(USE_OF)) for (const it of bundle[section] || []) scan(it, kind);
  for (const [name, kind] of Object.entries(VOCABULARY_USE))
    for (const it of bundle.vocabularies?.[name] || []) scan(it, kind);
  for (const e of bundle.errata || []) {
    if (e.correction?.ref) use(e.correction.ref, "corrected", e.id);
    for (const c of e.resolution?.by || []) if (c.ref !== e.correction?.ref) use(c.ref, "corrects", e.id);
    for (const c of e.sources || []) if (c.ref !== e.correction?.ref) use(c.ref, "compared", e.id);
  }
  for (const [slug, text] of Object.entries(essays))
    for (const [, id] of text.matchAll(/\/refs\/(?:#ref-)?([A-Za-z0-9]+)/g)) use(id, "essays", slug);
  // the log names a work by its id or, in its older parts, as "Serre 1951"
  const words = new Set(log.match(/[A-Za-z0-9]+/g) || []);
  const names = new Set((log.match(/[\p{L}.–-]+,? \(?\d{4}/gu) || []).map((x) => x.replace(/[,(]/g, "")));
  const short = (r) => `${r.authors.map((a) => a.split(" ").at(-1)).join("–")} ${r.year}`;
  return bundle.references
    .map((r) => ({
      id: r.id,
      year: r.year,
      authors: r.authors,
      title: r.title,
      venue: [r.venue, r.volume].filter(Boolean).join(" "),
      uses: Object.fromEntries(
        Object.keys(USES)
          .filter((k) => items.get(r.id)[k])
          .map((k) => [k, items.get(r.id)[k].size]),
      ),
      ...marks.get(r.id),
      reading: readingOf(r),
      logged: words.has(r.id) || names.has(short(r)),
      letter: isLetter(r),
    }))
    .sort((a, b) => a.year - b.year || (a.id < b.id ? -1 : 1));
}
/** "12 values or tables, 1 map" */
export const usesText = (row) =>
  Object.entries(row.uses)
    .map(([k, n]) => `${n} ${USES[k][n === 1 ? 0 : 1]}`)
    .join(", ") || "nothing yet";
