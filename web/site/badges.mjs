// The marks beside a statement: status in the literature, verification here, proved in Lean.
import { esc } from "../lib/md.mjs";
import { boundNoun, orderText } from "../assets/grid-core.js";
import { atlases, BOUND_ONLY, LEAN_BY } from "./bundle.mjs";
import { plainMath } from "./text.mjs";
import { leanHref } from "./links.mjs";

// The top of the trust ladder (Konrad, 2026-12-07): every Lean statement of the item proved, by the audit's
// classification (Lean's standard axioms only, no sorry). Above citation checked; no expert step.
export const leanProved = (id) => {
  const ss = LEAN_BY.statements[id] || [];
  return ss.length > 0 && ss.every((s) => s.audit === "proved");
};
// the level (sheaf or sections) only where the atlas has both; a classical page has groups only (UX review 2026-12-07)
export const levelBadge = (it) =>
  atlases[it.atlas]?.levels.length > 1
    ? ' <span class="badge" title="' +
      (it.level === "sheaf"
        ? "a statement about the homotopy sheaf"
        : "a statement about the groups of sections over the base") +
      `">${esc(it.level)}</span>`
    : "";

// The badge links what it claims (SEO audit 2026-12-07: plain text on the group rows): the item's Lean section, or the
// statement itself where one is named.
const LEAN_TITLE =
  "Every Lean statement of this item is proved, on mathlib and TauCeti, with no sorry and no axiom of its own.";
export const leanBadge = (id) =>
  leanProved(id) ? ` <a class="badge lean_proved" href="${leanHref(id)}" title="${LEAN_TITLE}">proved in Lean</a>` : "";

// ---------- helpers ----------
export const STATUS_LABEL = {
  proved: "proved",
  announced: "announced",
  conditional: "conditional",
  conjecture: "conjecture",
  open_unknown: "open / unknown",
};
// The explorer's status filter, with the marks of the cells: "proved" in three disjoint parts (grid-core.js FILTERS).
export const STATUS_FILTERS = [
  ["lean", '<span class="lean-mark">Lean</span>', "proved in Lean"],
  ["literature", "✓", "proved in the literature, not in Lean here"],
  ["own", "∴", "concluded here: no source we read states it"],
  ["announced", "✓*", STATUS_LABEL.announced],
  ["conditional", "◐", STATUS_LABEL.conditional],
  ["conjecture", "◇", STATUS_LABEL.conjecture],
  ["open_unknown", "?", STATUS_LABEL.open_unknown],
];
const VERIF_LABEL = { unverified: "unverified", citation_checked: "citation checked" };
export const PROP_LABEL = {
  iso: "isomorphism",
  injective: "injective",
  surjective: "surjective",
  split_surjective: "split surjective",
  nonzero: "non-zero",
  zero: "zero",
  unknown: "unknown",
  completion: "ℓ-completion (⊗ ℤ_ℓ)",
  image_in: "image in n·ℤ",
};
/** A recorded property in words; an image_in on an edge names its multiple ("image in 16ℤ"), plain text. */
export const propLabel = (p) =>
  p.property === "image_in" && p.multiple ? `image in ${p.multiple}ℤ` : PROP_LABEL[p.property];
/** What a property holds after, plain text: its qualifier, or its localization (SPEC §13.19); "" for neither. */
export const afterText = (p) =>
  p.qualifier
    ? p.qualifier
    : p.localization?.kind === "completion" && p.localization.eta
      ? `after completion at ${p.localization.at} and η`
      : p.localization?.kind === "completion"
        ? `after ${p.localization.at}-completion`
        : p.localization?.kind === "rationalization"
          ? "after rationalization"
          : "";
/** A statement about a map in words, as the links of a cell show it: "an isomorphism (after 2-completion)". */
const PROP_WORDS = { iso: "an isomorphism", completion: "the ℓ-completion (⊗ ℤ_ℓ)" };
export const propWords = (p) => `${PROP_WORDS[p.property] ?? propLabel(p)}${afterParen(p)}`;
export const afterParen = (p) => (afterText(p) ? ` (${afterText(p)})` : "");

// "proved" is the state of the mathematics (the cited source proves it), not of Lean: beside a Lean link that says
// "not proved yet" a bare "proved" read as a contradiction (Konrad, 2026-12-07, on /maps/). The Lean side has its own
// badge, "proved in Lean".
// An item whose value no cited source states (`conclusion: atlas`, SPEC §13.43): the atlas concludes it from the results it
// cites, so "proved in the literature" would claim too much (SEO audit 2026-12-22).
/** What stands in a sentence for the status of a value: "proved", or that it is concluded here. */
export const statusPhrase = (s, own) => (s === "proved" && own ? "concluded here" : STATUS_LABEL[s]);
export const isOwn = (it) => it?.conclusion === "atlas";
const OWN_BADGE =
  '<span class="badge own" title="No source we read states this. We conclude it from the results cited; the page of the ' +
  'result gives the argument.">concluded here</span>';
export const statusBadge = (s, own = false) =>
  s === "proved" && own
    ? OWN_BADGE
    : s === "proved"
      ? '<span class="badge proved" title="The cited source proves it. Whether Lean proves it is a separate badge, ' +
        '&quot;proved in Lean&quot;.">proved in the literature</span>'
      : `<span class="badge ${s}">${STATUS_LABEL[s]}</span>`;

/** What an open item settles all the same (SPEC §2.3.3): "order", "order bounds" or "bound"; "" for none. */
export function settledNoun(it) {
  if (it.status !== "open_unknown") return "";
  const bounds = [it.value, ...(it.cells || []).map((c) => c.value)].map((v) => v?.bounds).filter(Boolean);
  return boundNoun(
    bounds.filter((b) => b.order).map((b) => orderText(b.order)),
    bounds.some((b) => b.contains?.length || b.surjects_onto?.length || b.nonzero),
  );
}
/** The same in words: "order concluded here", "bound proved"; "" for none. */
export const settledWords = (it, own = isOwn(it)) =>
  settledNoun(it) && `${settledNoun(it)} ${own ? "concluded here" : "proved"}`;
const GROUP_OPEN = '<span class="badge open_unknown" title="The group itself is not determined.">group open</span>';
/** The status of an item or a value; for an open group with a settled bound, two badges: the group is open, the bound is not. */
export const groupBadges = (it, own = isOwn(it)) => {
  const words = settledWords(it, own);
  if (!words) return statusBadge(it.status, own);
  const title = own
    ? "No source we read states this. We conclude it from the results cited; the page of the result gives the argument."
    : "What the statement says about the group is proved in the cited sources.";
  return `${GROUP_OPEN} <span class="badge ${own ? "own" : "bound"}" title="${title}">${words}</span>`;
};

// Tables that the atlas's own programs computed (Konrad, 2026-12-23; SPEC §13.46). Both lead to what they mean.
export const COMPUTED_BADGE =
  '<a class="badge computed" href="/ext/#labels" title="One of our own programs computed this. No person has reviewed the ' +
  'program.">computation by the atlas</a>';
export const LEAN_COMPUTED_BADGE =
  '<a class="badge lean_proved" href="/ext/#labels" title="One of our own programs computed this, and Lean checked the ' +
  'result in the range named.">Lean-verified computation by the atlas</a>';

export const itemBadge = (it) =>
  BOUND_ONLY.has(it.id)
    ? '<span class="badge bound" title="A bound on the group, not the group itself; the cells it is about take ' +
      'their value from other sources.">bound only</span>'
    : groupBadges(it);
// Who set the level (UX review 2026-12-06): so far every check was Claude's, and the badge says so.
export const byModel = (v) => !!v && v.level !== "unverified" && /^claude/i.test(v.by || "");

export const verifBadge = (v) =>
  `<span class="badge ${v.level}" title="` +
  esc(
    plainMath(
      [
        v.by && v.level !== "unverified" ? `${VERIF_LABEL[v.level]} by ${v.by}${v.date ? ` on ${v.date}` : ""}.` : "",
        v.note || "",
      ]
        .filter(Boolean)
        .join(" "),
    ),
  ) +
  `">${VERIF_LABEL[v.level]}${byModel(v) ? " by Claude" : ""}</span>`;
