// Efforts (SPEC §13.17): formalizations elsewhere and computational tools; the open targets.
import { esc, inline } from "../lib/md.mjs";
import { leanAnchor, proofLabel } from "../lib/lean.mjs";
import { ORIGIN } from "./config.mjs";
import { B, EFFORTS, LEAN_BY, LEAN_PAGE, NOTES_BY_ID, statedItem } from "./bundle.mjs";
import { metaText, plural } from "./text.mjs";
import { effortUrl, itemLink, itemUrl, kindOf, leanPageUrl, noteUrl, problemUrl } from "./links.mjs";
import { adapterLine, companionsHtml, countOf, kindWord, leanSrcUrl, stmtBlock } from "./lean-blocks.mjs";

const TARGETS = B.formalization_targets || [];
const EFFORTS_BY = {};
for (const ef of EFFORTS) for (const id of ef.about || []) (EFFORTS_BY[id] ||= []).push(ef);
const SYSTEM_LABEL = {
  lean4_mathlib: "mathlib",
  lean4_project: "Lean 4 project",
  lean3: "Lean 3",
  lean2_hott: "Lean 2 (HoTT)",
  coq: "Coq/Rocq",
  coq_hott: "Coq/Rocq HoTT library",
  unimath: "UniMath (Coq/Rocq)",
  agda_hott: "HoTT-Agda",
  agda_unimath: "agda-unimath",
  cubical_agda: "Cubical Agda",
  arend: "Arend",
  rzk: "Rzk",
  isabelle: "Isabelle/HOL",
  other_prover: "other prover",
  program: "program",
};
const EFFORT_STATUS = {
  in_mathlib: "in mathlib",
  mathlib_pr_open: "pull request to mathlib open",
  project_in_progress: "in progress",
  project_complete: "complete",
  announced: "announced",
  available: "available",
  unmaintained: "not maintained",
  abandoned: "abandoned",
};
const urlLabel = (u) => u.replace(/^https:\/\//, "").replace(/\/$/, "");
const whereHtml = (ef) =>
  ef.where
    .map(
      (w) =>
        `<a href="${esc(w.url)}">${esc(w.label || urlLabel(w.url))}</a>` +
        (w.decls?.length
          ? ` <span class="legend">${w.decls.map((d) => `<code>${esc(d)}</code>`).join(", ")}</span>`
          : ""),
    )
    .join("<br>");
// Items whose value rests on the effort (`conditional_on`, SPEC §13.27), listed after those it is about.
const RESTS_ON = {};
for (const it of [...B.entries, ...B.families, ...B.rules, ...B.tables])
  for (const c of it.conditional_on || []) (RESTS_ON[c] ||= []).push(it.id);
const aboutHtml = (ef) =>
  (ef.about || []).map(itemLink).join(", ") +
  (RESTS_ON[ef.id]
    ? `${ef.about?.length ? "<br>" : ""}<span class="legend">Conditional on it:</span> ` +
      `${RESTS_ON[ef.id].map(itemLink).join(", ")}`
    : "");
export const effortsChecked = (efs) =>
  '<p class="legend">Each row was checked against its sources on one of these days: ' +
  [...new Set(efs.map((ef) => ef.checked.on))].sort().map(esc).join(", ") +
  '. What happened since may be missing. If something is wrong, <a href="/contribute/">tell us</a>.</p>';
export const effortTable = (efs, tool = false, checked = true) =>
  !efs.length
    ? "<p>None recorded yet.</p>"
    : `<div class="tablewrap"><table><thead><tr><th scope="col">${tool ? "Tool" : "Effort"}</th><th scope="col">` +
      `${tool ? "Computes" : "States"}</th>` +
      `<th scope="col">${tool ? "Reached" : "System"}</th><th scope="col">Where</th><th scope="col">Who</th><th ` +
      'scope="col">Atlas items</th></tr></thead><tbody>' +
      efs
        .map(
          (ef) =>
            `<tr id="effort-${esc(ef.id)}"><th scope="row">${inline(ef.title, ef.id)}<br>` +
            // nearly every tool is "available": only the exceptions get a badge
            (tool && ef.status === "available" ? "" : `<span class="badge">${esc(EFFORT_STATUS[ef.status])}</span>`) +
            (ef.unconfirmed
              ? ' <span class="badge" title="Some of this record could not be confirmed from its sources; see ' +
                'the note.">partly unconfirmed</span>'
              : "") +
            (ef.year ? ` <span class="legend">${ef.year}</span>` : "") +
            "</th>" +
            `<td>${inline(ef.what, ef.id)}` +
            (ef.translatable
              ? `<br><span class="legend">To mathlib: ${esc(ef.translatable.to_mathlib)}` +
                (ef.translatable.note ? `, ${inline(ef.translatable.note, ef.id)}` : "") +
                "</span>"
              : "") +
            (tool && ef.extend
              ? `<br><span class="legend">Could give the atlas more: ${inline(ef.extend, ef.id)}</span>`
              : "") +
            `${ef.note ? `<br><span class="legend">${inline(ef.note, ef.id)}</span>` : ""}</td>` +
            "<td>" +
            (tool
              ? `${ef.range ? inline(ef.range, ef.id) : ""}` +
                (ef.language
                  ? `<br><span class="legend">${esc(ef.language)}${ef.license ? `, ${esc(ef.license)}` : ""}` +
                    (ef.maintained === false ? ", not maintained" : "") +
                    "</span>"
                  : "")
              : esc(SYSTEM_LABEL[ef.system])) +
            "</td>" +
            `<td>${whereHtml(ef)}</td><td>${esc((ef.people || []).join(", "))}</td><td>${aboutHtml(ef)}</td></tr>`,
        )
        .join("") +
      "</tbody></table></div>" +
      (checked ? effortsChecked(efs) : "");
const STATUS_RANK = Object.keys(EFFORT_STATUS);
EFFORTS.sort((a, b) => STATUS_RANK.indexOf(a.status) - STATUS_RANK.indexOf(b.status) || (b.year || 0) - (a.year || 0));
const FORMAL = EFFORTS.filter((ef) => ef.kind === "formalization");
export const LEAN4 = FORMAL.filter((ef) => ef.system === "lean4_mathlib" || ef.system === "lean4_project");
// The other proof systems in three groups, homotopy type theory first (Konrad, 2026-12-16). HoTT in Lean 2 and 3 stays
// with Lean; a system named in no group falls under "Other", so no record can be lost.
export const OTHER_SYSTEMS = FORMAL.filter((ef) => !LEAN4.includes(ef));
const HOTT_SYSTEMS = ["cubical_agda", "agda_unimath", "agda_hott", "coq_hott", "unimath", "arend", "rzk"];
export const IN_HOTT = OTHER_SYSTEMS.filter((ef) => HOTT_SYSTEMS.includes(ef.system));
export const IN_OLD_LEAN = OTHER_SYSTEMS.filter((ef) => ["lean2_hott", "lean3"].includes(ef.system));
export const IN_OTHER = OTHER_SYSTEMS.filter((ef) => !IN_HOTT.includes(ef) && !IN_OLD_LEAN.includes(ef));
// The tools by task (Konrad, 2026-12-23), each under its main one. A tool named in no group falls under "Other", so no record can be lost.
const TASKS = [
  [
    "ext",
    "Compute Ext over the Steenrod algebra",
    ["sseq_ext_rs", "bruner_ext", "nassau_steenrod_tcl", "nassau_yacop", "min_res_wu"],
  ],
  [
    "motivic",
    "Compute Ext in motivic and equivariant homotopy theory",
    ["wang_minimal_resolution", "massprog", "ma_borel_c2_adams", "dugger_isaksen_motivic_ext"],
  ],
  ["stable", "Find differentials and stable homotopy groups", ["lin_sseqcpp", "kochman_bp_ahss"]],
  [
    "unstable",
    "Compute unstable homotopy groups",
    [
      "adams_ehp",
      "strickland_toda_mathematica",
      "kenzo",
      "ehp_proof_tracer",
      "behrens_lambdacalc",
      "cubical_agda_brunerie_computation",
    ],
  ],
  ["tables", "Look up finished tables and charts", ["iwx_zenodo_charts", "bruner_rognes_tmf", "curtis_tangora_tables"]],
  [
    "algebra",
    "Calculate with the Steenrod algebra, its modules and cohomology",
    ["sage_steenrod", "emcm_lean_program", "gap_hap"],
  ],
  ["draw", "Draw charts", ["chatham_spectralsequences_latex"]],
];
const ALL_TOOLS = EFFORTS.filter((ef) => ef.kind === "tool");
export const TOOL_GROUPS = [
  ...TASKS.map(([id, title, ids]) => ({
    id,
    title,
    tools: ids.map((x) => ALL_TOOLS.find((ef) => ef.id === x)).filter(Boolean),
  })),
  { id: "other", title: "Other", tools: ALL_TOOLS.filter((ef) => !TASKS.some(([, , ids]) => ids.includes(ef.id))) },
].filter((g) => g.tools.length);
export const TOOLS = TOOL_GROUPS.flatMap((g) => g.tools);
// Targets for autoformalization groups: the statements, as generated, with their sources; also as JSON.
// A target names the one statement to prove by its key (`statement`); one without it needs mathlib only and has no
// statement here. A proved target leaves the table for the line under it, since its "why" describes the state when it
// was chosen (UX review 2026-12-07: seven of eighteen targets were proved, four of them shown as the same cell).
export const targetRows = TARGETS.map((t) => {
  const [, it] = kindOf(t.item);
  const stmts = (LEAN_BY.statements[t.item] || []).filter((s) => s.key === t.statement);
  if (t.statement && stmts.length !== 1)
    throw new Error(`efforts: the formalization target ${t.statement} is no Lean statement of ${t.item}`);
  const cell = t.statement?.split(".")[1];
  return { ...t, it, cell, stmts, proved: stmts.length > 0 && stmts.every((s) => s.audit === "proved") };
});
export const openTargets = targetRows.filter((t) => !t.proved);
export const atlasTargets = openTargets.filter((t) => t.statement);
export const mathlibTargets = openTargets.filter((t) => !t.statement);
// work that is done must not be offered: a companion proves the value of its item on TauCeti's definitions
for (const t of openTargets)
  if (!t.note && (LEAN_BY.companions[t.item] || []).some((c) => c.audit === "proved"))
    throw new Error(`efforts: the open target ${t.item} has a proved companion; say in its note what is left`);
export const provedTargets = targetRows.filter((t) => t.proved);
// a target is an item, a note or a problem (/open/#problem-…)
const PROBLEM_BY_ID = Object.fromEntries((B.problems || []).map((p) => [p.id, p]));
export const targetObj = (t) => t.it || NOTES_BY_ID[t.item] || PROBLEM_BY_ID[t.item];
export const TARGETS_JSON = [...openTargets, ...provedTargets].map((t) => ({
  item: t.item,
  title: metaText(targetObj(t)?.title || t.item),
  url: ORIGIN + (t.it ? itemUrl(t.item) : PROBLEM_BY_ID[t.item] ? problemUrl(t.item) : noteUrl(t.item)),
  status: t.it?.status,
  ...(t.cell ? { cell: t.cell } : {}),
  lean_proved: t.proved,
  verification: t.it?.verification?.level,
  why: t.why,
  needs: t.needs || [],
  missing: t.missing || null,
  difficulty: t.difficulty || null,
  lean: t.stmts.map((s) => ({
    decl: s.decl,
    file: s.file,
    statement: s.head,
    needs_placeholders: s.needs,
    audit: s.audit || null,
    lean_proved: s.audit === "proved",
  })),
  sources: (targetObj(t)?.citations || []).map((c) => ({ ref: c.ref, locator: c.locator })),
}));

/** What an item's Lean statements are: declarations, file, and the proofs where there are several. */
export function leanFacts(ss, facts = "") {
  const one = ss.length === 1;
  const files = [...new Set(ss.map((s) => s.file))];
  const proofs = Object.entries(countOf(ss.map(proofLabel)));
  return (
    `<dl class="facts">${facts}` +
    (one
      ? `<dt>Declaration</dt><dd><code>${esc(ss[0].decl)}</code></dd>`
      : `<dt>Declarations</dt><dd>${ss.length}, one per ${kindWord(ss[0].kind, 1)}: <code>` +
        `${esc(ss[0].decl.replace(/\.[^.]*$/, ""))}.…</code></dd>`) +
    "<dt>File</dt><dd>" +
    files
      .map((f) =>
        leanSrcUrl(f) ? `<a href="${esc(leanSrcUrl(f))}"><code>${esc(f)}</code></a>` : `<code>${esc(f)}</code>`,
      )
      .join(", ") +
    "</dd>" +
    // one statement: its proof line under the code says it (UX review 2026-12-07: "Proof: proved", then "✓ proved")
    `${one ? "" : `<dt>Proof</dt><dd>${proofs.map(([k, n]) => `${esc(k)}: ${n}`).join("; ")}</dd>`}</dl>`
  );
}
export const provedOf = (ss) => ss.filter((s) => s.audit === "proved").length;
export const LEAN_LEGEND =
  '<p class="legend">Statements generated from the data by <code>scripts/sync_lean_stubs.py</code>, proofs written ' +
  "by hand below them, " +
  "all type-checked by <code>lake build</code>; “proved” is what <code>#print axioms</code> says after the build; " +
  'see <a href="/lean/#covers">what a proof covers</a>.</p>';
/** The section "Lean" of an item: its statements, what has none and why, formalizations elsewhere. `facts`: rows for the
 *  list of facts above them. */
export function leanSection(id, facts = "") {
  const statements = LEAN_BY.statements[id] || [];
  const out = [
    ...(statements.length ? statementsHtml(id, statements, facts) : []),
    ...(!statements.length && facts ? [`<dl class="facts">${facts}</dl>`] : []),
    companionsHtml(LEAN_BY.companions[id] || []),
    ...skippedHtml(id, LEAN_BY.skipped[id] || [], statements.length > 0),
    ...effortsHtml(EFFORTS_BY[id] || []),
  ].join("\n");
  if (statements.length) return out + LEAN_LEGEND;
  return (
    `${out || "<p>No Lean statement.</p>"}<p class="legend">The <a href="/lean/statements/#skipped">formalization roadmap</a> ` +
    "lists every item whose statement is not formalized here.</p>"
  );
}

/** What the Lean statement leaves out of the text (`lean_weaker`, SPEC §5.7), or "". */
export const weakerHtml = (id) => {
  const says = statedItem(id)?.lean_weaker;
  return says
    ? `<p class="lean-weaker"><strong>The Lean statement says less than the text.</strong> ${inline(says, id)}</p>`
    : "";
};
function statementsHtml(id, statements, facts) {
  const n = statements.length;
  const nProved = provedOf(statements);
  const proved = nProved ? `${nProved === n ? "all" : nProved} proved` : "";
  if (LEAN_PAGE.has(id))
    return [
      leanFacts(statements, facts),
      weakerHtml(id),
      `<p><a href="${leanPageUrl(id)}">The ${plural(n, "statement")} in Lean 4</a>, one per ` +
        `${kindWord(statements[0].kind, 1)}${proved && ` (${proved})`}, are on a page of their own; each value's row ` +
        "above links its statement.</p>",
    ];
  let code = statements.map((s) => stmtBlock(s, n === 1)).join("");
  if (n === 1)
    code += `<p><button type="button" data-copy="${leanAnchor(statements[0].key)}-code" hidden>Copy statement</button></p>`;
  if (n > 3)
    code = `<details class="lean"><summary>The ${n} statements, ${proved || "none proved yet"}</summary>${code}</details>`;
  return [leanFacts(statements, facts), weakerHtml(id), code, adapterLine(statements)];
}

function skippedHtml(id, skipped, hasStatements) {
  if (!skipped.length) return [];
  if (skipped.length === 1 && skipped[0].key === id)
    return [`<p>No Lean statement: ${inline(skipped[0].reason, id)}.</p>`];
  const key = (s) => (s.key === id ? "" : `<code>${esc(s.key)}</code>: `);
  const reasons = `<ul>${skipped.map((s) => `<li>${key(s)}${inline(s.reason, id)}</li>`).join("")}</ul>`;
  return [
    `<p>${hasStatements ? `No statement for ${plural(skipped.length, "cell")}:` : "No Lean statement:"}</p>` +
      (skipped.length > 5
        ? `<details class="lean"><summary>${skipped.length} reasons</summary>${reasons}</details>`
        : reasons),
  ];
}

function effortsHtml(efforts) {
  if (!efforts.length) return [];
  const line = (ef) => {
    const tool = ef.kind === "tool";
    return (
      `<li><a href="${esc(effortUrl(ef))}">${inline(ef.title, ef.id)}</a> ` +
      `<span class="legend">(${esc(tool ? "program" : SYSTEM_LABEL[ef.system])}, ${esc(EFFORT_STATUS[ef.status])})` +
      "</span></li>"
    );
  };
  return [`<p>Formalized or computed elsewhere:</p><ul>${efforts.map(line).join("")}</ul>`];
}

/** A table's Lean page: every statement, one per value, unfolded; the table's page keeps the values. */
/** "Lean 4 statements of the table X", within 70 characters where X allows: without X's closing parenthesis (the author),
 *  then shorter words, so that what tells the tables apart (the range of stems) stays. */
export function leanTitle(name) {
  const bare = name.replace(/ \([^()]*\)$/, "");
  const tries = [
    `Lean 4 statements of the table ${name}`,
    `Lean 4 statements of the table ${bare}`,
    `Lean 4 statements: table ${bare}`,
    `Lean 4: table ${bare}`,
  ];
  return tries.find((x) => x.length <= 70) || tries.at(-1);
}
