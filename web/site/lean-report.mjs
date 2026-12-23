// What the Lean track has proved, counted.
import { leanAnchor, provedRows } from "../lib/lean.mjs";
import { ORIGIN } from "./config.mjs";
import { B, LN } from "./bundle.mjs";
import { plainLabel } from "./text.mjs";
import { kindOf, leanHref } from "./links.mjs";

// Everything here comes from build/lean.json, computed by the code that writes the stubs (lean_report.py).
export const leanEntries = B.entries.filter((e) => e.lean && e.lean.status !== "none");
export const LS = LN.summary,
  TC = LN.toolchain;

// Everything proved in one place (Konrad, 2026-12-07: "31 proved" should be clickable): the section #proved on this
// page and /lean-proved.json, both from the audit's classification; the count in the first card links here.
export const PROVED = provedRows(LN);
export const leanStmtUrl = (s) => leanHref(s.item, leanAnchor(s.key));

export const PROVED_JSON = LN.audited
  ? PROVED.flatMap(({ audit, statements }) =>
      statements.map((x) => ({
        item: x.item,
        kind: kindOf(x.item)[0],
        title: plainLabel(kindOf(x.item)[1]?.title || x.item),
        atlas: x.atlas,
        page: `${ORIGIN}${leanStmtUrl(x)}`,
        declaration: x.decl,
        file: x.file,
        audit,
      })),
    )
  : null;
export const mapRuleStmts = LN.statements.filter((s) => s.kind === "map_rule");
export const COMPS = LN.companions || [];

export const nProofs = LN.statements.filter((s) => s.proof === "edited").length;
// the classical proofs use TauCeti's theorems and our Freudenthal.lean
export const nProofsClassical = LN.statements.filter(
  (s) => s.proof === "edited" && ["classical_unstable", "classical_stable"].includes(s.atlas),
).length;
// proved in this project on TauCeti's fibrations: ClassicalGroupsValues.lean; `exceptional` holds the cells of G₂
export const nProofsGroups = LN.statements.filter(
  (s) => s.proof === "edited" && /^(classical_(su|so|sp)|exceptional)$/.test(s.atlas),
).length;
// proved in this project: EquivariantRange.lean
export const nProofsC2 = LN.statements.filter((s) => s.proof === "edited" && s.atlas.startsWith("c2_")).length;
export const nProofsMotivic = LN.statements.filter(
  (s) => s.proof === "edited" && ["motivic_unstable", "motivic_stable"].includes(s.atlas),
).length;
// a proof in an atlas that no sentence of the page counts must not land in another count (G₂ once stood as motivic)
if (nProofsClassical + nProofsGroups + nProofsC2 + nProofsMotivic !== nProofs)
  throw new Error("lean-report: a Lean proof belongs to none of the groups that /lean/ counts");
// proved = audited: an edited proof that the axiom audit accepts, on real definitions only (Konrad, 2026-12-07: this
// number first)
export const nProvedLean = LN.statements.filter((s) => s.audit === "proved").length;
