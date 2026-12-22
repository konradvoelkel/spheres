// /dissent/: the errata.
import { esc, inline } from "../../lib/md.mjs";
import { WRITE } from "../config.mjs";
import { ERRATA, refs } from "../bundle.mjs";
import { shortRef } from "../links.mjs";
import { contribUrl } from "../contribute.mjs";
import { ERRATUM_KIND, erratumBody } from "../errata.mjs";
import { foldAll, foldRow, page, subnav } from "../frame.mjs";

// An open erratum gets a button to the form, prefilled with the erratum (amendable by its id, service/mod.py) and its
// first cell, so that an author or an expert can settle it in a few words (Konrad, 2026-12-06).
const settleButton = (e) =>
  !WRITE
    ? ""
    : `<p class="actions"><a class="button" href="${esc(
        contribUrl({
          atlas: e.about?.[0]?.atlas,
          target: e.about?.[0]?.target,
          source: e.about?.[0]?.source,
          item: e.id,
        }),
      )}">Resolve this</a> <span class="legend">Know the answer, ` +
      "or a correction by the authors? Say what settles it; a moderator reads the source.</span></p>";
// Open errata first (disagreements first, then what the atlas did not understand), then the resolved ones; within a state by
// kind (Konrad, 2026-12-04; "didn't understand" 2026-12-07).
const errataIn = (state, kind) => ERRATA.filter((e) => e.resolution.state === state && e.kind === kind);
const DISSENT_STATES = [
  ["open", "Open"],
  ["resolved", "Resolved"],
];
const DISSENT_SUB = subnav(
  "Sections of this page",
  DISSENT_STATES.map(([state, label]) => [
    label,
    Object.entries(ERRATUM_KIND)
      .map(([k, kl]) => [k, kl, errataIn(state, k).length])
      .filter(([, , n]) => n)
      .map(([k, kl, n]) => [`#dissent-${state}-${k}`, kl, `${n} ${state}`]),
  ]),
);
page("/dissent/", {
  title: "Dissent",
  sub: DISSENT_SUB,
  sided: true,
  description:
    "Misprints, errors, wrong citations, open disagreements and passages not understood in the literature on " +
    "homotopy groups of spheres, and what the atlas enters.",
  body:
    '<h1>Dissent</h1><p class="lede">Mistakes and open disagreements in the literature that came up while the ' +
    "atlases were checked " +
    "against it: misprints, errors, wrong attributions, sources that disagree, and passages we did not understand " +
    "and leave to an expert. " +
    "For each: what the source says at its locator, whether it is " +
    "settled who is right, and what the atlas enters. Slips of this kind come with every long computation; nothing " +
    "here belittles the authors, on whose work the atlases rest. " +
    "Each erratum is also shown in the drawer of the cells it is about.</p>" +
    (ERRATA.length ? foldAll : "<p>Nothing recorded yet.</p>") +
    (ERRATA.length && ERRATA.every((e) => e.resolution.state === "resolved")
      ? "<p>No entry is open at the moment.</p>"
      : "") +
    DISSENT_STATES.map(([state, label]) => {
      const groups = Object.entries(ERRATUM_KIND)
        .map(([k, kl]) => [k, kl, errataIn(state, k)])
        .filter(([, , es]) => es.length);
      return groups.length
        ? `<h2 id="dissent-${state}">${label}</h2>` +
            groups
              .map(
                ([k, kl, es]) =>
                  `<h3 id="dissent-${state}-${k}">${kl}</h3>` +
                  es
                    .map((e) =>
                      foldRow({
                        id: e.id,
                        h: "h4",
                        title: inline(e.title, e.id),
                        tags: [...new Set(e.sources.map((x) => esc(shortRef(refs[x.ref]))))].slice(0, 2).join("; "),
                        body: erratumBody(e) + (state === "open" ? settleButton(e) : ""),
                      }),
                    )
                    .join(""),
              )
              .join("")
        : "";
    }).join(""),
});
