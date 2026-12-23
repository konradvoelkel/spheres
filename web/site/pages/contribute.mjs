// /contribute/, /submissions/ and /votes/ (SPEC §14).
import { esc } from "../../lib/md.mjs";
import { REPO, WRITE } from "../config.mjs";
import { B, EFFORTS, ERRATA, PROBLEMS, READING_LIST, V } from "../bundle.mjs";
import { effortUrl, problemUrl, shortRef } from "../links.mjs";
import { erratumUrl } from "../errata.mjs";
import { plainLabel } from "../text.mjs";
import { STATUS_LABEL } from "../badges.mjs";
import { UNSEEN } from "../sources.mjs";
import { allItems } from "../templates.mjs";
import { page } from "../frame.mjs";

const VOTE_HELP = {
  confirm: "I, as an expert, confirm that this is true, or stated so in the cited literature.",
  doubt:
    "I, as an expert, have doubts whether this is correct: either the cited literature is wrong here, or it is not " +
    "transcribed correctly.",
};
// What the list pages need to name and link items; read by app.js. No user input in here.
const lookupOf = (more = []) =>
  `<script type="application/json" id="lookup">${JSON.stringify({
    atlases: Object.fromEntries(B.atlases.map((a) => [a.id, plainLabel(a.label)])),
    bases: Object.fromEntries(V.bases.map((b) => [b.id, plainLabel(b.label)])),
    items: Object.fromEntries([
      ...more,
      ...Object.entries(allItems).map(([id, it]) => [id, [it.url, it.title, it.kind]]),
      ...ERRATA.map((e) => [e.id, [erratumUrl(e.id), plainLabel(e.title), "correction"]]),
    ]),
  }).replace(/</g, "\\u003c")}</script>`;
const lookup = lookupOf();
// A submission may also become an effort, a problem or a reference (scripts/atlas/contrib.py, COLLECTIONS): /submissions/
// links those as well.
const lookupAll = lookupOf([
  ...EFFORTS.map((ef) => [ef.id, [effortUrl(ef), plainLabel(ef.title), "effort"]]),
  ...PROBLEMS.map((p) => [p.id, [problemUrl(p.id), plainLabel(p.title), "problem"]]),
  ...B.references.map((r) => [r.id, [`/refs/#ref-${r.id}`, shortRef(r), "reference"]]),
]);
// What parse_index of service/web.py accepts: name=number, and n=inf for the stable column of the group atlases.
const INDICES = String.raw`\s*((n\s*=\s*inf|[a-z][a-z0-9]?\s*=\s*-?\d{1,3})\s*,?\s*)*`;
const atlasOptions = B.atlases
  .map(
    (a) =>
      `<option value="${a.id}" data-tk="${a.target_keys.join(",")}" data-sk="${a.source_keys.join(",")}">` +
      `${esc(plainLabel(a.label))}</option>`,
  )
  .join("");
const sel = (name, opts, first) =>
  `<select name="${name}" id="f-${name}"><option value="">${first}</option>${opts}</select>`;
const SOON =
  '<p class="lede">Suggestions and expert votes open soon. Until then, please write to the address in the <a ' +
  'href="/impressum/">Impressum</a>.</p>';
// `tail` stays with the write path off too (the pull-request path on /contribute/)
const writePage = (path, o) =>
  page(
    path,
    WRITE
      ? { ...o, body: o.body + (o.tail || "") }
      : { ...o, script: false, body: o.body.slice(0, o.body.indexOf("</h1>") + 5) + "\n" + SOON + (o.tail || "") },
  );
// The pull-request path, once the repository is public (PUBLIC_REPO in site.env); the rules are CONTRIBUTING.md's.
const PULL_REQUEST = !REPO
  ? ""
  : '\n<section id="pull-request">\n' +
    "<h2>As a pull request</h2>\n" +
    `<p>The atlas is also a repository on GitHub, <a href="${esc(REPO)}">${esc(REPO.replace(/^https:\/\//, ""))}` +
    "</a>. If you work in git, you can propose a change to the data (<code>data/atlas.yaml</code>, or a " +
    "contribution file) or to the code as a pull request. The rules are those of every entry: each value names a " +
    "source with its locator (theorem, table or page) and its hypotheses; new and changed items stay " +
    "<em>unverified</em> until the cited statement has been read at its locator (so far every such check was made " +
    `by Claude); the checks must pass. <a href="${esc(REPO)}/blob/main/CONTRIBUTING.md">CONTRIBUTING.md</a> says ` +
    "how. What you add to the data you dedicate to the public domain under CC0 1.0, as with the form; code is " +
    "under the Apache License 2.0.</p>\n" +
    "</section>";
// Finding a copy of a work cited only at second hand is a contribution too (the list is on /refs/); shown with the write
// path off as well.
const FIND_SOURCE = !UNSEEN.length
  ? ""
  : '\n<section id="find-source">\n' +
    "<h2>Find a source we have not seen</h2>\n" +
    "<p>The atlas cites " +
    (UNSEEN.length === 1 ? "one work" : `${UNSEEN.length} works`) +
    " only at second hand, as other sources quote them, because nobody here has found a copy: " +
    UNSEEN.map(
      (r) => `<a href="/refs/#unseen-${esc(r.id)}">${esc((r.authors[0] || "").split(/\s+/).pop())} ${r.year}</a>`,
    ).join(", ") +
    ". If you can tell us where one is (a library scan, the author's page, a reprint), or can check the cited " +
    `statement at its page, ${WRITE ? "use the form above or " : ""}write to the address in the <a ` +
    'href="/impressum/">Impressum</a>. What each would settle is in the list of <a href="/refs/#not-seen">sources ' +
    "not yet seen</a>.</p>\n" +
    "</section>";

const READING = !READING_LIST
  ? ""
  : '\n<section id="reading-list">\n' +
    "<h2>Read or find a paper for us</h2>\n" +
    `<p>The literature campaign behind the atlas leaves two lists: ${READING_LIST.to_read.length} works judged of ` +
    `low relevance that nobody here will read, and ${READING_LIST.to_find.length} works for which we found no ` +
    'copy. <a href="/contribute/reading-list.json" download>The reading list as a JSON file</a> (' +
    `${esc(READING_LIST.generated)}) has both, with the bibliographic data and a short reason for each, for you or ` +
    "your agent to work through. Skim a work from <code>to_read</code> for statements about homotopy groups or " +
    "sheaves of spheres and send each with its exact place (theorem, page); for a work from <code>to_find</code>, " +
    "send where an openly accessible copy is, or its DOI. Links, please, not files. " +
    (WRITE ? "Use the form above or " : 'Write to the address in the <a href="/impressum/">Impressum</a> or ') +
    "open a pull request. The list is temporary and not part of the atlas's data.</p>\n" +
    "</section>";
// A proof in Lean is a contribution too (UX review 2026-12-07, Konrad: "via PR or proving it elsewhere and giving a
// reference"): shown with the write path off as well.
const LEAN_PROOF =
  '\n<section id="lean-proof">\n' +
  "<h2>A proof in Lean</h2>\n" +
  '<p>Every value that has a Lean statement shows it on its page, under “Lean”, and <a href="/lean/#targets">the ' +
  "formalization roadmap</a> lists some to begin with, and what each still needs. A statement proved " +
  'with no <code>sorry</code>, on mathlib and <a href="https://github.com/TauCetiProject/TauCeti">TauCeti</a>, ' +
  "takes its value to the top of the ladder, <em>proved in Lean</em>. There are two ways to bring a proof:</p>\n" +
  "<ul><li><strong>As a pull request</strong>" +
  (REPO ? ` to <a href="${esc(REPO)}">the repository</a>` : ", once the repository is public with the first release") +
  ": replace the <code>sorry</code> below the line <code>ATLAS-PROOF</code> of the statement's file under " +
  "<code>lean/AtlasOfSpheres/</code> (the statement above that line is generated from the data and stays as it " +
  "is). The build checks the proof, and the audit (<code>#print axioms</code>) must find only Lean's standard " +
  "axioms.</li>\n" +
  "<li><strong>Proved elsewhere</strong>, in mathlib, TauCeti or a repository of your own: tell us where, as you " +
  "would name any source: the repository, the commit or pull request, and the name of the declaration. " +
  (WRITE ? "Use the form above, with these in “Literature reference”, or write to" : "Write to") +
  ' the address in the <a href="/impressum/">Impressum</a>. The atlas then lists the proof among the <a ' +
  `href="/lean/elsewhere/#mathlib">formalizations elsewhere</a> and, where it proves the atlas's statement, builds on ` +
  "it.</li></ul>\n" +
  "</section>";
writePage("/contribute/", {
  title: "Add information",
  narrow: true,
  script: true,
  noindex: true,
  description:
    "Suggest a value, a correction or a source for the Atlas of Spheres; a moderator checks it against the literature.",
  body:
    "<h1>Add information</h1>\n" +
    '<p class="lede">Suggest a value, a correction or a source. A literature reference and a few words on what is ' +
    "in it are enough; a moderator reads the source and turns it into an entry, or amends an existing one.</p>\n" +
    '<p id="started-from" class="legend" hidden></p>\n' +
    '<form id="contribute" class="contribute" method="post" action="/api/submit">\n' +
    "<fieldset><legend>Where in the atlases</legend>\n" +
    '<p class="legend">Prefilled from where you came from. Change anything: another atlas, the unstable instead of ' +
    "the stable group, another cell.</p>\n" +
    `<label for="f-atlas">Atlas</label>${sel("atlas", atlasOptions, "not sure, or several")}\n` +
    '<label for="f-target">Sphere (indices of the target)</label>' +
    '<input id="f-target" name="target" maxlength="200" aria-describedby="keys-hint" autocapitalize="none" spellcheck="false" placeholder="for example p=3,q=2" ' +
    `pattern="${INDICES}">\n` +
    '<label for="f-source">Group (indices of the source)</label>' +
    '<input id="f-source" name="source" maxlength="200" aria-describedby="keys-hint" autocapitalize="none" spellcheck="false" placeholder="for example a=2,b=1" ' +
    `pattern="${INDICES}">\n` +
    '<p class="legend" id="keys-hint">Indices as in the <a href="/conventions/">conventions</a>, each as name=number, ' +
    "separated by commas.</p>\n" +
    '<label for="f-base">Base</label>' +
    sel(
      "base",
      V.bases.map((b) => `<option value="${b.id}">${esc(plainLabel(b.label))}</option>`).join(""),
      "no particular base",
    ) +
    "\n" +
    '<label for="f-item">Existing result to amend (its id, if any)</label>' +
    '<input id="f-item" name="item" maxlength="80" autocapitalize="none" spellcheck="false">\n' +
    "</fieldset>\n" +
    "<fieldset><legend>The source (required)</legend>\n" +
    '<label for="f-reference">Literature reference</label>' +
    '<textarea id="f-reference" name="reference" required maxlength="2000" rows="3" placeholder="Authors, title, ' +
    'journal and year, or an arXiv id"></textarea>\n' +
    '<label for="f-ref_id">arXiv id, DOI or URL (optional)</label>' +
    '<input id="f-ref_id" name="ref_id" maxlength="300" autocapitalize="none" spellcheck="false" placeholder="2001.04511, 10.1007/…, https://…">\n' +
    '<label for="f-locator">Where in the source (optional)</label>' +
    '<input id="f-locator" name="locator" maxlength="300" placeholder="Theorem 4.2, Table 3, p. 17">\n' +
    "</fieldset>\n" +
    "<fieldset><legend>What it says (required)</legend>\n" +
    '<label for="f-description">Description, in plain words; rough is fine</label>' +
    '<textarea id="f-description" name="description" required maxlength="6000" rows="6" placeholder="What does the ' +
    'source prove or conjecture, and how does it relate to the atlas?"></textarea>\n' +
    '<label for="f-proposed_value">Value, if you have one (LaTeX welcome)</label>' +
    '<input id="f-proposed_value" name="proposed_value" maxlength="2000">\n' +
    '<label for="f-proposed_status">Status</label>' +
    sel(
      "proposed_status",
      Object.entries(STATUS_LABEL)
        .map(([k, l]) => `<option value="${k}">${l}</option>`)
        .join(""),
      "not sure",
    ) +
    "\n" +
    "</fieldset>\n" +
    "<fieldset><legend>You (optional)</legend>\n" +
    '<label for="f-name">Name, for credit</label><input id="f-name" name="name" maxlength="200" ' +
    'autocomplete="name" aria-describedby="name-hint">\n' +
    '<p class="legend" id="name-hint">Shown with your submission on the <a href="/submissions/">submissions page</a> once it is ' +
    "accepted. Leave it empty to stay anonymous.</p>\n" +
    '<label for="f-email">E-mail, for questions</label>' +
    '<input id="f-email" type="email" name="email" maxlength="200" autocomplete="email" ' +
    'aria-describedby="email-hint">\n' +
    '<p class="legend" id="email-hint">Only the moderators see it; it is not published and not passed on.</p>\n' +
    "</fieldset>\n" +
    '<div class="hp" aria-hidden="true"><label for="f-website">Leave this field empty</label>' +
    '<input id="f-website" name="website" tabindex="-1" autocomplete="off"></div>\n' +
    '<p><label class="consent" for="f-consent"><input id="f-consent" type="checkbox" name="consent" value="2" required> I am at least 18 years ' +
    "old. I dedicate what I write here (description, value, locator) to the public domain under <a " +
    `href="https://creativecommons.org/publicdomain/zero/1.0/">CC0 1.0</a>, so that it can enter the atlas's ` +
    'dataset (CC BY 4.0). I agree that it is stored for moderation as the <a href="/privacy/">privacy notice</a> ' +
    "describes: the reference and the cell are listed publicly at once, the description and value once a moderator " +
    "has decided.</label></p>\n" +
    '<p><button type="submit">Submit for moderation</button></p>\n' +
    "</form>\n" +
    '<p class="legend">Every submission is listed on the <a href="/submissions/">submissions page</a>, pending, ' +
    "accepted or rejected. To say that a statement already in the atlas is right or wrong, use the confirm and " +
    `doubt buttons on its page.</p>${lookup}`,
  tail: PULL_REQUEST + LEAN_PROOF + FIND_SOURCE + READING,
});
writePage("/submissions/", {
  title: "Submissions",
  narrow: false,
  script: true,
  noindex: true,
  description: "Every suggestion made to the Atlas of Spheres, with its state: pending, accepted, rejected.",
  body:
    "<h1>Submissions</h1>\n" +
    '<p class="lede">Everything readers have suggested, newest first. Pending submissions show their reference and ' +
    "cell; the description and value appear once a moderator has decided. Accepted submissions link to what they " +
    "became.</p>\n" +
    '<p><a class="button" href="/contribute/">Add information</a></p>\n' +
    '<div id="submissions" data-filter="all"><p class="legend">The list is loaded from the server and needs ' +
    `JavaScript.</p></div>${lookupAll}`,
});
for (const [kind, title, other] of [
  ["confirm", "Confirmations", ["doubts", "Doubts"]],
  ["doubt", "Doubts", ["confirmations", "Confirmations"]],
]) {
  writePage(`/votes/${kind === "confirm" ? "confirmations" : "doubts"}/`, {
    title: `Expert votes: ${title.toLowerCase()}`,
    script: true,
    noindex: true,
    description: `${title} by experts of statements in the Atlas of Spheres.`,
    body:
      `<h1>Expert votes: ${title.toLowerCase()}</h1>\n` +
      '<p class="lede">Every statement in the atlases has two buttons. <strong>✓ confirm</strong>: “' +
      `${esc(VOTE_HELP.confirm)}” <strong>⚑ doubt</strong>: “${esc(VOTE_HELP.doubt)}”</p>\n` +
      "<p>" +
      (kind === "doubt"
        ? "Doubts are the list of what to investigate. A reason given with a doubt appears here once a moderator " +
          "has read it; reasons are in the public domain (CC0 1.0). Once a doubt is cleared (the entry corrected, " +
          "or the source re-read and confirmed), a moderator marks it resolved with a comment; it then moves to " +
          "the end of this list."
        : "Confirmations are counts, not proofs.") +
      " Votes are anonymous: the server keeps one vote per browser and statement, a hash of a random number your " +
      `browser made up, and no names. They sort, they do not prove. See also: <a href="/votes/${other[0]}/">` +
      `${other[1].toLowerCase()}</a>.</p>\n` +
      `<div id="votelist" data-kind="${kind}"><p class="legend">The list is loaded from the server and needs ` +
      `JavaScript.</p></div>${lookup}`,
  });
}
