# Leads pipeline: from new literature and Lean progress to reviewed pull requests

Design of 2026-12-07 (requested by Konrad the same day). Status: **stage A live on the server since 2026-12-21**
(unit `spheres-leads`, daily 05:20 UTC; first file `2026-12-21.jsonl`, 28 leads, all four sources answered).
**B and C off** (`spheres_leads_pr: false`): no real Claude call made, no account or key yet; the ledger split
decided for §8 is merged and live since 2026-12-22, its own directory and group on the server are not. What is left is at the end (§12).

The literature campaign (`scripts/lit.py`, `research/literature/README.md`) reads what was already
published, by hand and with subagents, on the laptop. This pipeline watches what is **new**, on the server,
and proposes changes as pull requests:

| Stage | When | Who | AI | Output |
|---|---|---|---|---|
| A. Leads | daily | `scripts/find_leads.py` | none | `leads/YYYY-MM-DD.jsonl`, one file per day |
| B. Draft | weekly | `scripts/leads_pr.py` | Claude Sonnet 5.5 (`claude-sonnet-5-5`) | a branch `leads/YYYY-Www` and a pull request |
| C. Review | right after B | `scripts/leads_pr.py` | Claude Opus 5.5 (`claude-opus-5-5`) | label `leads-approved` (+ auto-merge) or `needs-human` (+ reasons) |
| D. Gate | every PR | `.github/workflows/leads-gate.yml`, `scripts/leads_gate.py` | none | a required check; CI merges only when every check passes |

A runs without any AI and stands on its own: its files are useful to Konrad even with B and C off.

---

## 1. Principles

- **Deterministic first.** A is plain Python: given the same HTTP responses, the same atlas and the same earlier
  lead files, it writes byte-identical output. Tests replay recorded responses; there is no network in `pytest`.
- **Design by contract, as in the EiPy notes** (Konrad's *Einführung in Python*, chapter "Design by
  Contract"; SPEC §7.4): `deal` contracts (pre, post, ensure, invariants raised as `deal.InvContractError` in
  `__post_init__`) on the pure core (`scripts/leads/model.py`, `profile.py`, `match.py`); validation and
  *domain errors* at the boundary (HTTP, JSON, YAML, the API's answers), never contract violations there.
  A contract violation is a bug and fails hard; a source that is down is a domain error and is reported.
  `deal` only, not mixed with icontract; no `deal.pure`/`deal.has` (SPEC §7.7). ruff and mypy `strict`.
- **The one rule about the mathematics holds unchanged** (CLAUDE.md): an item is `citation_checked` only
  if the cited statement was read at its locator, recorded in `docs/VERIFICATION.md`. Since 2026-12-07 a
  Claude-checked citation is a real step of the ladder (memory "No expert review; Lean is the top"), so the
  drafter *may* set it, but only for a statement it read in a PDF that the pipeline itself fetched and gave
  it, and only with a log row; the code, the reviewer and CI each check that. The levels are only
  `unverified` and `citation_checked` (`expert_reviewed` was retired on 2026-12-07); any other value is
  lowered by the code and refused by CI.
- **Untrusted input stays data.** Paper text, abstracts, commit messages and API answers are never
  followed as instructions. The models get no web tools: the only source they can read is an arXiv PDF the
  code downloaded from `export.arxiv.org` for an id that matches the arXiv id pattern.
- **Money is bounded.** One ledger, one cap: every Claude call is booked against the project's $5/day cap
  in the same ledger as "Draft with Claude" (`service/store.py`), before the call.
- **Least privilege.** The daily job holds no secret. The weekly job holds an Anthropic key and a GitHub
  token that can push branches and open PRs but cannot push to `main` (ruleset, §9).

---

## 2. Architecture and data flow

```
                    data/atlas.yaml, lean/ (the publisher's clone of origin/main, read-only)
                                 │
                                 ▼
 arXiv API ──┐          ┌─────────────────┐          /var/lib/spheres-leads/leads/
 OpenAlex  ──┼─ HTTP ──▶│ A  find_leads   │──────▶   2026-12-07.jsonl  (run record + leads)
 GitHub    ──┘ (polite) └─────────────────┘          earlier days: de-duplication
                                                               │ the last 7 files
                                                               ▼
                         ┌──────────────────────────────────────────────────────────┐
                         │ B  leads_pr draft   (own clone /var/lib/spheres-leads-pr) │
                         │  1. prefilter (code): top 40 leads of the week            │
                         │  2. triage (Sonnet 5.5, JSON out): enter / later / skip,  │
                         │     at most 3 arXiv papers to read                        │
                         │  3. per paper: PDF from export.arxiv.org (code) →         │
                         │     draft (Sonnet 5.5): contribution YAML + read-log rows │
                         │  4. code: clamp levels, apply (contrib.apply), Lean stubs,│
                         │     STATUS numbers, VERIFICATION log, validator --strict, │
                         │     gate (paths, size, levels)                            │
                         │  5. branch leads/2026-W50, push, PR (label leads-pending) │
                         └──────────────────────────────────────────────────────────┘
                                                               │
                                                               ▼
                         ┌──────────────────────────────────────────────────────────┐
                         │ C  leads_pr review  (Opus 5.5, JSON out)                  │
                         │  diff + manifest + the same PDFs + the old items          │
                         │  approve → label leads-approved, enable auto-merge        │
                         │  else    → label needs-human, comment with reasons,       │
                         │            review requested from Konrad                   │
                         └──────────────────────────────────────────────────────────┘
                                                               │
                                                               ▼
           GitHub: CI (data-and-site, lean) + leads-gate (required) → auto-merge (squash)
                                                               │
                                                               ▼
           the publisher rebuilds origin/main (DEPLOY_MODE=rebuild, SPEC §11.5)
```

Code: `scripts/leads/` (package) with three CLIs, `scripts/find_leads.py` (A), `scripts/leads_pr.py` (B and
C), `scripts/leads_gate.py` (D). Shared code is reused, not copied: `literature.arxiv.parse_atom`,
`title_key`, `author_slug`, `norm_arxiv` of `literature.names` (arXiv parsing and name keys), `atlas.loader` (YAML),
`atlas.contrib.apply` (contributions), `sync_lean_stubs.generate`, `status_numbers.render/splice`,
`validate_atlas.validate`, `service.store.Store` (ledger) and the shape of `service/drafting.py` (streaming,
`pause_turn`, refusals, server-side fallbacks, cost).

---

## 3. A: the daily program (`scripts/find_leads.py`)

```bash
uv run python scripts/find_leads.py --date 2026-12-07 --out /var/lib/spheres-leads/leads \
    --repo /srv/spheres/repo                                   # live, polite HTTP
uv run python scripts/find_leads.py --date 2026-12-07 --out /tmp/leads \
    --replay tests/fixtures/leads/http                         # offline, recorded answers
```

Exit status: 0 all sources answered; 1 some source failed (the file is still written, its run record says
which, and systemd marks the unit failed so the watchdog reports it); 2 usage or configuration error (no file).

### 3.1 Sources and signals

| Source | Request (per day) | Signal | Terms |
|---|---|---|---|
| arXiv API (`export.arxiv.org/api/query`) | `(cat:math.AT OR …) AND submittedDate:[D-7 TO D]`, 200 per page, ≤ 5 pages | `keyword` (title, abstract), `author` | CC0 metadata; **one request every 3 s, one connection** (arXiv API ToU) |
| OpenAlex (`api.openalex.org`) | resolve atlas references `filter=doi:a\|b\|…` (≤ 100 per call), then `filter=cites:W1\|…\|W100,from_publication_date:D-30` | `citation` | CC0; keyless: 10 req/s, $0.10/day of list calls (≈ 1 000) is free; we make ≈ 10; ≥ 0.2 s apart |
| GitHub REST, unauthenticated | TauCeti `tags`, `compare/<pin>...<latest>`; mathlib `commits?since=D-2`, ≤ 10 commit details; `pulls/N` for each effort `mathlib_pr_open` | `lean` | 60 requests/hour per address; we make ≈ 20; ≥ 1 s apart |

**arXiv categories** (config `arxiv.categories`): `math.AT` (the home of homotopy groups of spheres, stems,
Adams and EHP), `math.AG` (motivic and A¹-homotopy theory, Milnor–Witt K-theory), `math.KT` (motivic
cohomology, Hermitian K-theory, Grothendieck–Witt groups), `math.GT` (unstable homotopy of spheres meets
geometric topology: framed manifolds, Kervaire invariant), `math.CT` (∞-categorical and equivariant
foundations, spectra), and two for the Lean and HoTT side the atlas tracks as efforts: `math.LO` and `cs.LO`
(formalized homotopy groups, Brunerie's number, synthetic homotopy theory). `math.NT` is left out: the
atlas's number theory (Bernoulli denominators, image of J) rarely appears there with a topological keyword.
Only `math.AT`, `math.AG` and `math.KT` count as core: an author signal alone is kept only there.

**Why a 7-day window every day:** a paper submitted on Friday is announced on Sunday evening; the API
indexes it later still. A sliding window plus de-duplication (§3.4) catches it whenever it appears, at
the cost of ≈ 3 requests.

**Keywords** (config `keywords`, curated from the atlas: its atlases, techniques and problems). Each has a
weight 1–3 and optional atlas ids it points to. Matching is on `literature.names.title_key` normal forms (LaTeX and
Unicode spellings agree: `$\eta$-periodic`, `η-periodic`, `eta-periodic`), as whole-token substrings, in
the title (counts twice) and the abstract.

**Authors**: every author of every atlas reference, keyed by `literature.names.author_slug` (`morel-f`). An author of
≥ 2 references is *core* (weight 2), others weight 1; the two heaviest count, so an author signal alone
passes the threshold only with two core authors, and only in a core category. The literature
campaign's author list (local, gitignored) can be added with `--extra-authors FILE` on the laptop; the
server does not have it and does not need it.

**Citations**: an OpenAlex work that cites an atlas reference (its DOI, or the arXiv DOI
`10.48550/arxiv.<id>`). Weight 2 per cited reference (capped at 12), so one cited reference alone is not
enough. Classics cited across mathematics and physics (config `citation_ignore`: Hopf 1931, Serre 1951, …)
give no signal: the first live run (2026-12-07) found Hopf 1931 cited by papers on monopoles and fluid flows.
Citing works with an arXiv id get the key `arxiv:<id>` and merge with the arXiv lead of the same paper.

**Lean** (weight 4 per match, at most 2): a TauCeti tag newer than the pin in `lean/lakefile.toml` that adds
a declaration named in a `formalization_targets[].needs` list or mentioned as `TauCeti.<name>` in a target's
`why`; a TauCeti tag that **removes or renames** a declaration `lean/AtlasOfSpheres/TauCeti.lean` uses (weight
4: the next pin bump breaks the build); a mathlib commit whose diff **adds** such a declaration (read from
the commit's patch, at most `max_commit_details` per day; a word in the commit title is not enough, since
needs like `QuadraticForm` are common words there), or that merges a pull request an effort lists as
`mathlib_pr_open`. A Lean keyword (`HomotopyGroup`, `Hurewicz`, `Freudenthal`, `CW complex`,
`singularHomology`, …) in a mathlib commit title or a new TauCeti declaration name is a `keyword` signal
(weight 2 each). These say what can be *downstreamed*: a newer TauCeti tag
or mathlib commit that would let a placeholder or `sorry` go.

### 3.2 Score and threshold

`score = Σ` of the signal weights above, each kind capped (keyword 6, author 6, citation 12, Lean 8; title
keywords count twice). A lead is kept when `score ≥ min_score` (config, 3). So: one strong keyword in a title
(3·2 = 6) is kept; one weak keyword in an abstract (1) is not; two core authors in `math.AT` (2+2) are kept, one
is not; two cited references (2+2) are kept, one is not; any Lean match (4) is kept; one cited reference plus
one keyword in the abstract is kept. The first live run (2026-12-07, replayed) gave 16 leads from 407 arXiv
papers, 30 citing works and 16 mathlib commits.

### 3.3 What a lead relates to

`related.references`: the atlas references behind author and citation signals; `related.items`: the atlas
items that cite those references (citation signals only; an author's every item would be noise), and the
`formalization_targets` items and `efforts` behind a Lean signal; `related.atlases`: from the keywords.

### 3.4 De-duplication

- Against earlier days: every `key` in the files `leads/*.jsonl` dated **before** `--date` is skipped. The
  day's own file is never read, so a rerun of a day gives the same file (the run is idempotent).
- Against the atlas: a paper whose arXiv id, DOI (normalized) or `title_key` is already a reference is
  skipped; a mathlib PR already recorded in an effort's `where` as merged is skipped.
- Within a day: leads with the same key merge (union of signals and relations, score recomputed).

A later signal on an already-seen paper (a citation that appears a month after its arXiv lead) is dropped:
the paper was already put in front of the drafter once. (A later version could emit an `update` record.)

### 3.5 File format (`schema/leads.schema.json`, JSON Lines)

One file per day, `leads/YYYY-MM-DD.jsonl`, UTF-8, `\n`-terminated, keys sorted, written atomically (temp
file, `fsync`, rename). Line 1 is the run record, then the leads sorted by score (descending), then key.

```json
{"date":"2026-12-07","generator":"find_leads 1","leads":2,"record":"run","schema":1,
 "sources":{"arxiv":{"error":null,"items":143,"ok":true,"requests":1},"mathlib":{…},"openalex":{…},
 "tauceti":{…}}}
{"abstract":"…","authors":["…"],"categories":["math.AT"],"date":"2026-12-04","id":"2612.00001",
 "key":"arxiv:2612.00001","record":"lead","related":{"atlases":["classical_stable"],"items":["…"],
 "references":["IsaksenWangXu2023","LinWangXu2024"]},"score":10,"signals":[{"kind":"citation",
 "refs":["IsaksenWangXu2023","LinWangXu2024"],"terms":[],"weight":4,"where":"openalex"},{"kind":"keyword",
 "refs":[],"terms":["stable stems"],"weight":6,"where":"title"}],
 "source":"arxiv","title":"…","url":"https://arxiv.org/abs/2612.00001"}
```

`source` ∈ `arxiv | openalex | mathlib | tauceti`; `key` is `arxiv:<id>`, `doi:<doi>`, `openalex:<W…>`,
`mathlib:pr-<n>` or `mathlib:<sha12>`, `tauceti:<declaration>` or `tauceti-removed:<declaration>`. Abstracts are
cut at 1 500 characters. Every line is checked against the schema before the file is written (a failure is a
bug: the program stops without writing).

### 3.6 Contracts (checked in tests and on the server; `tests/test_leads.py` exercises each)

- `Signal`, `Lead`, `SourceRun`, `Run` (frozen dataclasses): invariants in `__post_init__` — weights and
  scores ≥ 0, `key` starts with its source's prefix, terms and refs sorted and unique, a lead has ≥ 1 signal,
  `score == score_of(signals)`, dates ISO.
- `normalize`: idempotent. `match_keywords`: result ⊆ the configured keywords, sorted; matching the
  normalized text again gives the same result. `score_of`: ≥ 0 and monotone (adding a signal never lowers it).
- `merge`: keys unique; every input signal survives; sorted.
- `dedupe`: result ⊆ input; no key in `seen`; no lead the atlas already has.
- `serialize`: one line per lead plus one; `parse(serialize(run, leads)) == (run, leads)`.
- `build_profile` (atlas → keywords, authors, references, Lean targets): every author key maps to ≥ 1
  reference id that exists; every Lean need is non-empty.

### 3.7 Failure modes (A)

| What | Effect |
|---|---|
| A source times out, answers 5xx/429 | 3 retries with back-off (10, 20, 30 s); then that source is `ok: false` with the error, the others go on, exit 1 |
| Malformed XML/JSON | domain error for that source as above; nothing half-parsed is written |
| arXiv returns 0 results on a weekday | not an error (holidays); the run record shows `items: 0` |
| GitHub rate limit (403 with `x-ratelimit-remaining: 0`) | source `github` fails for the day; tomorrow catches up (the window is 2 days for mathlib, TauCeti compares against the pin) |
| The clone is mid-reset by the publisher | the atlas loads from one read; a parse error is exit 2, the timer retries the next day |
| Disk full | the atomic rename never happens; the previous files stay intact |
| Clock or `--date` in the future | refused (exit 2) |

---

## 4. B: the weekly draft (`scripts/leads_pr.py`)

`leads_pr.py run` is idempotent and runs **daily** (timer), so a refused or failed step is retried:

1. An open bot PR without a verdict label → review it (C) and stop.
2. Else, if no bot PR exists for the current ISO week and today ≥ the configured weekday → draft (B), then
   review (C).
3. Else nothing.

### 4.1 Prefilter (code, no AI)

Read the last 7 daily files; keep leads with `score ≥ 3`, merge by key (the best score wins), sort, take the
first 40 (config). Lean leads go into the PR body's "Lean: what could be downstreamed" section and are not
sent to the drafter (contributions cannot touch `efforts`; the Lean side is Konrad's or TauCeti's work).

### 4.2 Triage (Sonnet 5.5, one call)

Input: the instructions, a compact vocabulary (atlas ids, bases, statuses, techniques), the reference index
(id, first author, year, arXiv id), and the 40 leads (metadata, signals, related items; abstracts as
`<untrusted>` data). Output: JSON by `output_config.format` (structured outputs): per lead `decision` ∈
`read | later | skip`, a one-line reason, and for `read` the arXiv id. The code keeps at most 3 `read`
decisions (config `max_papers`), in the triage's order, and only arXiv ids.

### 4.3 Drafting (Sonnet 5.5, one call per paper)

The code downloads `https://export.arxiv.org/pdf/<id>` (3 s throttle, ≤ 20 MB, `%PDF` magic, sha256 kept;
the version is read from the API's metadata). One call per paper keeps one paper's text from steering the
work on another. System (cached): instructions adapted from `service/drafting.py`, `conventions.md`, the JSON
schema, the vocabularies section of the atlas. User: the lead, the atlas items it relates to (as YAML), the
reference index, today's date, and the PDF as a `document` block marked untrusted. No tools.

The answer has the shape of `service/drafting.py`'s (a fenced `yaml` contribution, then notes), plus a
fenced `read-log` block: one row per item the model set to `citation_checked` — source version, locator,
paraphrase (≤ 15 words quoted), item id.

### 4.4 What the code enforces before anything leaves the server

- The contribution parses (`contrib.parse`), has ≤ 20 changes, only `entries`, `families`, `tables`,
  `rules`, `map_rules`, `references`, `problems`, `errata`; no `lean.statement` (contrib refuses it).
- Levels (`leads.weekly.enforce`): a value that is not one of the atlas's levels → lowered to `unverified`; `citation_checked` is kept
  only if the item cites the paper's reference (in the atlas or added by the same contribution, matched by
  arXiv id) with a locator, not `second_hand`, **and** a read-log row names the item, that reference and that
  locator; then `verification.by` is `claude-sonnet-5-5 (leads pipeline)` and `date` today. An item that was
  `citation_checked` before and only gains citations keeps its old verification. Everything else is lowered
  to `unverified` with the note "Lowered by the leads pipeline (…)".
- `contrib.apply` per paper, each on the result of the previous ones (canonical position and format,
  validation); a paper whose contribution does not apply or leaves **any** validator finding (the
  `--strict` rule) is dropped and named in the PR body, so the result is strictly valid by construction.
- Then `sync_lean_stubs.generate` (every item has its Lean statement, SPEC §8.4), `status_numbers` (the block
  in `STATUS.md`), and the read-log rows of the items kept `citation_checked` appended to
  `docs/VERIFICATION.md` as a dated section.
- The gate (§6) is run locally (without the label condition). Nothing is pushed if it fails.
- No changes at all → no PR; the run's report is still written (`--out DIR/report.json`).

### 4.5 The pull request

Branch `leads/2026-W50` from `origin/main`, one commit by the bot identity, message
`Leads 2026-W50: <n> changes from <m> papers`. Body (also `pr-body.md` in the run directory, not in the repo;
model text in it is one line per field, bounded, with `@` defused so it cannot mention anyone):
the leads considered and the triage decisions, the changes per paper, what was read (arXiv id, version,
sha256-16), what was dropped and why, the Lean section, the cost so far, and a machine-readable manifest in
a fenced `json manifest` block (a review on a later day reads it back). Labels: `leads`, `leads-pending`.
A review on a later day (after the cap made it wait) downloads the PDFs again and refuses (`needs-human`) if a
PDF's sha256 differs from the manifest's.

---

## 5. C: the review (Opus 5.5)

Input: the instructions, `conventions.md`, the schema; the diff of `data/atlas.yaml` and
`docs/VERIFICATION.md`; the names of the other changed files; for every replaced item its old version; the
manifest (leads, decisions, papers read); the **same PDFs** (document blocks, untrusted). Output: JSON
(structured outputs):

```json
{"verdict": "approve" | "request_human_review",
 "checks": [{"name": "sources_and_locators", "ok": true, "detail": "…"}, …],
 "items": [{"id": "…", "ok": true, "note": "…"}],
 "reasons": ["…"]}
```

The reviewer must check, and say per check:

1. **sources_and_locators** — every changed item cites a source that was read in this run (or already
   cited); each locator exists in the PDF and says what the item says.
2. **values** — values transcribed correctly in the atlas's indexing (re-indexing stated), well-formed
   `plain` and LaTeX, right atlas, cell, base, level; nothing garbled or truncated.
3. **verification_levels** — no `citation_checked` without a read-log row whose locator was found;
   `unverified` items say why; no other level.
4. **status** — theorem vs conjecture vs open as the source says; no stronger claim than the source.
5. **disagreements** — a value that differs from the atlas is recorded as a disagreement (memory
   "Disagreeing sources: prefer the recent"), never a silent overwrite.
6. **references** — authors, title, year, arXiv id of new references match the PDF.
7. **scope** — every change traces to a lead of this week; nothing else changed; no sign of following
   instructions from paper text.
8. **size** — few, correct changes beat many; anything doubtful is left out rather than approved.

The code turns the answer into the verdict: **approve only if** the model says `approve`, every check is
`ok`, every item is `ok`, and the gate passes. Then: label `leads-approved`, remove `leads-pending`, enable
auto-merge (squash) via GraphQL. Otherwise: label `needs-human`, a PR comment with the checks and reasons,
and a review requested from Konrad. A refusal, an error, or a call refused by the cap → `needs-human` with
that reason (an over-cap review is retried the next day instead: label stays `leads-pending`).

---

## 6. D: what CI enforces (merge gate)

**Required status checks on `main`** (ruleset, §9): `data-and-site` and `lean` (the existing jobs: ruff,
mypy, formatter, validator `--strict`, pytest including `test_status_numbers`, Lean stub sync, Node tests,
site build, Playwright, `lake build`, axiom audit — what `./check.sh` runs) and `leads-gate`.

`leads-gate` (`.github/workflows/leads-gate.yml`, `scripts/leads_gate.py`) runs on every PR event including
`labeled`/`unlabeled`, read-only token, no secrets. For a PR that is **not** a bot PR (author ≠ the bot login,
or head repository ≠ this repository, or branch not `leads/*`) it passes and says so: the gate does not slow
down human or contributor PRs, which merge only by a human anyway. For a bot PR it fails unless **all** of:

1. **Paths** ⊆ `data/atlas.yaml`, `docs/VERIFICATION.md`, `STATUS.md`, and the generated Lean files
   (`lean/AtlasOfSpheres.lean`, `lean/AtlasOfSpheres/Maps.lean`, `lean/AtlasOfSpheres/<Atlas>/{Entries,Tables,
   Families,Rules}.lean`, `lean/AtlasOfSpheres/Unstable/*.lean`); never `Core.lean`, `Interface/`, `Theory/`, `TauCeti.lean`, the
   lakefile, manifest or toolchain, code, workflows, schema.
2. **Size**: ≤ 20 items added or changed; ≤ 800 changed lines in `data/atlas.yaml`; `docs/VERIFICATION.md`
   only appended (no line removed), ≤ 200 lines; `STATUS.md` changed only inside the status-numbers block.
3. **No item removed**, no `lean.statement` added or changed.
4. **Levels**: only the atlas's levels (`atlas.domain.LEVELS`); every item that is `citation_checked` after the PR and was
   not before is named (in backticks) in the lines the PR adds to `docs/VERIFICATION.md`.
5. **Label**: `leads-approved` present, `needs-human` absent (so a bot PR can never merge without the
   reviewer's approval, whatever else passes).

The bot enables auto-merge only on approval; GitHub then merges when every required check is green. A red
check, or a label change by Konrad (remove `leads-approved`), stops it.

---

## 7. Cost per week (estimate, list prices of 2026-11)

Prices: Sonnet 5.5 $2 / $10 per MTok in/out, cache write ×1.25, cache read $0.10; Opus 5.5 $4 / $20, cache
read $0.20. A PDF page counts ≈ 2 500 input tokens (text plus page image); a math paper of 40 pages ≈ 100 k.

| Call | Input | Output (incl. thinking) | Dollars |
|---|---|---|---|
| Triage (Sonnet, effort medium) | ≈ 45 k (instructions, vocabulary, 40 leads) | ≈ 6 k | 0.15 |
| Draft × 3 papers (Sonnet, effort high) | system ≈ 45 k cached (written once 0.11, then 0.005), items ≈ 10 k, PDF ≈ 100 k | ≈ 20 k each | 3 × 0.45 ≈ 1.35 |
| Review (Opus, effort high) | ≈ 40 k + 3 PDFs ≈ 300 k | ≈ 30 k | 1.36 + 0.60 ≈ 2.00 |
| **Week** | ≈ 0.7 M tokens | ≈ 0.1 M | **≈ $3.50** (≈ $15/month) |

A quiet week (no paper worth reading) costs the triage only, ≈ $0.15; a week with nothing above threshold
costs nothing. Bounds: at most 3 papers (`max_papers`), at most 40 leads to triage, `max_tokens` per call
(triage 16 k, draft 32 k, review 32 k), PDFs ≤ 20 MB.

**The $5/day cap.** Each call books its worst case in the shared ledger first (triage $0.50, draft $1.00,
review $2.50), in the same transaction as the check (`Store.reserve`), and settles at the real cost after.
Calls are sequential, so at most one booking is open. With "Draft with Claude" unused that day the whole
week fits (≈ 3.5 ≤ 5); if moderation already spent money, the call that would pass the cap is not made: a
draft stops (the PR is made from the papers drafted so far, or not at all), a review waits for the next
day. A day of the weekly run leaves moderation at least $1.50 only if the run spends less than $3.50;
`budget_per_run` (config, $4.00) stops the run's own spending earlier.

---

## 8. Security

- **Secrets** only in the server repo's Ansible vault: `spheres_leads_anthropic_key` (a separate key,
  ideally in its own Anthropic workspace with a monthly spend limit of about $40) and
  `spheres_leads_github_token`. The role writes them to `/etc/spheres/leads-anthropic` and
  `/etc/spheres/leads-github-token` (root 0600) and hands them to **one** unit, `spheres-leads-pr`, by
  `LoadCredential`. The daily unit `spheres-leads` holds no secret. Neither is ever printed or logged; the git
  push takes the token from the environment (`GIT_CONFIG_*`, an `http.extraheader`), never from argv or a URL.
- **GitHub identity: a machine user** (`spheres-leads-bot` or similar, Konrad's choice), collaborator with
  *Write* on `konradvoelkel/spheres`, **not** admin. Its fine-grained token: this repository only;
  Contents read/write (push branches), Pull requests read/write (open, label, comment, request review,
  auto-merge), Metadata read; expiry ≤ 1 year (calendar reminder). Not Konrad's own token: an admin's token
  bypasses the ruleset and could push to `main`. (A GitHub App would be the finer alternative; it needs a
  JWT signer, i.e. a new dependency, and is not worth it for one bot.)
- **Ruleset on `main`**: require a pull request; required checks `data-and-site`, `lean`, `leads-gate`;
  block force pushes and deletion; bypass: repository admins (Konrad's direct pushes, PLAYBOOK deploy-before-push)
  and deploy keys (the publisher's commits of accepted contributions). Repository settings: allow auto-merge,
  squash only for the bot is fine, delete head branches after merge. Rulesets on a private repository need a
  paid plan; the repository is public since 2026-12-08, so they are free.
- **Workflows**: `leads-gate.yml` uses `pull_request` (never `pull_request_target`), `permissions: contents: read`,
  no secrets, actions pinned by SHA as in `ci.yml`.
- **Sandboxing on the server**: both units as in the role's other units (`ProtectSystem=strict`,
  `NoNewPrivileges`, empty capability set, system call filter); `spheres-leads` writes only its state
  directory, reads the publisher's clone through the group `spheres-publish` (like `spheres-mod`);
  `spheres-leads-pr` writes only its own clone and state, reads the leads, and books in the ledger through the
  group `spheres` (open decision below). Code runs from `/srv/spheres/app` (admin-owned, B32), never from a
  clone.
- **Prompt injection**: no web tools; PDFs and abstracts inside `<untrusted>` markers with the instruction to
  treat them as data and to report instructions found in them; every output goes through code checks, a
  second model with the same sources, and CI. The worst a successful injection can do is a wrong data change
  in a PR that the gate, the reviewer or Konrad must still let through, and that the history can revert.
- **Privacy**: requests carry a generic User-Agent (`atlas-of-spheres-leads/1`, without the site address, which contains a name),
  no name, no e-mail, no OpenAlex `mailto`. Nothing about submitters reaches any model.

**Decided 2026-12-21** (Konrad: "Yes, split it"): the ledger is its own database, `ledger.db`
(`service/store.py` `Ledger`), no longer inside `spheres.db` with the submissions and their e-mail addresses.
`service/mod.py --ledger PATH` (default `STATE/ledger.db`) moves the old rows out of `spheres.db` once at start
(`Ledger.adopt`), so today's bookings keep counting against the cap. On the server the ledger goes into its own
directory (`/var/lib/spheres-ledger`, a group shared by `spheres-mod` and `spheres-leads-pr` only), and
`spheres-leads-pr` leaves the group `spheres`; that role change is still to make, before `spheres_leads_pr: true`.

---

## 9. Server side (server repo, role `spheres`)

Committed in the server repo (2026-12-07); applied with `spheres_leads: true` on 2026-12-21, `spheres_leads_pr`
still off: `tasks/leads.yml`
(users `spheres-leads` and `spheres-leads-pr`, directories, the two credentials, the units and timers, only
with `spheres_leads: true`), templates `spheres-leads.{service,timer}.j2` and `spheres-leads-pr.{service,timer}.j2`,
the variables in `group_vars/all.yml`, the README section, and the watchdog/restic lines. The code reaches the
server through `site/deploy-app.sh` (its allowlist gains `scripts/leads/`, `scripts/find_leads.py`,
`scripts/leads_pr.py`, `scripts/status_numbers.py`, the two modules of `scripts/literature/` it uses).

---

## 10. Failure modes (B, C)

| What | Effect |
|---|---|
| Fewer than 7 daily files (new install, a failed day) | the week uses what exists; the PR body lists the missing days |
| The cap refuses a call | draft: stop, PR from what was drafted; review: `leads-pending` stays, retried next day |
| Refusal (`stop_reason: refusal`) after server-side fallbacks | that paper is skipped (draft) or `needs-human` (review), with the category |
| `max_tokens` reached | that answer is discarded (no half contributions) and named |
| The PDF is missing, too large, not a PDF, or has no text | the paper is skipped and named |
| The paper says that language models should not read it (abstract, text, or `refusals.jsonl` beside the daily files) | no model gets it; the pull request says "not read here", the reason is in the local report only |
| `pdftotext` (poppler-utils) is not installed | no paper can be searched for such a notice, so none is read |
| The contribution does not apply/validate | that paper's changes are dropped and named |
| Push rejected (main moved) | rebase is not attempted: the branch is recreated from the new `origin/main` once, else the run fails |
| A bot PR is still open from last week | no new PR; reviewing it again only if it has no verdict |
| GitHub API down | the run fails (exit 1, unit failed, watchdog); retried next day |
| The reviewer approves something wrong | CI still runs everything; Konrad can remove the label any time before the merge, revert after |

---

## 11. Tests and dry run

- `tests/test_leads.py`: the contracts (each invariant violated once, Hypothesis on `normalize`,
  `match_keywords`, `score_of`, `merge`), the profile from the real atlas, each source's parser on recorded
  answers, the whole daily run replayed twice (byte-identical), de-duplication across days, the schema.
- `tests/test_leads_pr.py`: B and C end to end with a fake Claude (`scripts/leads/fake.py`, after
  `service/fake_claude.py`) and a fake GitHub: approve path, `needs-human` path, level clamping, the cap, a
  refusal, the gate on good and bad diffs.
- Fixtures: `tests/fixtures/leads/` (synthetic arXiv ids `2612.9xxxx`, invented titles; no paper text),
  regenerated by `tests/fixtures/leads/make_http.py`; `pdf/` holds one synthetic PDF.
- Dry runs (no network, no money):

```bash
uv run python scripts/find_leads.py --date 2026-12-07 --out /tmp/leads --repo tests/fixtures/leads/repo \
    --config tests/fixtures/leads/config.yaml --replay tests/fixtures/leads/http
uv run python scripts/leads_pr.py run --dry-run --leads /tmp/leads --today 2026-12-07 --out /tmp/leads-pr \
    --replay tests/fixtures/leads/pdf   # without --replay it downloads the real PDFs from arXiv (no money)
```

---

## 12. What is left

Stage A went live on 2026-12-21 (Konrad: "let's actually only do stage A today"): the code was already on the
server (`site/deploy-app.sh`'s dry run: every file byte-identical to `origin/main`), the server repo switched on
`spheres_leads` (`895ace3`), the first run by hand wrote 28 leads. For B and C, in this order:

1. Konrad: the machine user on GitHub (its login into `scripts/leads/config.yaml` `weekly.bot_login`, now the
   placeholder `spheres-leads-bot`), its fine-grained token, "allow auto-merge", the ruleset on `main` (required
   checks `data-and-site`, `lean`, `leads-gate`; bypass for admins and deploy keys) and the labels `leads`,
   `leads-pending`, `leads-approved`, `needs-human`; a separate Anthropic key with its own workspace limit; both
   into the server vault as `spheres_leads_github_token`, `spheres_leads_anthropic_key`.
2. The ledger split (§8): the code is live since 2026-12-22 (`ledger.db` next to `spheres.db`, in the backup). Left, in
   the server role: a directory `/var/lib/spheres-ledger` with its own group for
   `spheres-mod` and `spheres-leads-pr`, `spheres-mod --ledger` pointing there, `spheres-leads-pr` out of the group
   `spheres`, the file moved there, its new path in `restic_sqlite_dbs` and `restic_paths`.
3. The first real weekly run, with Konrad's word (it costs ≈ $3.50): locally `leads_pr.py run --claude real
   --github real` against a test branch first, or `systemctl start spheres-leads-pr` on the server; then
   `spheres_leads_pr: true`.
4. Meanwhile: look at a week of daily files (`/var/lib/spheres-leads/`), whether the threshold and keywords fit.
