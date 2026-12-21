#!/usr/bin/env bash
# Everything CI runs, in the same order; the pre-push hook calls this. Exit non-zero on the first failure.
# The Lean build (it needs the ~7 GB mathlib cache in lean/.lake): LEAN=1 always, LEAN=0 never, and by default
# only when lean/ differs from origin/main or has uncommitted changes (CI's lean job builds every push anyway).
# Tests run in parallel (pytest-xdist; Konrad, 2026-12-06: "we have to speed this up").
# LANE=1: a branch that works beside others (lean/README.md, "Working in parallel"). The graph of the proofs
# (web/content/lean-history.json) and the counts of statements and proofs in prose are written by the integrator
# only, so with LANE=1 they are not compared with the Lean files. Without it they are: on the trunk the check
# fails until `uv run python scripts/lean_bookkeeping.py` has run.
set -euo pipefail
cd "$(dirname "$0")"
# Run from the pre-push hook, git exports GIT_DIR and friends for this repository. A test that creates its own git
# repository would inherit them and act on this one: `git init --bare` set core.bare = true here (2026-12-07).
unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE GIT_OBJECT_DIRECTORY GIT_ALTERNATE_OBJECT_DIRECTORIES GIT_COMMON_DIR \
  GIT_PREFIX GIT_QUARANTINE_PATH GIT_NAMESPACE
uv sync --frozen
uv run ruff check .
uv run ruff format --check .
uv run mypy
uv run python scripts/sync_lean_stubs.py --check
lean_changed() {
  ! git diff --quiet origin/main -- lean/ 2>/dev/null || [ -n "$(git status --porcelain -- lean/)" ]
}
if [ "${LEAN:-auto}" = 1 ] || { [ "${LEAN:-auto}" = auto ] && lean_changed; }; then
  (cd lean && lake exe cache get && lake build)
  uv run python scripts/sync_lean_stubs.py --status-from-lean
  # the areas whose debt report is a test owe nothing (scripts/lean_debt.py, `CLEAN`)
  uv run python scripts/lean_debt.py export && uv run python scripts/lean_debt.py check
else
  echo "check.sh: Lean build skipped (lean/ unchanged against origin/main; LEAN=1 forces it)"
fi
# pytest after the Lean build: with LEAN=1 a test runs the Lean exporter on the built library, and before the
# build that library is the old one (after a merge that adds a module, or a new toolchain, it failed: 2026-12-21)
# pytest also checks the data (valid without warnings, canonical format), and so does the site build
uv run pytest -q -n auto
# npm ci only when package-lock.json changed since the last install (a stamp in node_modules/).
lock=$(sha256sum package-lock.json | cut -c1-64)
if [ "$(cat node_modules/.spheres-lock-sha256 2>/dev/null)" != "$lock" ]; then
  npm ci --ignore-scripts
  echo "$lock" >node_modules/.spheres-lock-sha256
fi
npm test
# The site with the write path, as the end-to-end tests need it; no compressed siblings (no test reads them).
PRECOMPRESS=0 site/build.sh
# the committed preview images still show what this build would draw (web/og.mjs); like the graph and the counts,
# they are the integrator's: a lane's new proof changes them, so LANE=1 does not compare them
if [ "${LANE:-}" != 1 ]; then node web/og.mjs --check; fi
# the committed raster icons were drawn from the current logo SVGs (web/icons.mjs)
node web/icons.mjs --check
npx playwright test
if [ "${LANE:-}" = 1 ]; then
  echo "check.sh: all green (LANE=1: the graph of the proofs, the numbers in prose and the preview images were not checked)"
else
  echo "check.sh: all green"
fi
