#!/usr/bin/env bash
# Everything CI runs; the pre-push hook calls this. The checks run side by side (research/fast-ci.md): first the quick
# ones, then the Lean build if it is due, then the tests beside the site and its browser tests. A check's output is
# shown when it fails, in full in build/check/NAME.log. Exit non-zero if one fails; the later stages do not start then.
# The Lean build (it needs the ~7 GB mathlib cache in lean/.lake): LEAN=1 always, LEAN=0 never, and by default
# only when lean/ differs from origin/main or has uncommitted changes (CI's lean job goes by the inputs, scripts/lean_key.py).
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

logs=build/check
rm -rf "$logs"
mkdir -p "$logs"
pids=() names=()
# interrupted: stop the checks with all their children (else the browser tests' server stays and keeps the port)
stop_tree() {
  local child
  for child in $(pgrep -P "$1" || true); do stop_tree "$child"; done
  [ "$1" = $$ ] || kill "$1" 2>/dev/null || true
}
trap 'trap - INT TERM; stop_tree $$; exit 130' INT TERM

# start NAME CMD...: run a check in the background, its output in a log
start() {
  local name=$1
  shift
  (
    SECONDS=0 code=0
    # In a shell of its own and outside of any `if`: there `set -e` is ignored, and a failed build with a command after
    # it would pass.
    set +e
    (
      set -euo pipefail
      "$@"
    ) >"$logs/$name.log" 2>&1
    code=$?
    if [ "$code" = 0 ]; then
      echo "check.sh: $name ok (${SECONDS} s)"
    else
      echo "check.sh: $name FAILED (${SECONDS} s), $logs/$name.log ends with:"
      tail -n 60 "$logs/$name.log" | cut -c1-400
    fi
    exit "$code"
  ) &
  pids+=($!)
  names+=("$name")
}

# finish: wait for the checks started since the last call; stop if one failed
finish() {
  local bad=() i
  for i in "${!pids[@]}"; do
    wait "${pids[$i]}" || bad+=("${names[$i]}")
  done
  pids=() names=()
  if [ ${#bad[@]} -gt 0 ]; then
    echo "check.sh: failed: ${bad[*]}" >&2
    exit 1
  fi
}

ruff() { uv run ruff check . && uv run ruff format --check .; }
lean_changed() {
  ! git diff --quiet origin/main -- lean/ 2>/dev/null || [ -n "$(git status --porcelain -- lean/)" ]
}
lean() {
  (cd lean && lake exe cache get && lake build)
  uv run python scripts/sync_lean_stubs.py --status-from-lean
  # the areas whose debt report is a test owe nothing (scripts/lean_debt.py, `CLEAN`)
  uv run python scripts/lean_debt.py export && uv run python scripts/lean_debt.py check
}
# The site with the write path, as the end-to-end tests need it; no compressed siblings (no test reads them).
site() {
  E2E_NO_REPO=1 PRECOMPRESS=0 site/build.sh
  # the committed raster icons were drawn from the current logo SVGs (web/icons.mjs)
  node web/icons.mjs --check
}
# the committed preview images still show what this build would draw (web/og.mjs); like the graph and the counts,
# they are the integrator's: a lane's new proof changes them, so LANE=1 does not compare them
previews() { if [ "${LANE:-}" != 1 ]; then node web/og.mjs --check; fi; }

uv sync --frozen
# npm ci only when package-lock.json changed since the last install (a stamp in node_modules/).
lock=$(sha256sum package-lock.json | cut -c1-64)
if [ "$(cat node_modules/.spheres-lock-sha256 2>/dev/null)" != "$lock" ]; then
  npm ci --ignore-scripts
  echo "$lock" >node_modules/.spheres-lock-sha256
fi

start ruff ruff
start prettier npm run --silent format:check
start mypy uv run mypy
start stubs uv run python scripts/sync_lean_stubs.py --check
start node-tests npm test
finish

if [ "${LEAN:-auto}" = 1 ] || { [ "${LEAN:-auto}" = auto ] && lean_changed; }; then
  start lean lean
  finish
else
  if [ "${LEAN:-auto}" = auto ]; then why="lean/ unchanged against origin/main"; else why="LEAN=${LEAN}"; fi
  echo "check.sh: Lean build skipped (${why}; LEAN=1 forces it)"
fi

# pytest after the Lean build: with LEAN=1 a test runs the Lean exporter on the built library, and before the
# build that library is the old one (after a merge that adds a module, or a new toolchain, it failed: 2026-12-21).
# It also checks that the data are valid without warnings; the site build checks their canonical format.
# Six cores stay free for the site and the browser: with a worker on every core the whole took longer.
cores=$(nproc)
start pytest uv run pytest -q -n "$((cores > 8 ? cores - 6 : cores))"
start site site
# the browser needs the finished site; if its build failed, `finish` says so and stops here
until_site=0
wait "${pids[1]}" || until_site=$?
[ "$until_site" = 0 ] || finish
start previews previews
# four at a time: with one browser per two cores beside pytest and the previews, the largest pages ran into the time limit
start browser env E2E_NO_REPO=1 npx playwright test --workers=4
finish
if [ "${LANE:-}" = 1 ]; then
  echo "check.sh: all green in ${SECONDS} s (LANE=1: the graph of the proofs, the numbers in prose and the preview images were not checked)"
else
  echo "check.sh: all green in ${SECONDS} s"
fi
