#!/usr/bin/env bash
# Everything CI runs, in the same order; the pre-push hook calls this. Exit non-zero on the first failure.
# The Lean build (it needs the ~7 GB mathlib cache in lean/.lake): LEAN=1 always, LEAN=0 never, and by default
# only when lean/ differs from origin/main or has uncommitted changes (CI's lean job builds every push anyway).
# Tests run in parallel (pytest-xdist; Konrad, 2026-12-06: "we have to speed this up").
set -euo pipefail
cd "$(dirname "$0")"
uv sync --frozen
uv run ruff check .
uv run ruff format --check .
uv run mypy
uv run python scripts/fmt_atlas.py --check data/atlas.yaml
uv run python scripts/validate_atlas.py data/atlas.yaml schema/atlas.schema.json --strict
uv run pytest -q -n auto
uv run python scripts/sync_lean_stubs.py --check
lean_changed() {
  ! git diff --quiet origin/main -- lean/ 2>/dev/null || [ -n "$(git status --porcelain -- lean/)" ]
}
if [ "${LEAN:-auto}" = 1 ] || { [ "${LEAN:-auto}" = auto ] && lean_changed; }; then
  (cd lean && lake exe cache get && lake build)
  uv run python scripts/sync_lean_stubs.py --status-from-lean
else
  echo "check.sh: Lean build skipped (lean/ unchanged against origin/main; LEAN=1 forces it)"
fi
npm ci --ignore-scripts
npm test
site/build.sh
npx playwright test
echo "check.sh: all green"
