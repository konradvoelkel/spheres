#!/usr/bin/env bash
# Everything CI runs, in the same order; the pre-push hook calls this. LEAN=0 skips the Lean build
# (it needs the ~7 GB mathlib cache in lean/.lake). Exit non-zero on the first failure.
set -euo pipefail
cd "$(dirname "$0")"
uv sync --frozen
uv run ruff check .
uv run ruff format --check .
uv run mypy
uv run python scripts/fmt_atlas.py --check data/atlas.yaml
uv run python scripts/validate_atlas.py data/atlas.yaml schema/atlas.schema.json --strict
uv run pytest -q
uv run python scripts/sync_lean_stubs.py --check
if [ "${LEAN:-1}" = 1 ]; then
  (cd lean && lake exe cache get && lake build)
  uv run python scripts/sync_lean_stubs.py --status-from-lean
fi
npm ci --ignore-scripts
npm test
site/build.sh
npx playwright test
echo "check.sh: all green"
