#!/usr/bin/env bash
# The fast path before a deploy that goes ahead of its push (DEPLOY_BEFORE_PUSH=1 site/deploy.sh): the data checks,
# the tests in parallel and the build of the tree that ships, a few minutes instead of the full check.sh. The full
# check still runs on the push that follows (pre-push hook) and in CI. Exit non-zero on the first failure.
set -euo pipefail
cd "$(dirname "$0")/.."
if [ -n "$(git status --porcelain -- data/ web/ scripts/ schema/ site/)" ]; then
  echo "quick-check.sh: uncommitted changes in the tree that ships; commit them first" >&2
  exit 1
fi
uv run python scripts/fmt_atlas.py --check data/atlas.yaml
uv run python scripts/validate_atlas.py data/atlas.yaml schema/atlas.schema.json --strict
uv run pytest -q -n auto
npm test
SPHERES_WRITE=0 site/build.sh
echo "quick-check.sh: ready for DRY_RUN=1 DEPLOY_BEFORE_PUSH=1 site/deploy.sh"
