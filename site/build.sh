#!/usr/bin/env bash
# Build the site tree that site/deploy.sh uploads: validate and bundle, render, precompress.
# Output: dist/ (what was checked is what ships). Needs uv, node (after npm ci), brotli, zstd, gzip.
# E2E_NO_REPO=1 also builds the tree of a browser test, the same site with PUBLIC_REPO empty, beside the first (checks and CI):
# built inside the test, it slowed the other tests of its job down and took 20 s there.
# PRECOMPRESS=0 skips the compressed siblings (checks and CI: no test reads them, and they cost minutes);
# site/deploy.sh refuses such a tree.
set -euo pipefail
cd "$(dirname "$0")/.."

uv run python scripts/fmt_atlas.py --check data/atlas.yaml &
formatted=$!
# The marks "proved in Lean" come from lean/proved.txt; build/lean-audit.json, where a Lean build wrote it, is only compared
# (a stale one is reported, and the site is the same with or without it).
audit=()
[ -f build/lean-audit.json ] && audit=(--lean-audit build/lean-audit.json)
uv run python scripts/build_browser_data.py data/atlas.yaml build/atlas-bundle.json --strict "${audit[@]}"
wait "$formatted"
second=
if [ "${E2E_NO_REPO:-0}" = 1 ]; then
  sed 's/^PUBLIC_REPO=.*$/PUBLIC_REPO=/' site/site.env >build/e2e-no-repo.env
  SPHERES_WRITE=0 node web/build.mjs --env build/e2e-no-repo.env --out build/e2e-no-repo >build/e2e-no-repo.log 2>&1 &
  second=$!
fi
node web/build.mjs
if [ -n "$second" ] && ! wait "$second"; then
  echo "build.sh: the tree with PUBLIC_REPO empty failed:" >&2
  cat build/e2e-no-repo.log >&2
  exit 1
fi

if [ "${PRECOMPRESS:-1}" = 0 ]; then
  echo "build.sh: not precompressed (PRECOMPRESS=0); this tree is for checks, not for deploy.sh"
  exit 0
fi
# Caddy serves these with `precompressed br zstd gzip`; a file without siblings would serve stale text.
# One file per job, as many jobs as cores. Not the highest levels: brotli 11 and zstd 19 took 30 times as long, a third of the
# server's build, for files 10 % smaller (2026-12-17).
compress() {
  brotli -f -q 9 -o "$1.br" "$1" && zstd -q -f -12 -o "$1.zst" "$1" && gzip -f -9 -k -n "$1"
}
export -f compress
list=$(mktemp)
trap 'rm -f "$list"' EXIT
find dist -type f \( -name '*.html' -o -name '*.css' -o -name '*.js' -o -name '*.json' -o -name '*.svg' -o -name '*.xml' -o -name '*.txt' \) -print0 >"$list"
n=$(tr -cd '\0' <"$list" | wc -c)
xargs -0 -n 1 -P "$(nproc)" bash -c 'compress "$0"' <"$list"
echo "build.sh: precompressed $n files in dist/"
