#!/usr/bin/env bash
# Build the site tree that site/deploy.sh uploads: validate, bundle, render, precompress.
# Output: dist/ (what was checked is what ships). Needs uv, node (after npm ci), brotli, zstd, gzip.
set -euo pipefail
cd "$(dirname "$0")/.."

uv run python scripts/validate_atlas.py data/atlas.yaml schema/atlas.schema.json --strict
uv run python scripts/fmt_atlas.py --check data/atlas.yaml
audit=()
[ -f build/lean-audit.json ] && audit=(--lean-audit build/lean-audit.json)
uv run python scripts/build_browser_data.py data/atlas.yaml build/atlas-bundle.json "${audit[@]}"
node web/build.mjs

# Caddy serves these with `precompressed br zstd gzip`; a file without siblings would serve stale text.
n=0
while IFS= read -r -d '' f; do
  brotli -f -q 11 -o "$f.br" "$f"
  zstd -q -f -19 -o "$f.zst" "$f"
  gzip -f -9 -k -n "$f"
  n=$((n + 1))
done < <(find dist -type f \( -name '*.html' -o -name '*.css' -o -name '*.js' -o -name '*.json' -o -name '*.svg' -o -name '*.xml' -o -name '*.txt' \) -print0)
echo "build.sh: precompressed $n files in dist/"
