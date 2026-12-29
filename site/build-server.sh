#!/usr/bin/env bash
# The publisher's build on the server (service/publish.py): bring the toolchain in line with the
# lock files, build like site/build.sh, then put the tree into the docroot with the canonical rsync
# line (PLAYBOOK §3.10). The Lean audit cannot be recomputed there (no Lean toolchain on the
# server); site/deploy.sh uploads it next to the rebuild request, or it is taken from the live site.
#   site/build-server.sh /srv/spheres/www [/srv/spheres/incoming/lean-audit.json]
set -euo pipefail
cd "$(dirname "$0")/.."
docroot=${1:?usage: site/build-server.sh DOCROOT [LEAN_AUDIT]}
audit=${2:-$docroot/data/lean-audit.json}
mkdir -p build
rm -f build/lean-audit.json
if [ -f "$audit" ]; then cp "$audit" build/lean-audit.json; fi

# the server's own Python, not the newer one of .python-version (the role allows no downloads)
export UV_PYTHON=${UV_PYTHON:-/usr/bin/python3}
uv sync --frozen --quiet
stamp=node_modules/.lock-sha
want=$(sha256sum package-lock.json | cut -d' ' -f1)
if [ ! -f "$stamp" ] || [ "$(cat "$stamp")" != "$want" ]; then
  npm ci --ignore-scripts --no-audit --no-fund --silent
  echo "$want" > "$stamp"
fi
# the imprint data (gitignored in the repository): the role spheres writes it outside the clone
export SITE_LOCAL_ENV=${SITE_LOCAL_ENV:-/etc/spheres/site.local.env}
site/build.sh
for f in index.html data/atlas.json assets/style.css index.html.br; do
  [ -f "dist/$f" ] || { echo "build-server.sh: dist/$f missing" >&2; exit 1; }
done
# first the new scripts, styles and data, whose names carry a hash, then the pages that name them, last what is no longer used
rsync -a --chmod=D755,F644 dist/assets/ "$docroot/assets/"
rsync -a --chmod=D755,F644 --delete-after dist/ "$docroot/"
