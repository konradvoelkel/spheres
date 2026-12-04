#!/usr/bin/env bash
# Upload the tree built by site/build.sh to the server's docroot. Caddy, DNS, headers and the
# certificate belong to the server repo (~/files/work/server, role spheres); this script only
# delivers files. It does not build: what ships is exactly the tree that was checked.
# Every real run needs Konrad's go-ahead.
#
# Environment:
#   VPS_HOST     user@<server>, in the gitignored site/deploy.local.env (the environment wins)
#   VPS_WWW      /srv/spheres/www
#   SPHERES_OUT  the built tree, default dist/
#   DRY_RUN=1    show what rsync would do, upload nothing. Any other non-empty value is refused:
#                DRY_RUN=0 would still be a dry run (PLAYBOOK §3.10). The real run: env -u DRY_RUN site/deploy.sh
set -euo pipefail
cd "$(dirname "$0")"
if [ -n "${DRY_RUN+x}" ] && [ "${DRY_RUN}" != "1" ]; then
  echo "deploy.sh: DRY_RUN must be 1 or unset, not '${DRY_RUN}'" >&2
  exit 2
fi
given_host=${VPS_HOST-}
[ -f ./deploy.local.env ] && . ./deploy.local.env
VPS_HOST=${given_host:-${VPS_HOST-}}
VPS_HOST=${VPS_HOST:?set VPS_HOST=user@host in site/deploy.local.env}
VPS_WWW=${VPS_WWW:-/srv/spheres/www}
out=${SPHERES_OUT:-../dist}

# --delete against an empty or half-built tree would empty the docroot.
for f in index.html robots.txt atlas.json assets/app.js assets/style.css assets/katex/katex.min.css index.html.br; do
  if [ ! -f "$out/$f" ]; then
    echo "deploy.sh: $out/$f is missing; run site/build.sh first" >&2
    exit 1
  fi
done
if grep -q 'name="robots" content="noindex' "$out/index.html"; then mode="staging (noindex)"; else mode="PUBLIC"; fi

echo "deploy.sh: $out -> $VPS_HOST:$VPS_WWW, $mode${DRY_RUN:+ (dry run)}"
# The canonical line, PLAYBOOK §3.10: --chmod without --no-perms, nothing piped behind rsync.
rsync -a --chmod=D755,F644 --delete --itemize-changes ${DRY_RUN:+--dry-run} "$out/" "$VPS_HOST:$VPS_WWW/"
