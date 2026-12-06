#!/usr/bin/env bash
# Deliver the site. Caddy, DNS, headers and the certificate belong to the server repo
# (~/files/work/server, role spheres); this script only delivers. Every real run needs Konrad's
# go-ahead. Two modes (DEPLOY_MODE in site/deploy.local.env):
#
#   files    (until the write path is live) upload the tree built by site/build.sh to the docroot.
#            It does not build: what ships is exactly the tree that was checked. The server has no
#            /api then, and its CSP forbids fetch and forms, so the tree must be built without the
#            write path: SPHERES_WRITE=0 site/build.sh (./check.sh builds with it, for its tests).
#   rebuild  (once service/publish.py runs on the server, SPEC §14.5) the publisher is the docroot's
#            only writer, so no upload can roll back an accepted contribution. This mode needs HEAD
#            to be origin/main (pushed, so checked by the pre-push hook), uploads build/lean-audit.json
#            to the incoming directory and touches incoming/rebuild; the publisher builds origin/main
#            within a minute.
#
# Environment:
#   VPS_HOST       user@<server>, in the gitignored site/deploy.local.env (the environment wins)
#   VPS_WWW        /srv/spheres/www                       (files)
#   VPS_INCOMING   /srv/spheres/incoming                  (rebuild)
#   SPHERES_OUT    the built tree, default dist/          (files)
#   DEPLOY_BEFORE_PUSH=1  (files mode) deploy committed data that is not pushed yet, after site/quick-check.sh;
#                the push, with the full check of the pre-push hook, follows right after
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
VPS_INCOMING=${VPS_INCOMING:-/srv/spheres/incoming}
DEPLOY_MODE=${DEPLOY_MODE:-files}
out=${SPHERES_OUT:-../dist}

if [ "$DEPLOY_MODE" = rebuild ]; then
  git fetch --quiet origin main
  head=$(git rev-parse HEAD)
  if [ "$head" != "$(git rev-parse origin/main)" ]; then
    echo "deploy.sh: HEAD is not origin/main; the server builds origin/main, so push (or pull) first" >&2
    exit 1
  fi
  echo "deploy.sh: ask $VPS_HOST to rebuild origin/main = ${head:0:7}${DRY_RUN:+ (dry run)}"
  if [ -f ../build/lean-audit.json ]; then
    rsync -a --chmod=F644 --itemize-changes ${DRY_RUN:+--dry-run} ../build/lean-audit.json "$VPS_HOST:$VPS_INCOMING/lean-audit.json"
  else
    echo "deploy.sh: no build/lean-audit.json; the server keeps the last uploaded audit"
  fi
  if [ -z "${DRY_RUN-}" ]; then
    ssh "$VPS_HOST" "touch $VPS_INCOMING/rebuild"
    echo "deploy.sh: requested; the publisher's journal (journalctl -u spheres-publish) says when it is built"
  fi
  exit 0
fi
[ "$DEPLOY_MODE" = files ] || { echo "deploy.sh: DEPLOY_MODE must be files or rebuild" >&2; exit 2; }

# --delete against an empty or half-built tree would empty the docroot.
for f in index.html robots.txt atlas.json assets/app.js assets/style.css assets/katex/katex.min.css index.html.br; do
  if [ ! -f "$out/$f" ]; then
    echo "deploy.sh: $out/$f is missing; run site/build.sh first" >&2
    exit 1
  fi
done
# The server commits accepted contributions to origin/main and rebuilds the site itself
# (service/publish.py). A tree built from a checkout that lacks those commits would roll them back.
if [ -z "${SPHERES_OUT-}" ]; then
  git fetch --quiet origin main
  if ! git merge-base --is-ancestor origin/main HEAD; then
    echo "deploy.sh: HEAD does not contain origin/main (accepted contributions); pull, rebuild, then deploy" >&2
    exit 1
  fi
  if ! git diff --quiet origin/main -- ../data; then
    # DEPLOY_BEFORE_PUSH=1 (Konrad, 2026-12-06: deploy first, push afterwards): only for committed data, and only
    # while no publisher rebuilds origin/main (files mode); the push with its full check must follow at once.
    if [ "${DEPLOY_BEFORE_PUSH-}" = 1 ] && git diff --quiet HEAD -- ../data; then
      echo "deploy.sh: data/ is committed but not pushed (DEPLOY_BEFORE_PUSH=1); push right after this deploy" >&2
    else
      echo "deploy.sh: data/ differs from origin/main; commit and push first, or the server's next rebuild drops it" >&2
      exit 1
    fi
  fi
fi
# What ships is what was built from HEAD, committed: the pages carry the commit the build saw.
if [ -z "${SPHERES_OUT-}" ]; then
  head=$(git rev-parse --short=12 HEAD)
  if ! grep -q "$head" "$out/about/index.html" || grep -q "$head+dirty" "$out/about/index.html"; then
    echo "deploy.sh: $out was not built from HEAD ($head) with a clean tree; rebuild, then deploy" >&2
    exit 1
  fi
fi
if ! grep -q 'name="spheres-write" content="off"' "$out/index.html"; then
  echo "deploy.sh: $out was built with the write path; this server has none yet. SPHERES_WRITE=0 site/build.sh, then deploy" >&2
  exit 1
fi
if grep -q 'name="robots" content="noindex' "$out/index.html"; then mode="staging (noindex)"; else mode="PUBLIC"; fi

echo "deploy.sh: $out -> $VPS_HOST:$VPS_WWW, $mode${DRY_RUN:+ (dry run)}"
# The canonical line, PLAYBOOK §3.10: --chmod without --no-perms, nothing piped behind rsync.
rsync -a --chmod=D755,F644 --delete --itemize-changes ${DRY_RUN:+--dry-run} "$out/" "$VPS_HOST:$VPS_WWW/"
