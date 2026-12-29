#!/usr/bin/env bash
# Deliver the write path's code (SPEC §11) to /srv/spheres/app, set up its Python environment from
# service/requirements.txt and restart spheres-web, spheres-mod and spheres-publish. Users, units,
# Caddy, secrets and the deploy key belong to the server repo (role spheres);
# this script touches none of them and never the service's state (/var/lib/spheres). Modelled on
# compete's site/deploy-app.sh. Every real run needs Konrad's go-ahead, always the dry run first.
#
# What ships is an allowlist, not the repo: the service modules (without the local dev server and
# the fake Claude), scripts/atlas/ and the three scripts it imports (fmt_atlas, validate_atlas,
# sync_lean_stubs), the Ext tables it reads (data/ext/), and the leads pipeline (scripts/leads/, find_leads, leads_pr, status_numbers,
# schema/leads.schema.json and the modules of scripts/literature/ it uses; its units are oneshot
# timers and need no restart, like that of service/notify.py). The publisher builds the site from its own clone of origin/main; it does
# not need anything from here.
#
# All steps share one SSH connection: `ufw limit` counts new connections on port 22 and refuses the
# third (hainrich2, 2026-11-16). If a step fails, the last line says what is on the server already.
#
# Environment:
#   VPS_HOST   user@<server>, in the gitignored site/deploy.local.env (the environment wins)
#   VPS_APP    /srv/spheres/app
#   VPS_VENV   /srv/spheres/venv
#   VPS_UV     uv on the server, the role's pinned binary in /usr/local/bin
#   DRY_RUN=1  show what rsync would do; upload, install and restart nothing. Any other non-empty
#              value is refused: DRY_RUN=0 would still be a dry run (PLAYBOOK §3.10).
#              The real run: env -u DRY_RUN site/deploy-app.sh
set -euo pipefail
cd "$(dirname "$0")/.."

case "${DRY_RUN-}" in
  '' | 1) ;;
  *)
    echo "deploy-app.sh: DRY_RUN must be 1 or unset, not '${DRY_RUN}'" >&2
    exit 2
    ;;
esac

given_host=${VPS_HOST-}
[ -f site/deploy.local.env ] && . site/deploy.local.env
VPS_HOST=${given_host:-${VPS_HOST-}}
VPS_HOST=${VPS_HOST:?set VPS_HOST=user@host in site/deploy.local.env}
VPS_APP=${VPS_APP:-/srv/spheres/app}
VPS_VENV=${VPS_VENV:-/srv/spheres/venv}
VPS_UV=${VPS_UV:-/usr/local/bin/uv}
UNITS=(spheres-web spheres-mod spheres-publish)

# What goes to the server is committed and pushed: uncommitted code would run there untested and unrecorded.
if [ -n "$(git status --porcelain -- service/ scripts/ schema/ data/ext/ pyproject.toml uv.lock)" ]; then
  echo "deploy-app.sh: uncommitted changes in service/, scripts/, schema/, data/ext/ or the lockfile; commit them first" >&2
  exit 1
fi
git fetch --quiet origin main
if ! git merge-base --is-ancestor HEAD origin/main; then
  echo "deploy-app.sh: HEAD is not pushed to origin/main; push first (the full check runs on the push)" >&2
  exit 1
fi
# The requirements must be the lockfile's: a stale export would install something nobody tested.
if ! diff -q <(uv export --frozen --no-dev --no-emit-project --format requirements-txt --no-header) \
             <(grep -v '^#' service/requirements.txt) >/dev/null; then
  echo "deploy-app.sh: service/requirements.txt differs from uv.lock; re-export it (see its first lines) and commit" >&2
  exit 1
fi

out=$(mktemp -d)
ctl=$(mktemp -d)
SSH=(ssh -o ControlMaster=auto -o "ControlPath=$ctl/c" -o ControlPersist=30)
step='assemble'
state='nothing transferred'
on_server() { if [ -n "${DRY_RUN-}" ]; then state='dry run, nothing changed on the server'; else state=$1; fi; }
finish() {
  local status=$?
  "${SSH[@]}" -O exit "$VPS_HOST" 2>/dev/null || true
  rm -rf "$out" "$ctl"
  [ "$status" -eq 0 ] || echo "deploy-app.sh: failed at '$step' (status $status): $state." >&2
}
trap finish EXIT

mkdir -p "$out/service" "$out/scripts/atlas"
for f in __init__ draft_context drafting httputil limits mod notify publish store web; do
  cp "service/$f.py" "$out/service/"
done
cp service/requirements.txt "$out/service/"
cp scripts/atlas/*.py "$out/scripts/atlas/"
# imported lazily by atlas.contrib (apply) and the publisher (Lean statements of new items)
cp scripts/fmt_atlas.py scripts/validate_atlas.py scripts/sync_lean_stubs.py "$out/scripts/"
# the Ext tables the validator reads (atlas.checks_ext, atlas.checks_elements)
mkdir -p "$out/data/ext"
cp data/ext/*.json data/ext/*.csv.gz "$out/data/ext/"
# the leads pipeline (research/leads-pipeline.md; units spheres-leads and spheres-leads-pr of the role):
# its package with configuration, its two programs, the scripts it imports, and its file schema
mkdir -p "$out/scripts/leads" "$out/scripts/literature" "$out/schema"
cp scripts/leads/*.py scripts/leads/config.yaml "$out/scripts/leads/"
cp scripts/literature/{__init__,arxiv,names,notices}.py "$out/scripts/literature/"
cp scripts/find_leads.py scripts/leads_pr.py scripts/status_numbers.py "$out/scripts/"
cp schema/leads.schema.json "$out/schema/"

step='connect'
state="nothing transferred. 'Connection refused' is almost always ufw limit: wait a minute, do not retry at once"
"${SSH[@]}" "$VPS_HOST" true

echo "deploy-app.sh: $out -> $VPS_HOST:$VPS_APP${DRY_RUN:+ (dry run)}"
step='code'
on_server 'the code may be half transferred; the services keep running the old code until restarted: run again'
# The canonical line, PLAYBOOK §3.10: --chmod without --no-perms, nothing piped behind rsync.
rsync -a -e "${SSH[*]}" --chmod=D755,F644 --delete --itemize-changes ${DRY_RUN:+--dry-run} "$out/" "$VPS_HOST:$VPS_APP/"

if [ -n "${DRY_RUN-}" ]; then
  for u in "${UNITS[@]}"; do
    echo "deploy-app.sh: $u is $("${SSH[@]}" "$VPS_HOST" systemctl is-active "$u" || true); dry run, no install and no restart"
  done
  exit 0
fi

step='python environment'
on_server "the code is transferred, $VPS_VENV may be incomplete, the services run the old code: run again"
# The system's Python, never a downloaded one; only what service/requirements.txt pins with its hash,
# and only as a built wheel (--no-build): this step runs as admin, and building an sdist would run
# foreign code with admin's rights. Then the service must import with exactly this environment.
"${SSH[@]}" "$VPS_HOST" "set -eu
  export UV_PYTHON_DOWNLOADS=never
  '$VPS_UV' venv --quiet --allow-existing --python /usr/bin/python3 '$VPS_VENV'
  '$VPS_UV' pip sync --quiet --require-hashes --no-build --python '$VPS_VENV/bin/python' '$VPS_APP/service/requirements.txt'
  cd '$VPS_APP' && PYTHONDONTWRITEBYTECODE=1 '$VPS_VENV/bin/python' -s -c 'import service.web, service.mod, service.publish, service.notify, service.drafting, anthropic, fmt_atlas, validate_atlas, sync_lean_stubs'"

# The units are of type simple with Restart=always: a process that dies at start looks active in
# between. The number of automatic restarts gives it away.
for u in "${UNITS[@]}"; do
  step="restart $u"
  on_server "code and environment are transferred, but $u is not restarted or not stable: ssh $VPS_HOST sudo systemctl restart $u; journalctl -u $u"
  "${SSH[@]}" "$VPS_HOST" "sudo systemctl restart $u && sleep 5 && systemctl is-active --quiet $u && [ \"\$(systemctl show -p NRestarts --value $u)\" = 0 ]"
  echo "deploy-app.sh: $u restarted, active after five seconds, no automatic restart"
done
