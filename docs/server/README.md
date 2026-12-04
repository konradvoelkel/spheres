# Server change for spheres.konradvoelkel.com

**Both patches are applied** (server `6556069` DNS, `0c653f8` role; live 2026-12-04, Konrad's go-ahead each time). Steps 3 and 4 below are done too (first deploy and live checks, 2026-12-04).

Two patches against `~/files/work/server`, made in a throwaway clone on 2026-12-04 from its commit
`7fbd5cd`. Both pass `git apply --check` against the live checkout and the clone passed the server
repo's `make check` (syntax check and ansible-lint, 0 failures). Caddy has not parsed the template
yet; `caddy-apply` validates it before it touches the running process.

Every step below needs Konrad's go-ahead (PLAYBOOK §3.10: DNS first, then Caddy).

1. `0001-DNS-…patch`: `spheres` A/AAAA (same IPs as the sibling sites) and MX for
   `mail@spheres.konradvoelkel.com`, plus the DMARC comment that lists the sister names.
   Apply in the server repo, run its DNS tooling (`make dns-plan`, then the apply step it documents),
   and wait until `dig +short spheres.konradvoelkel.com A` answers publicly.
2. `0002-Rolle-spheres-…patch`: role `spheres` (copy of `assess`: rsync target dirs, DNS check,
   Caddy site with a narrow CSP, `precompressed br zstd gzip`, `/404.html` via `handle_errors`,
   no `log` block, `X-Robots-Tag noindex` while `spheres_noindex: true`), vars in
   `group_vars/all.yml`, the role in `site.yml`, `spheres_domain` in `inventory.yml`.
   Then `make check` and `make site TAGS=spheres`.
3. In this repo: `site/deploy.local.env` with `VPS_HOST=…`, then `site/build.sh`,
   `DRY_RUN=1 site/deploy.sh`, read the list, and the real run with `env -u DRY_RUN site/deploy.sh`.
4. Check against the live origin: `curl -sI https://spheres.konradvoelkel.com/` shows the CSP and
   `X-Robots-Tag: noindex`; a missing path answers 404 with the site's own page; then the Playwright
   smoke with `baseURL` set to the live origin.

Applying the patches:

```bash
cd ~/files/work/server && git am ~/files/work/__drafts/spheregroups/docs/server/0001-*.patch
```

```bash
cd ~/files/work/server && git am ~/files/work/__drafts/spheregroups/docs/server/0002-*.patch
```
