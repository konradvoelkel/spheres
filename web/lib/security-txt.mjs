// /.well-known/security.txt (RFC 9116): where to report a security problem.

/** After this day the file no longer counts, so that nobody relies on a contact without an owner. web/test/security-txt.test.mjs
 *  fails from 60 days before it, in CI's nightly run at the latest. Whoever maintains the site then checks that both contacts
 *  still work and moves the day on, to at most a year ahead (docs/MAINTENANCE.md). */
export const EXPIRES = "2027-12-01T00:00:00Z";

/** The file for a site at `origin`: first GitHub's private report, if there is a public repository, then the Impressum. */
export const securityTxt = (origin, repo) =>
  [
    ...(repo ? [`Contact: ${repo}/security/advisories/new`] : []),
    `Contact: ${origin}/impressum/`,
    `Expires: ${EXPIRES}`,
    "Preferred-Languages: en, de",
    `Canonical: ${origin}/.well-known/security.txt`,
    "",
  ].join("\n");
