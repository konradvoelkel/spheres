# Security

The site has no accounts and makes no request to other servers. Its write path (SPEC §14) adds a suggestion form, anonymous
votes (one random token per browser, the only thing stored there) and a moderation page behind a login; the code is in `service/`.

Report a problem privately: "Report a vulnerability" under the
[Security tab](https://github.com/konradvoelkel/spheres/security) of the repository, or by e-mail to the contact in the site's
[Impressum](https://spheres.konradvoelkel.com/impressum/). A page that loads something from elsewhere, or a broken
Content-Security-Policy, counts. Mathematical errors are not security issues: please report them as
[`CONTRIBUTING.md`](CONTRIBUTING.md) says.
