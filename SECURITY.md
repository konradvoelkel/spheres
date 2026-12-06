# Security

The site is static: no accounts, no third-party requests, nothing stored in the browser while the write
path is off, as it is now. The write path (SPEC §14), when it runs, adds a suggestion form, anonymous
votes (one random token per browser) and a moderation page behind basic auth; its code is in `service/`.
Report a problem (for example a page that loads something from elsewhere, or a broken
Content-Security-Policy) by email to the contact in the Impressum. Mathematical errors are not
security issues; please report them the same way with the entry's address.
