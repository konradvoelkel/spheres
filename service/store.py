"""SQLite state shared by the web, moderation and publisher processes (SPEC §11.5): `Store` (spheres.db:
submissions) and `Ledger` (ledger.db: the cost of Claude calls, also booked by the leads pipeline).

Nothing personal is stored beyond what a submitter types in on purpose (name, e-mail: optional,
never public, never sent to the Claude API).
IP addresses are never written; the rate limiter keeps them in memory for an hour.
"""

from __future__ import annotations

import datetime as dt
import json
import sqlite3
import threading
from pathlib import Path
from typing import Any

SCHEMA = """
CREATE TABLE IF NOT EXISTS submissions (
  id INTEGER PRIMARY KEY,
  created TEXT NOT NULL,
  status TEXT NOT NULL CHECK (status IN ('pending','accepted','published','rejected','noted','failed')),
  atlas TEXT, target TEXT, source TEXT, base TEXT, item TEXT,
  reference TEXT NOT NULL, ref_id TEXT, description TEXT NOT NULL,
  proposed_value TEXT, proposed_status TEXT, locator TEXT,
  name TEXT, email TEXT,
  decided_at TEXT, reason TEXT,
  draft TEXT, draft_meta TEXT, draft_state TEXT,
  final_yaml TEXT, applied TEXT, commit_sha TEXT, error TEXT
);
"""

# The cost ledger of every Claude call (moderation drafts, the leads pipeline) against the project's daily
# cap. Its own database since 2026-12-21 (Konrad: "Yes, split it"): the leads pipeline books here and must
# not be able to reach the submissions, which carry e-mail addresses (research/leads-pipeline.md §8).
LEDGER_SCHEMA = """
CREATE TABLE IF NOT EXISTS ledger (
  id INTEGER PRIMARY KEY, day TEXT NOT NULL, created TEXT NOT NULL, submission INTEGER,
  model TEXT, reserved REAL NOT NULL, dollars REAL, input_tokens INTEGER, output_tokens INTEGER,
  cache_read INTEGER, cache_write INTEGER, web_searches INTEGER, web_fetches INTEGER,
  settled INTEGER NOT NULL DEFAULT 0, note TEXT
);
"""
LEDGER_COLUMNS = (
    "id",
    "day",
    "created",
    "submission",
    "model",
    "reserved",
    "dollars",
    "input_tokens",
    "output_tokens",
    "cache_read",
    "cache_write",
    "web_searches",
    "web_fetches",
    "settled",
    "note",
)

# Columns added after the first version: a state directory from before gets them on start.
MIGRATIONS = (
    ("submissions", "read_note", "TEXT"),
    (
        "submissions",
        "consent",
        "INTEGER",
    ),  # consent version; 2 = at least 18 + CC0 (web.py CONSENT)
    ("submissions", "licence", "TEXT"),  # of what the sender wrote: CC0-1.0
    ("submissions", "about", "TEXT"),  # "mistake": sent with "Report a mistake"
)

PUBLIC_PENDING = (
    "id",
    "created",
    "status",
    "atlas",
    "target",
    "source",
    "base",
    "item",
    "about",
    "reference",
    "ref_id",
)
PUBLIC_DECIDED = (
    *PUBLIC_PENDING,
    "description",
    "proposed_value",
    "proposed_status",
    "locator",
    "decided_at",
    "reason",
    "applied",
    "commit_sha",
    "licence",
)


def now() -> str:
    return dt.datetime.now(dt.UTC).replace(microsecond=0).isoformat()


def today() -> str:
    return dt.datetime.now(dt.UTC).date().isoformat()


class Store:
    def __init__(self, path: Path) -> None:
        self.path = Path(path)
        self.lock = threading.Lock()
        with self.connect() as c:
            c.executescript(SCHEMA)
            for table, col, decl in MIGRATIONS:
                if col not in {
                    r["name"] for r in c.execute(f"PRAGMA table_info({table})")
                }:
                    c.execute(f"ALTER TABLE {table} ADD COLUMN {col} {decl}")
            _allow_noted(c)
            # The votes ended (Konrad, 2026-12-23), and what was stored for them goes, as the privacy page says.
            c.execute("DROP TABLE IF EXISTS votes")

    def connect(self) -> sqlite3.Connection:
        return _connect(self.path)

    # ---- submissions -----------------------------------------------------------------
    def add_submission(self, fields: dict[str, Any]) -> int:
        cols = ["created", "status", *fields]
        vals = [now(), "pending", *fields.values()]
        with self.connect() as c:
            cur = c.execute(
                f"INSERT INTO submissions ({','.join(cols)}) VALUES ({','.join('?' * len(cols))})",
                vals,
            )
            assert cur.lastrowid is not None, "an INSERT sets lastrowid"
            return cur.lastrowid

    def submission(self, sid: int) -> dict[str, Any] | None:
        with self.connect() as c:
            r = c.execute(
                "SELECT * FROM submissions WHERE id = ?", (sid,)
            ).fetchone()
            return dict(r) if r else None

    def submissions(self, status: str | None = None) -> list[dict[str, Any]]:
        with self.connect() as c:
            if status:
                rows = c.execute(
                    "SELECT * FROM submissions WHERE status = ? ORDER BY id DESC",
                    (status,),
                ).fetchall()
            else:
                rows = c.execute(
                    "SELECT * FROM submissions ORDER BY id DESC"
                ).fetchall()
            return [dict(r) for r in rows]

    def public_submissions(self) -> list[dict[str, Any]]:
        out = []
        for s in self.submissions():
            keys = (
                PUBLIC_PENDING if s["status"] == "pending" else PUBLIC_DECIDED
            )
            row = {k: s[k] for k in keys}
            if s["status"] in ("accepted", "published", "failed") and s.get(
                "name"
            ):
                row["credit"] = s[
                    "name"
                ]  # typed in for credit, shown once accepted
            if row["status"] == "failed":
                row["status"] = (
                    "accepted"  # publishing will be retried; not a public state of its own
                )
            for k in ("target", "source", "applied"):
                if row.get(k):
                    row[k] = json.loads(row[k])
            out.append(row)
        return out

    def update_submission(self, sid: int, **fields: Any) -> None:
        sets = ",".join(f"{k} = ?" for k in fields)
        with self.connect() as c:
            c.execute(
                f"UPDATE submissions SET {sets} WHERE id = ?",
                (*fields.values(), sid),
            )

    def decide(
        self,
        sid: int,
        status: str,
        reason: str | None,
        final_yaml: str | None = None,
    ) -> None:
        assert status in ("accepted", "rejected", "noted")
        self.update_submission(
            sid,
            status=status,
            reason=reason,
            final_yaml=final_yaml,
            decided_at=now(),
            error=None,
        )

    def purge_contacts(self, days: int = 180) -> int:
        """E-mail addresses are for questions about a submission; they go once it is long decided
        (privacy notice: six months after the decision)."""
        cutoff = (
            (dt.datetime.now(dt.UTC) - dt.timedelta(days=days))
            .replace(microsecond=0)
            .isoformat()
        )
        with self.connect() as c:
            n = c.execute(
                "UPDATE submissions SET email = NULL WHERE email IS NOT NULL AND decided_at IS NOT NULL "
                "AND decided_at < ?",
                (cutoff,),
            ).rowcount
            if n:
                # the log beside the database still holds the rows as they were: into the database with it, and empty it
                c.execute("PRAGMA wal_checkpoint(TRUNCATE)")
            return n

    def next_accepted(self) -> dict[str, Any] | None:
        with self.connect() as c:
            r = c.execute(
                "SELECT * FROM submissions WHERE status = 'accepted' ORDER BY decided_at, id LIMIT 1"
            ).fetchone()
            return dict(r) if r else None


def _allow_noted(c: sqlite3.Connection) -> None:
    """The state "noted" (2026-12-27) in a table made before: SQLite cannot change a CHECK, so the table is
    made anew, with all rows. The services start together: the look and the change are one transaction."""

    def table() -> str:
        r = c.execute(
            "SELECT sql FROM sqlite_master WHERE type = 'table' AND name = 'submissions'"
        ).fetchone()
        return str(r["sql"])

    if "'noted'" in table():
        return
    c.execute("BEGIN IMMEDIATE")
    try:
        sql = table()
        if "'noted'" not in sql:
            new = sql.replace("'rejected',", "'rejected','noted',", 1)
            if "'noted'" not in new:
                raise RuntimeError(
                    "submissions: the list of states was not found"
                )
            c.execute("ALTER TABLE submissions RENAME TO submissions_before")
            c.execute(new)
            c.execute(
                "INSERT INTO submissions SELECT * FROM submissions_before"
            )
            c.execute("DROP TABLE submissions_before")
        c.execute("COMMIT")
    except Exception:
        c.execute("ROLLBACK")
        raise


def _connect(path: Path) -> sqlite3.Connection:
    c = sqlite3.connect(path, timeout=10, isolation_level=None)
    c.row_factory = sqlite3.Row
    c.execute("PRAGMA journal_mode=WAL")
    c.execute("PRAGMA busy_timeout=10000")
    # what is deleted is overwritten in the file, as the privacy page says of an e-mail address
    c.execute("PRAGMA secure_delete = ON")
    return c


class Ledger:
    """The cost ledger, in its own database (LEDGER_SCHEMA). Shared by the moderation and the leads
    pipeline, which together keep one daily cap; holds nothing about submitters."""

    def __init__(self, path: Path) -> None:
        self.path = Path(path)
        self.lock = threading.Lock()
        with self.connect() as c:
            c.executescript(LEDGER_SCHEMA)

    def connect(self) -> sqlite3.Connection:
        return _connect(self.path)

    def adopt(self, old: Path) -> int:
        """Move the rows of the ledger table that spheres.db held before the split into this database,
        once: only while this ledger is still empty, then the old table is dropped. Returns the number of
        rows moved. Today's rows keep counting against the cap."""
        old = Path(old)
        if not old.exists():
            return 0
        with _connect(old) as o:
            if not o.execute(
                "SELECT 1 FROM sqlite_master WHERE type = 'table' AND name = 'ledger'"
            ).fetchone():
                return 0
            rows = [
                tuple(r)
                for r in o.execute(
                    f"SELECT {', '.join(LEDGER_COLUMNS)} FROM ledger ORDER BY id"
                )
            ]
        with self.lock, self.connect() as c:
            c.execute("BEGIN IMMEDIATE")
            try:
                if c.execute("SELECT COUNT(*) FROM ledger").fetchone()[0]:
                    c.execute("ROLLBACK")
                    return 0
                c.executemany(
                    f"INSERT INTO ledger ({', '.join(LEDGER_COLUMNS)}) VALUES ({', '.join('?' * len(LEDGER_COLUMNS))})",
                    rows,
                )
                c.execute("COMMIT")
            except Exception:
                c.execute("ROLLBACK")
                raise
        with _connect(old) as o:
            o.execute("DROP TABLE IF EXISTS ledger")
        return len(rows)

    def spent_today(self) -> float:
        with self.connect() as c:
            r = c.execute(
                "SELECT COALESCE(SUM(CASE WHEN settled THEN dollars ELSE reserved END), 0) FROM ledger WHERE day = ?",
                (today(),),
            ).fetchone()
            return float(r[0])

    def reserve(
        self, cap: float, amount: float, submission: int, model: str
    ) -> int | None:
        """Book the worst case before any money can flow; None if it would pass the daily cap.
        Check and booking happen in one transaction, so two clicks cannot both slip under the cap."""
        with self.lock, self.connect() as c:
            c.execute("BEGIN IMMEDIATE")
            try:
                r = c.execute(
                    "SELECT COALESCE(SUM(CASE WHEN settled THEN dollars ELSE reserved END), 0) FROM ledger WHERE day = ?",
                    (today(),),
                ).fetchone()
                if float(r[0]) + amount > cap:
                    c.execute("ROLLBACK")
                    return None
                cur = c.execute(
                    "INSERT INTO ledger (day, created, submission, model, reserved) VALUES (?,?,?,?,?)",
                    (today(), now(), submission, model, amount),
                )
                c.execute("COMMIT")
                assert cur.lastrowid is not None, "an INSERT sets lastrowid"
                return cur.lastrowid
            except Exception:
                c.execute("ROLLBACK")
                raise

    def settle(
        self,
        lid: int,
        dollars: float,
        usage: dict[str, Any],
        note: str | None = None,
    ) -> None:
        with self.connect() as c:
            c.execute(
                """UPDATE ledger SET dollars = ?, settled = 1, input_tokens = ?, output_tokens = ?, cache_read = ?,
                         cache_write = ?, web_searches = ?, web_fetches = ?, note = ? WHERE id = ?""",
                (
                    dollars,
                    usage.get("input_tokens"),
                    usage.get("output_tokens"),
                    usage.get("cache_read"),
                    usage.get("cache_write"),
                    usage.get("web_searches"),
                    usage.get("web_fetches"),
                    note,
                    lid,
                ),
            )

    def rows(self, days: int = 7) -> list[dict[str, Any]]:
        with self.connect() as c:
            return [
                dict(r)
                for r in c.execute(
                    "SELECT * FROM ledger ORDER BY id DESC LIMIT ?",
                    (days * 50,),
                )
            ]
