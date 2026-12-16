"""Snapshots of the campaign directory, which is gitignored and so nowhere else."""

from __future__ import annotations

import argparse
import contextlib
import datetime as dt
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

from .campaign import Campaign
from .leads import leads_locked, leads_path

BACKUP_KEEP = 20
BACKUP_MIN_FREE = 2**30
BACKUP_NAME = re.compile(
    r"literature-\d{4}-\d\d-\d\d-\d+(-\d+)?\.tar\.(zst|gz)"
)
BACKUP_SKIP = re.compile(r"(^|/)(\.lock|[^/]*\.lock|[^/]*\.tmp)$")


def _tar(src: Path, out: Path) -> str:
    """src (with its name as the top directory) into out; zstd through GNU tar where there is one, else
    gzip through tarfile. Lock and temporary files stay out. Returns the compression used."""
    if shutil.which("tar") and shutil.which("zstd"):
        subprocess.run(
            [
                "tar",
                "--zstd",
                "-cf",
                str(out),
                "--exclude=.lock",
                "--exclude=*.lock",
                "--exclude=*.tmp",
                "-C",
                str(src.parent),
                src.name,
            ],
            check=True,
            timeout=1800,
        )
        return "zstd"
    import tarfile

    with tarfile.open(out, "w:gz") as tf:
        tf.add(
            src,
            arcname=src.name,
            filter=lambda ti: None if BACKUP_SKIP.search(ti.name) else ti,
        )
    return "gzip"


def cmd_backup(c: Campaign, args: argparse.Namespace) -> int:
    """A dated snapshot of the campaign directory (gitignored, so nowhere else) into DEST, keeping the
    newest --keep snapshots there."""
    raw = args.dest or os.environ.get("LIT_BACKUP_DIR")
    if not raw:
        print("lit: backup needs DEST (or LIT_BACKUP_DIR)", file=sys.stderr)
        return 2
    if args.keep < 1:
        print("lit: --keep must be at least 1", file=sys.stderr)
        return 2
    dest = Path(raw).expanduser().resolve()
    src = c.dir.resolve()
    if dest.is_relative_to(src):
        print(f"lit: {dest} is inside {src}", file=sys.stderr)
        return 2
    if not dest.is_dir():
        if not dest.parent.is_dir():
            print(
                f"lit: neither {dest} nor its parent exists (is the disk mounted?)",
                file=sys.stderr,
            )
            return 2
        dest.mkdir()
    free = shutil.disk_usage(dest).free
    if free < args.min_free:
        print(
            f"lit: {dest} has {free / 2**30:.2f} GB free, less than {args.min_free / 2**30:.2f} GB; no backup",
            file=sys.stderr,
        )
        return 1
    stamp = dt.datetime.now().astimezone().strftime("%Y-%m-%d-%H%M%S")
    leads = leads_path(c)
    with (
        leads_locked(leads)
        if leads.parent.is_dir()
        else contextlib.nullcontext()
    ):
        partial = dest / f".literature-{stamp}.partial"
        try:
            how = _tar(src, partial)
        except BaseException:
            partial.unlink(missing_ok=True)
            raise
    ext = "zst" if how == "zstd" else "gz"
    out, n = dest / f"literature-{stamp}.tar.{ext}", 1
    while out.exists():  # two backups within one second
        n += 1
        out = dest / f"literature-{stamp}-{n}.tar.{ext}"
    partial.replace(out)
    snaps = sorted(
        (f for f in dest.iterdir() if BACKUP_NAME.fullmatch(f.name)),
        key=lambda f: (f.stat().st_mtime, f.name),
    )
    old = snaps[: max(0, len(snaps) - args.keep)]
    for f in old:
        f.unlink()
    msg = (
        f"backup {out} ({out.stat().st_size / 2**20:.1f} MB, {how}); "
        f"{len(snaps) - len(old)} snapshots kept, {len(old)} removed"
    )
    c.log(msg)
    print(msg)
    return 0
