#!/usr/bin/env python3
"""What the Lean files on the proof paths owe to `lean/STYLE.md`, area by area.

    uv run python scripts/lean_debt.py export --json build/lean-debt/paths.json    # the proof paths (20 s)
    uv run python scripts/lean_debt.py lint --json build/lean-debt/paths.json      # mathlib's linters (slow)
    uv run python scripts/lean_debt.py report --json build/lean-debt/paths.json --out DIR
    uv run python scripts/lean_debt.py check --json build/lean-debt/paths.json     # the clean areas owe nothing
    (cd lean && lake build) > BUILD.log 2>&1; uv run python scripts/lean_debt.py report --build-log BUILD.log --out DIR

The proof paths are the declarations of ours that the proved statements of the atlas use (`lean/ArgumentExport.lean`).
For each of them the report says: no docstring; a proof longer than 50 lines; `erw`; a `simp` that is not the last
tactic (mathlib's linter `linter.flexible`); a raised `maxHeartbeats`; and what mathlib's other linters say
(`linter.mathlibStandardSet`, the set mathlib builds itself with). One Markdown file per area folder of
`lean/AtlasOfSpheres/Theory/`, and a summary.

`lint` elaborates each file once more with the linters on (`lake env lean -Dweak.linter… FILE`; nothing is written
into the build) and keeps the output by the hash of the file, so a second run reads what has not changed.

With `--build-log` the summary also counts the warnings of the plain build (`lake build` prints them again from its
cache), for every hand-written file, on a proof path or not; "declaration uses `sorry`" is left out, as that is the
count of the statements that are not proved.

`check` is the test of the areas that owe nothing (`CLEAN`): it lints their files (from the cache where unchanged)
and fails, with the list, if one of them owes something again. `check.sh` and CI's Lean job run it after the build.

The length of a proof is counted in lines after the line that ends the statement (`:= by`, `:=`, `where`), up to the
last line of the declaration.
"""

from __future__ import annotations

import argparse
import hashlib
import re
import subprocess
import sys
from collections import Counter
from collections.abc import Callable, Iterable, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import argument_page as A
from atlas.lean import BEGIN

ROOT = A.ROOT
LEAN = A.LEAN
CACHE = ROOT / "build" / "lean-debt"
LONG_PROOF = 50
LONG_LINE = 100
LINT_OPTIONS = (
    "-Dweak.linter.mathlibStandardSet=true",
    "-Dweak.linter.flexible=true",
    # off (Konrad, 2026-12-19): mathlib's copyright-header check ("Copyright too short!") is not debt here; the
    # files carry no mathlib copyright block until something goes upstream (research/lean-upstream.md)
    "-Dweak.linter.style.header=false",
)
FLEXIBLE = "linter.flexible"

# The areas whose debt report is a test (`check`): each owed nothing when it was added here.
CLEAN = (
    "Classical",
    "Foundations",
    "Groups",
    "Motivic",
    "Presheaf",
    "Simplicial",
)

# ---- areas ------------------------------------------------------------------------------------------------------


def area(module: str) -> str:
    """The area of a module: its folder under `Theory/`, `ForMathlib`, `ForTauCeti`, `Interface`; the files at the
    top are `top`; a generated file has none."""
    parts = module.split(".")
    if len(parts) > 3 and parts[1] == "Theory":
        return parts[2]
    if len(parts) > 2 and parts[1] in ("ForMathlib", "ForTauCeti", "Interface"):
        return parts[1]
    return "top" if len(parts) == 2 else ""


def hand_written(ex: A.Export, lean_dir: Path = LEAN) -> list[A.Module]:
    """The modules of an export that people wrote (no marker block of the generator)."""
    out = []
    for m in ex.modules.values():
        path = lean_dir.parent / m.file
        if (
            area(m.name)
            and path.exists()
            and BEGIN not in path.read_text(encoding="utf-8")
        ):
            out.append(m)
    return sorted(out, key=lambda m: m.name)


# ---- the linters ------------------------------------------------------------------------------------------------

_WARNING = re.compile(
    r"^(?P<file>\S+\.lean):(?P<line>\d+):(?P<col>\d+): (?P<level>warning|error): (?P<text>.*)$"
)
_OPTION = re.compile(r"set_option (linter(?:\.\w+)+) false")


@dataclass(frozen=True)
class Warning:
    """One message of Lean about a line of a file."""

    line: int
    linter: (
        str  # the option that turns it off, or "" for a warning that names none
    )
    text: str  # its first line


def warnings(output: str) -> list[Warning]:
    """The warnings in the output of `lean FILE`."""
    out: list[Warning] = []
    block: list[str] = []
    head: re.Match[str] | None = None

    def close() -> None:
        if head is not None and head.group("level") == "warning":
            opt = _OPTION.search("\n".join(block))
            out.append(
                Warning(
                    int(head.group("line")),
                    opt.group(1) if opt else "",
                    head.group("text").strip(),
                )
            )

    for ln in output.split("\n"):
        m = _WARNING.match(ln)
        if m is not None:
            close()
            head, block = m, []
        else:
            block.append(ln)
    close()
    return out


_BUILD_WARNING = re.compile(
    r"^warning: (?P<file>\S+\.lean):(?P<line>\d+):(?P<col>\d+): (?P<text>.*)$"
)
_QUOTED = re.compile(r"`[^`]*`")
_SORRY = "declaration uses"


def build_warnings(log: str) -> dict[str, Counter[str]]:
    """The warnings in the output of `lake build`, by file (as Lake names it, from `lean/`) and by kind: the text of
    the warning without the names it quotes. "declaration uses `sorry`" is not counted."""
    out: dict[str, Counter[str]] = {}
    for ln in log.split("\n"):
        m = _BUILD_WARNING.match(ln)
        if m is None or m.group("text").startswith(_SORRY):
            continue
        kind = _QUOTED.sub("`…`", m.group("text")).strip().rstrip(":")
        out.setdefault(m.group("file"), Counter())[kind] += 1
    return out


def build_section(log: str, lean_dir: Path = LEAN) -> str:
    """The paragraph of the summary on the warnings of the plain build, by area and by kind."""
    by_area: dict[str, Counter[str]] = {}
    files: dict[str, int] = {}
    for file, kinds in build_warnings(log).items():
        path = lean_dir / file
        if path.exists() and BEGIN in path.read_text(encoding="utf-8"):
            name = "generated statements"
        else:
            name = area(file.removesuffix(".lean").replace("/", ".")) or "other"
        by_area.setdefault(name, Counter()).update(kinds)
        files[file] = sum(kinds.values())
    out = [
        "## The warnings of the plain build",
        "",
        (
            "What `lake build` prints with the options of `lakefile.toml`, for every file (on a proof path or not), "
            'without "declaration uses `sorry`".'
        ),
        "",
    ]
    if not by_area:
        return "\n".join([*out, "None."]) + "\n"
    out += [_row(("area", "warnings", "by kind")), _row(("---",) * 3)]
    for name, kinds in sorted(by_area.items()):
        what = "; ".join(f"{k} ({v})" for k, v in kinds.most_common())
        out.append(_row((f"`{name}`", sum(kinds.values()), what)))
    worst = sorted(files.items(), key=lambda kv: (-kv[1], kv[0]))[:10]
    out += [
        "",
        "The files with the most: "
        + ", ".join(f"`{f}` ({n})" for f, n in worst)
        + ".",
    ]
    return "\n".join(out) + "\n"


def _lint_path(text: str, cache: Path) -> Path:
    key = hashlib.sha256(
        ("\n".join(LINT_OPTIONS) + "\n" + text).encode()
    ).hexdigest()
    return cache / f"lint-{key[:24]}.txt"


def lint_file(file: str, cache: Path = CACHE, lean_dir: Path = LEAN) -> str:
    """The output of Lean on a file with mathlib's linters on; from the cache if the file is unchanged."""
    path = lean_dir.parent / file
    kept = _lint_path(path.read_text(encoding="utf-8"), cache)
    if kept.exists():
        return kept.read_text(encoding="utf-8")
    r = subprocess.run(
        ["lake", "env", "lean", *LINT_OPTIONS, str(path.relative_to(lean_dir))],
        cwd=lean_dir,
        capture_output=True,
        text=True,
        check=False,
    )
    output = r.stdout + r.stderr
    if r.returncode != 0:
        raise RuntimeError(f"lean failed on {file}:\n{output[-2000:]}")
    cache.mkdir(parents=True, exist_ok=True)
    kept.write_text(output, encoding="utf-8")
    return output


def cached_lint(file: str, cache: Path, lean_dir: Path = LEAN) -> str | None:
    """The kept output for a file as it is now, or `None`."""
    path = lean_dir.parent / file
    kept = _lint_path(path.read_text(encoding="utf-8"), cache)
    return kept.read_text(encoding="utf-8") if kept.exists() else None


# ---- the debt of one declaration --------------------------------------------------------------------------------

_STATEMENT_END = re.compile(r":=\s*(by)?\s*$|\bwhere\s*$")
_ERW = re.compile(r"\berw\b")
_HEARTBEATS = re.compile(r"\bmaxHeartbeats\b")
_COMMENT = re.compile(r"--.*$")


def proof_lines(d: A.Decl, lines: Sequence[str]) -> int:
    """The lines of the body of a declaration: after the line that ends the statement, up to its last line."""
    if d.line is None or d.last_line is None:
        return 0
    for i in range(d.line - 1, min(d.last_line, len(lines))):
        if _STATEMENT_END.search(_COMMENT.sub("", lines[i])):
            return d.last_line - (i + 1)
        if ":=" in lines[i]:  # a term that begins on the line of the statement
            return d.last_line - i
    return d.last_line - d.line


def _code(lines: Sequence[str], first: int, last: int) -> list[tuple[int, str]]:
    """The lines `first..last` (1-based) without their comments, numbered. Docstrings are left out."""
    out = []
    in_doc = False
    for no in range(first, min(last, len(lines)) + 1):
        ln = lines[no - 1]
        if in_doc:
            in_doc = "-/" not in ln
            continue
        if ln.lstrip().startswith("/-"):
            in_doc = "-/" not in ln
            continue
        out.append((no, _COMMENT.sub("", ln)))
    return out


@dataclass
class Debt:
    """What one declaration owes."""

    decl: A.Decl
    label: str
    no_doc: bool = False
    proof: int = 0
    erw: list[int] = field(default_factory=list)
    flexible: list[int] = field(default_factory=list)
    heartbeats: list[int] = field(default_factory=list)
    linters: list[Warning] = field(default_factory=list)

    @property
    def long(self) -> bool:
        return self.proof > LONG_PROOF

    @property
    def any(self) -> bool:
        return bool(
            self.no_doc
            or self.long
            or self.erw
            or self.flexible
            or self.heartbeats
            or self.linters
        )


def debt_of(
    d: A.Decl, lines: Sequence[str], found: Sequence[Warning], label: str
) -> Debt:
    """The debt of a declaration, from its lines in the file and the warnings on them."""
    first, last = d.first_line or d.line or 1, d.last_line or d.line or 1
    code = _code(lines, first, last)
    # `set_option maxHeartbeats … in` stands before the declaration
    before = _code(lines, max(1, first - 2), first - 1)
    mine = [w for w in found if first <= w.line <= last]
    return Debt(
        decl=d,
        label=label,
        no_doc=not d.doc,
        proof=proof_lines(d, lines) if d.kind == "theorem" else 0,
        erw=[no for no, ln in code if _ERW.search(ln)],
        flexible=sorted({w.line for w in mine if w.linter == FLEXIBLE}),
        heartbeats=[no for no, ln in before + code if _HEARTBEATS.search(ln)],
        linters=[w for w in mine if w.linter != FLEXIBLE],
    )


@dataclass
class FileDebt:
    """What a file owes: its declarations on the proof paths, and the file as a whole."""

    module: A.Module
    debts: list[Debt]
    on_path: int
    linted: bool
    no_module_doc: bool
    long_lines: int
    heartbeats: list[
        int
    ]  # `set_option maxHeartbeats` outside the declarations on the paths
    elsewhere: Counter[
        str
    ]  # warnings on lines that are not on a proof path, by linter


def file_debt(
    m: A.Module,
    decls: Sequence[A.Decl],
    lines: Sequence[str],
    lint: str | None,
    sources: A.Sources,
) -> FileDebt:
    found = warnings(lint) if lint is not None else []
    debts = [debt_of(d, lines, found, A.label(d, sources)) for d in decls]
    covered = {
        no
        for d in decls
        for no in range(d.first_line or 0, (d.last_line or 0) + 1)
    }
    claimed = {no for x in debts for no in x.heartbeats}
    return FileDebt(
        module=m,
        debts=sorted(debts, key=lambda x: x.decl.line or 0),
        on_path=len(decls),
        linted=lint is not None,
        no_module_doc=not m.docs,
        long_lines=sum(1 for ln in lines if len(ln) > LONG_LINE),
        heartbeats=[
            no
            for no, ln in _code(lines, 1, len(lines))
            if _HEARTBEATS.search(ln) and no not in claimed
        ],
        elsewhere=Counter(
            w.linter or "(lean)" for w in found if w.line not in covered
        ),
    )


def collect(
    ex: A.Export, sources: A.Sources, cache: Path = CACHE
) -> dict[str, list[FileDebt]]:
    """The debt of every hand-written file on the proof paths, by area."""
    by_module: dict[str, list[A.Decl]] = {}
    for d in ex.declarations.values():
        by_module.setdefault(d.module, []).append(d)
    out: dict[str, list[FileDebt]] = {}
    for m in hand_written(ex):
        lines = sources(m.file) or []
        fd = file_debt(
            m,
            by_module.get(m.name, []),
            lines,
            cached_lint(m.file, cache),
            sources,
        )
        out.setdefault(area(m.name), []).append(fd)
    return out


# ---- the report -------------------------------------------------------------------------------------------------

COLUMNS = (
    "files",
    "declarations on the paths",
    "without a docstring",
    f"proofs over {LONG_PROOF} lines",
    "`erw`",
    "`simp` not last",
    "raised heartbeats",
    "other linter warnings",
)


def counts(fds: Iterable[FileDebt]) -> list[int]:
    """The numbers of an area, in the order of `COLUMNS`."""
    fds = list(fds)
    ds = [x for f in fds for x in f.debts]
    return [
        len(fds),
        len(ds),
        sum(x.no_doc for x in ds),
        sum(x.long for x in ds),
        sum(len(x.erw) for x in ds),
        sum(len(x.flexible) for x in ds),
        sum(len(x.heartbeats) for x in ds)
        + sum(len(f.heartbeats) for f in fds),
        sum(len(x.linters) for x in ds),
    ]


def _row(cells: Iterable[object]) -> str:
    return "| " + " | ".join(str(c) for c in cells) + " |"


def _names(ds: Iterable[Debt]) -> str:
    return ", ".join(f"`{x.decl.short}` ({x.decl.line})" for x in ds)


def file_section(f: FileDebt) -> str:
    """The list for one file: what to do, declaration by declaration."""
    name = f.module.file.removeprefix("lean/AtlasOfSpheres/")
    owing = [x for x in f.debts if x.any]
    out = [
        f"### `{name}`",
        "",
        f"{f.on_path} declarations on the proof paths, {len(owing)} of them owe something."
        + ("" if f.linted else " **Not linted** (run `lean_debt.py lint`).")
        + (" **No module docstring.**" if f.no_module_doc else "")
        + (
            f" {f.long_lines} lines over {LONG_LINE} characters."
            if f.long_lines
            else ""
        ),
        "",
    ]
    long = [x for x in f.debts if x.long]
    if long:
        items = ", ".join(
            f"`{x.decl.short}` ({x.decl.line}–{x.decl.last_line}, {x.proof} lines)"
            for x in sorted(long, key=lambda x: -x.proof)
        )
        out += [f"- **Proofs over {LONG_PROOF} lines** ({len(long)}): {items}"]
    places: tuple[tuple[str, Callable[[Debt], list[int]]], ...] = (
        ("`erw`", lambda x: x.erw),
        ("`simp` that is not the last tactic", lambda x: x.flexible),
        ("Raised heartbeats", lambda x: x.heartbeats),
    )
    for title, pick in places:
        hits = [(x, pick(x)) for x in f.debts if pick(x)]
        if hits:
            items = ", ".join(
                f"`{x.decl.short}` (line{'s' if len(ls) > 1 else ''} "
                f"{', '.join(map(str, ls))})"
                for x, ls in hits
            )
            out += [
                f"- **{title}** ({sum(len(ls) for _, ls in hits)}): {items}"
            ]
    if f.heartbeats:
        out += [
            (
                "- **Raised heartbeats outside the paths**: line"
                f"{'s' if len(f.heartbeats) > 1 else ''} {', '.join(map(str, f.heartbeats))}"
            )
        ]
    by_linter: dict[str, list[int]] = {}
    for x in f.debts:
        for w in x.linters:
            by_linter.setdefault(w.linter or "(lean)", []).append(w.line)
    for linter, ls in sorted(by_linter.items()):
        shown = ", ".join(map(str, sorted(ls)[:40])) + (
            " …" if len(ls) > 40 else ""
        )
        out += [f"- **`{linter}`** ({len(ls)}): lines {shown}"]
    for lab, word in (
        ("Theorem", "theorems"),
        ("Lemma", "lemmas"),
        ("Definition", "definitions"),
        ("Instance", "instances"),
    ):
        missing = [x for x in f.debts if x.no_doc and x.label == lab]
        if missing:
            out += [
                f"- **Without a docstring, {word}** ({len(missing)}): {_names(missing)}"
            ]
    other = [
        x
        for x in f.debts
        if x.no_doc
        and x.label not in ("Theorem", "Lemma", "Definition", "Instance")
    ]
    if other:
        out += [
            f"- **Without a docstring, other** ({len(other)}): {_names(other)}"
        ]
    if f.elsewhere:
        rest = ", ".join(f"`{k}` {v}" for k, v in sorted(f.elsewhere.items()))
        out += [
            f"- Linter warnings on lines that are not on a proof path: {rest}"
        ]
    if len(out) == 3:
        out += ["Nothing."]
    return "\n".join(out) + "\n"


def area_report(name: str, fds: Sequence[FileDebt], rev: str) -> str:
    """The Markdown file of one area."""
    total = counts(fds)
    head = [
        f"# Debt on the proof paths: `{name}`",
        "",
        (
            f"Made by `scripts/lean_debt.py report` at `{rev}`. The proof paths are the declarations that the proved "
            "statements of the atlas use; a declaration of a file that no proved statement uses is not listed. "
            "The rules are in `lean/STYLE.md`. Lines are those of the file at that commit."
        ),
        "",
        _row(COLUMNS),
        _row("---" for _ in COLUMNS),
        _row(total),
        "",
        "By file, the files that owe the most first:",
        "",
        _row(("file", *COLUMNS[1:])),
        _row("---" for _ in COLUMNS),
    ]
    ranked = sorted(fds, key=lambda f: (-sum(counts([f])[2:]), f.module.name))
    head += [
        _row((f"`{f.module.file.rsplit('/', 1)[-1]}`", *counts([f])[1:]))
        for f in ranked
    ]
    return "\n".join(head) + "\n\n" + "\n".join(file_section(f) for f in ranked)


def summary(
    areas: dict[str, list[FileDebt]],
    roots: int,
    rev: str,
    build: str | None = None,
) -> str:
    """The counts of all areas."""
    out = [
        "# Debt on the proof paths: summary",
        "",
        (
            f"Made by `scripts/lean_debt.py report` at `{rev}`, from the proof paths of {roots} proved statements. "
            "One file per area, beside this one, has the lists."
        ),
        "",
        _row(("area", *COLUMNS)),
        _row("---" for _ in range(len(COLUMNS) + 1)),
    ]
    out += [_row((f"`{a}`", *counts(fds))) for a, fds in sorted(areas.items())]
    every = [f for fds in areas.values() for f in fds]
    out += [_row(("**all**", *counts(every)))]
    nodoc = sorted(f.module.file for f in every if f.no_module_doc)
    unlinted = sorted(f.module.file for f in every if not f.linted)
    labels = Counter(x.label for f in every for x in f.debts if x.no_doc)
    linters = Counter(
        w.linter or "(lean)" for f in every for x in f.debts for w in x.linters
    )
    out += [
        "",
        "Without a docstring, by what the declaration is: "
        + ", ".join(f"{k.lower()} {v}" for k, v in labels.most_common())
        + ".",
        "",
        "Other linter warnings on the paths, by linter: "
        + (", ".join(f"`{k}` {v}" for k, v in linters.most_common()) or "none")
        + ".",
        "",
        (
            f"Lines over {LONG_LINE} characters in these files (whole files): "
            f"{sum(f.long_lines for f in every)}."
        ),
        "",
        "Files without a module docstring: "
        + (", ".join(f"`{n}`" for n in nodoc) or "none")
        + ".",
    ]
    if unlinted:
        out += [
            "",
            f"**Not linted** ({len(unlinted)} files): the linter columns are too low.",
        ]
    if build is not None:
        out += ["", build.rstrip("\n")]
    return "\n".join(out) + "\n"


# ---- the test of the clean areas --------------------------------------------------------------------------------


def failures(
    areas: dict[str, list[FileDebt]], clean: Iterable[str] = CLEAN
) -> list[str]:
    """What the clean areas owe, one line each; empty when they owe nothing."""
    out = []
    for name in clean:
        for f in sorted(areas.get(name, []), key=lambda f: f.module.file):
            file = f.module.file
            if not f.linted:
                out.append(f"{file}: not linted")
            if f.no_module_doc:
                out.append(f"{file}: no module docstring")
            out += [f"{file}:{no}: raised heartbeats" for no in f.heartbeats]
            for x in f.debts:
                where = f"{file}:{x.decl.line}: `{x.decl.name}`"
                if x.no_doc:
                    out.append(f"{where}: no docstring")
                if x.long:
                    out.append(
                        f"{where}: a proof of {x.proof} lines (at most {LONG_PROOF})"
                    )
                out += [
                    f"{file}:{no}: `erw` in `{x.decl.name}`" for no in x.erw
                ]
                out += [
                    f"{file}:{no}: `simp` not last in `{x.decl.name}`"
                    for no in x.flexible
                ]
                out += [
                    f"{file}:{no}: raised heartbeats in `{x.decl.name}`"
                    for no in x.heartbeats
                ]
                out += [
                    f"{file}:{w.line}: `{w.linter or 'lean'}` in `{x.decl.name}`"
                    for w in x.linters
                ]
    return out


# ---- command line -----------------------------------------------------------------------------------------------


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    ap.add_argument("what", choices=["export", "lint", "report", "check"])
    ap.add_argument("--json", type=Path, default=CACHE / "paths.json")
    ap.add_argument("--cache", type=Path, default=CACHE)
    ap.add_argument("--out", type=Path, default=CACHE)
    ap.add_argument("--prefix", default="debt-")
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--rev", default=None)
    ap.add_argument(
        "--build-log",
        type=Path,
        default=None,
        help="the output of `lake build`, for the warnings of the plain build",
    )
    args = ap.parse_args(argv)
    if args.what == "export":
        names = [s.name for s in A.statements() if s.proved]
        args.json.parent.mkdir(parents=True, exist_ok=True)
        A.run_exporter(names, args.json)
        print(f"{args.json}: the paths of {len(names)} proved statements")
        return 0
    ex = A.load(args.json)
    if args.what in ("lint", "check"):
        files = [
            m.file
            for m in hand_written(ex)
            if args.what == "lint" or area(m.name) in CLEAN
        ]
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for file, output in zip(
                files,
                pool.map(lambda f: lint_file(f, args.cache), files),
                strict=True,
            ):
                if args.what == "lint":
                    print(
                        f"{file}: {len(warnings(output))} warnings", flush=True
                    )
        if args.what == "lint":
            return 0
        found = failures(collect(ex, A.read_sources(), args.cache))
        for line in found:
            print(line)
        clean = ", ".join(f"`{n}`" for n in CLEAN)
        if found:
            print(
                f"lean_debt check: the areas {clean} owe something again ({len(found)})"
            )
            return 1
        print(f"lean_debt check: the areas {clean} owe nothing")
        return 0
    rev = args.rev or A._rev()
    areas = collect(ex, A.read_sources(), args.cache)
    args.out.mkdir(parents=True, exist_ok=True)
    for name, fds in areas.items():
        target = args.out / f"{args.prefix}{name.lower()}.md"
        target.write_text(area_report(name, fds, rev), encoding="utf-8")
    target = args.out / f"{args.prefix}summary.md"
    build = (
        build_section(args.build_log.read_text(encoding="utf-8"))
        if args.build_log
        else None
    )
    target.write_text(
        summary(areas, len(ex.roots), rev, build), encoding="utf-8"
    )
    print(f"{len(areas)} areas and the summary in {args.out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
