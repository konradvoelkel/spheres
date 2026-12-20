"""scripts/lean_debt.py: the debt of the declarations on the proof paths is read from the export, the lines of the
files and the output of Lean with mathlib's linters on."""

from __future__ import annotations

import dataclasses
from pathlib import Path

import argument_page as A
import lean_debt as D
from test_argument_page import A_MOD, B_MOD, export

LEAN_OUTPUT = """\
AtlasOfSpheres/Theory/Classical/A.lean:21:2: warning: The `simp` tactic is flexible.

Note: This linter can be disabled with `set_option linter.flexible false`
AtlasOfSpheres/Theory/Classical/A.lean:22:100: warning: This line exceeds the 100 character limit.

Note: This linter can be disabled with `set_option linter.style.longLine false`
AtlasOfSpheres/Theory/Classical/A.lean:23:0: warning: declaration uses `sorry`
AtlasOfSpheres/Theory/Classical/A.lean:90:0: warning: unused variable `h`

Note: This linter can be disabled with `set_option linter.unusedVariables false`
AtlasOfSpheres/Theory/Classical/A.lean:95:0: error: unknown identifier
"""


def lines_of(text: str) -> list[str]:
    return text.split("\n")


A_FILE = lines_of(
    "\n".join(
        [
            "/-! # A -/",  # 1
            *[""] * 7,  # 2-8
            "/-- The space $X$. -/",  # 9
            "def X : Type := Unit",  # 10
            *[""] * 3,  # 11-13
            "set_option maxHeartbeats 400000 in",  # 14
            "",  # 15
            "",  # 16
            "",  # 17
            "",  # 18
            "/-- **The space is not empty.** -/",  # 19
            "theorem first : Nonempty X := by",  # 20
            "  simp  -- no erw here",  # 21
            "  erw [foo]",  # 22
            "  exact ⟨()⟩",  # 23
            *[""] * 16,  # 24-39
            "lemma second :",  # 40
            "    True :=",  # 41
            "  trivial",  # 42
            "",  # 43
        ]
    )
)


def the_export() -> A.Export:
    return A.parse(export())


def test_area_of_a_module() -> None:
    assert D.area("AtlasOfSpheres.Theory.Classical.FirstStem") == "Classical"
    assert D.area("AtlasOfSpheres.ForMathlib.Topology.X") == "ForMathlib"
    assert D.area("AtlasOfSpheres.Interface.Groups") == "Interface"
    assert D.area("AtlasOfSpheres.TauCeti") == "top"
    assert D.area("AtlasOfSpheres.ClassicalUnstable.Families") == ""
    assert D.area("AtlasOfSpheres") == ""


def test_warnings_of_lean() -> None:
    ws = D.warnings(LEAN_OUTPUT)
    assert [(w.line, w.linter) for w in ws] == [
        (21, "linter.flexible"),
        (22, "linter.style.longLine"),
        (23, ""),
        (90, "linter.unusedVariables"),
    ]
    assert ws[0].text == "The `simp` tactic is flexible."
    assert D.warnings("") == []


def test_length_of_a_proof() -> None:
    ex = the_export()
    first = ex.declarations["AtlasOfSpheres.A.first"]
    second = ex.declarations["AtlasOfSpheres.A.second"]
    # `first` is on the lines 20 to 23, its statement ends on line 20
    assert (first.line, first.last_line) == (20, 23)
    assert D.proof_lines(first, A_FILE) == 3
    # `second` is on the lines 40 to 43, its statement ends on line 41
    assert D.proof_lines(second, A_FILE) == 2


def test_debt_of_a_declaration() -> None:
    ex = the_export()
    found = D.warnings(LEAN_OUTPUT)
    first = D.debt_of(
        ex.declarations["AtlasOfSpheres.A.first"], A_FILE, found, "Theorem"
    )
    assert not first.no_doc
    assert first.erw == [22]  # the word in the comment of line 21 is not one
    assert first.flexible == [21]
    assert [w.linter for w in first.linters] == ["linter.style.longLine", ""]
    assert not first.long
    assert first.any
    second = D.debt_of(
        ex.declarations["AtlasOfSpheres.A.second"], A_FILE, found, "Lemma"
    )
    assert second.no_doc
    assert second.any
    assert not (second.erw or second.flexible or second.linters)
    x = D.debt_of(
        ex.declarations["AtlasOfSpheres.X"], A_FILE, found, "Definition"
    )
    assert not x.any
    assert x.proof == 0  # only the proofs of theorems are measured


def test_a_long_proof_is_named() -> None:
    ex = the_export()
    d = ex.declarations["AtlasOfSpheres.A.first"]
    long = A_FILE[:20] + ["  skip"] * 60 + A_FILE[23:]
    longer = dataclasses.replace(d, last_line=20 + 60)
    debt = D.debt_of(longer, long, [], "Theorem")
    assert debt.proof == 60
    assert debt.long


def file_debt() -> D.FileDebt:
    ex = the_export()
    decls = [d for d in ex.declarations.values() if d.module == A_MOD]
    return D.file_debt(
        ex.modules[A_MOD],
        decls,
        A_FILE,
        LEAN_OUTPUT,
        lambda _f: A_FILE,
    )


def test_debt_of_a_file() -> None:
    fd = file_debt()
    assert fd.on_path == 3
    assert fd.linted
    assert fd.heartbeats == [14]  # no declaration of the paths follows it
    assert fd.elsewhere == {"linter.unusedVariables": 1}
    numbers = dict(zip(D.COLUMNS, D.counts([fd]), strict=True))
    assert numbers == {
        "files": 1,
        "declarations on the paths": 3,
        "without a docstring": 1,
        "proofs over 50 lines": 0,
        "`erw`": 1,
        "`simp` not last": 1,
        "raised heartbeats": 1,
        "other linter warnings": 2,
    }


def test_report_of_an_area_and_summary() -> None:
    fd = file_debt()
    text = D.area_report("Classical", [fd], "abc1234")
    assert "# Debt on the proof paths: `Classical`" in text
    assert "### `Theory/Classical/A.lean`" in text
    assert "- **`erw`** (1): `A.first` (line 22)" in text
    assert "- **`simp` that is not the last tactic** (1)" in text
    assert "- **Without a docstring, lemmas** (1): `A.second` (40)" in text
    assert "Raised heartbeats outside the paths**: line 14" in text
    assert "`linter.unusedVariables` 1" in text
    text = D.summary({"Classical": [fd]}, 1, "abc1234")
    assert "| `Classical` | 1 | 3 | 1 | 0 | 1 | 1 | 1 | 2 |" in text
    assert "| **all** | 1 | 3 | 1 | 0 | 1 | 1 | 1 | 2 |" in text
    assert "Not linted" not in text


def test_a_file_that_was_not_linted_is_said() -> None:
    ex = the_export()
    fd = D.file_debt(
        ex.modules[B_MOD],
        [d for d in ex.declarations.values() if d.module == B_MOD],
        [],
        None,
        lambda _f: [],
    )
    assert not fd.linted
    assert "**Not linted**" in D.file_section(fd)
    assert "**Not linted** (1 files)" in D.summary({"Classical": [fd]}, 1, "x")


def test_the_lint_is_kept_by_the_text_of_the_file(tmp_path: Path) -> None:
    lean = tmp_path / "lean"
    (lean / "AtlasOfSpheres").mkdir(parents=True)
    file = lean / "AtlasOfSpheres" / "A.lean"
    file.write_text("theorem a : True := trivial\n", encoding="utf-8")
    cache = tmp_path / "cache"
    assert D.cached_lint("lean/AtlasOfSpheres/A.lean", cache, lean) is None
    cache.mkdir()
    D._lint_path(file.read_text(encoding="utf-8"), cache).write_text(
        "kept", encoding="utf-8"
    )
    assert D.cached_lint("lean/AtlasOfSpheres/A.lean", cache, lean) == "kept"
    assert D.lint_file("lean/AtlasOfSpheres/A.lean", cache, lean) == "kept"
    file.write_text("theorem a : True := by trivial\n", encoding="utf-8")
    assert D.cached_lint("lean/AtlasOfSpheres/A.lean", cache, lean) is None


BUILD_LOG = """\
⚠ [3/9] Replayed AtlasOfSpheres.Theory.Morel.MorelDivisor
warning: AtlasOfSpheres/Theory/Morel/MorelDivisor.lean:65:8: Overlapping instance parameters in `a.b`:

⚠️ `[IsDomain A]` may be removed.
warning: AtlasOfSpheres/Theory/Morel/MorelDivisor.lean:70:8: Overlapping instance parameters in `c`:
warning: AtlasOfSpheres/Maps.lean:12:4: Variable name `h` is not explicitly referenced.
warning: AtlasOfSpheres/Maps.lean:30:8: declaration uses `sorry`
Build completed successfully (9 jobs).
"""


def test_warnings_of_the_plain_build(tmp_path: Path) -> None:
    ws = D.build_warnings(BUILD_LOG)
    assert ws == {
        "AtlasOfSpheres/Theory/Morel/MorelDivisor.lean": {
            "Overlapping instance parameters in `…`": 2
        },
        "AtlasOfSpheres/Maps.lean": {
            "Variable name `…` is not explicitly referenced.": 1
        },
    }
    lean = tmp_path / "lean"
    (lean / "AtlasOfSpheres").mkdir(parents=True)
    (lean / "AtlasOfSpheres" / "Maps.lean").write_text(
        "-- ATLAS-STUB-BEGIN: x\n", encoding="utf-8"
    )
    text = D.build_section(BUILD_LOG, lean)
    assert (
        "| `Morel` | 2 | Overlapping instance parameters in `…` (2) |" in text
    )
    assert "| `generated statements` | 1 |" in text
    assert "`AtlasOfSpheres/Theory/Morel/MorelDivisor.lean` (2)" in text
    assert "None." in D.build_section("Build completed successfully.", lean)
    fd = file_debt()
    assert text.rstrip() in D.summary({"Classical": [fd]}, 1, "x", text)


def test_a_clean_area_that_owes_something_fails() -> None:
    fd = file_debt()
    found = D.failures({"Classical": [fd]}, ["Classical"])
    assert (
        "lean/AtlasOfSpheres/Theory/Classical/A.lean:14: raised heartbeats"
        in found
    )
    assert any(
        line.endswith("`AtlasOfSpheres.A.second`: no docstring")
        for line in found
    )
    assert any("`erw` in `AtlasOfSpheres.A.first`" in line for line in found)
    assert any(
        "`simp` not last in `AtlasOfSpheres.A.first`" in line for line in found
    )
    assert D.failures({"Classical": [fd]}, ["Groups"]) == []


def test_a_clean_area_that_owes_nothing_passes() -> None:
    fd = file_debt()
    owed = dataclasses.replace(
        fd,
        debts=[
            dataclasses.replace(
                x, no_doc=False, erw=[], flexible=[], heartbeats=[], linters=[]
            )
            for x in fd.debts
        ],
        heartbeats=[],
    )
    assert D.failures({"Classical": [owed]}, ["Classical"]) == []
    assert D.failures(
        {"Classical": [dataclasses.replace(owed, linted=False)]}, ["Classical"]
    ) == [f"{owed.module.file}: not linted"]


def test_classical_is_clean() -> None:
    assert "Classical" in D.CLEAN


def test_groups_is_clean() -> None:
    assert "Groups" in D.CLEAN


def test_presheaf_is_clean() -> None:
    assert "Presheaf" in D.CLEAN


def test_motivic_is_clean() -> None:
    assert "Motivic" in D.CLEAN


def test_foundations_is_clean() -> None:
    assert "Foundations" in D.CLEAN
