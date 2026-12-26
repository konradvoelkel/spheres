"""scripts/tauceti_pin.py: reading a diff of TauCeti against our library, on synthetic input (no network, no clone)."""

from __future__ import annotations

import tauceti_pin as P


def test_the_pin_is_read_from_the_lakefile() -> None:
    text = '[[require]]\nname = "TauCeti"\ngit = "x"\nrev = "main-2026-12-24"\n'
    assert P.pinned(text) == "main-2026-12-24"
    assert P.NIGHTLY.fullmatch(P.pinned((P.LEAN / "lakefile.toml").read_text()))


def test_the_newest_nightly_ignores_other_tags() -> None:
    assert (
        P.newest(["main-2026-12-24", "v9", "main-2026-12-25", "main-x"])
        == "main-2026-12-25"
    )


def test_a_name_is_gained_only_if_it_is_not_removed_elsewhere() -> None:
    diff = "\n".join(
        [
            "--- a/TauCeti/A.lean",
            "+++ b/TauCeti/A.lean",
            "-theorem moved (n : ℕ) : n = n := rfl",
            "+++ b/TauCeti/B.lean",
            "+theorem moved (n : ℕ) : n = n := rfl",
            "+@[simp] lemma Foo.bar_baz {n : ℕ} : n = n := rfl",
            "+public noncomputable def qux : ℕ := 0",
            "+  a theorem in prose",
        ]
    )
    assert P.gained(diff) == {
        "Foo.bar_baz": "TauCeti/B.lean",
        "qux": "TauCeti/B.lean",
    }


def test_only_imported_modules_are_reported() -> None:
    status = (
        "M\tTauCeti/A.lean\nD\tTauCeti/B.lean\n"
        "R090\tTauCeti/C.lean\tTauCeti/D.lean\nM\tTauCeti/E.lean\nA\tTauCeti/F.lean"
    )
    assert P.touched(status, {"TauCeti.A", "TauCeti.B", "TauCeti.C"}) == {
        "deleted": ["TauCeti.B"],
        "renamed": ["TauCeti.C → TauCeti.D"],
        "changed": ["TauCeti.A"],
    }


def test_our_imports_are_found() -> None:
    text = "module\npublic import TauCeti.A.B\nimport TauCeti.C\nimport Mathlib.D\n"
    assert P.IMPORT.findall(text) == ["TauCeti.A.B", "TauCeti.C"]


def test_names_are_compared_by_two_components() -> None:
    assert P.key("TauCeti.Foo.bar") == P.key("Foo.bar") == "Foo.bar"
    assert P.key("Foo.map") != P.key("Bar.map")
    assert P.key("map") is None
    assert P.key("cube_update") == "cube_update"
