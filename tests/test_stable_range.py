"""Every classical group in the stable range has the value of its stem (Freudenthal), on the real data."""

from __future__ import annotations

from conftest import real_bundle


def test_a_known_stem_fills_its_stable_range() -> None:
    atlases = {a["id"]: a for a in real_bundle()["atlases"]}

    def shown(cell: dict) -> tuple[dict, dict] | None:  # type: ignore[type-arg]
        v = (cell["view"].get("sections") or {}).get("integral")
        return (v, cell["cands"][v["c"]]) if v else None

    def cells(atlas: str) -> list[dict]:  # type: ignore[type-arg]
        return [c for p in atlases[atlas]["pages"] for c in p["cells"]]

    def whole(got: tuple[dict, dict] | None) -> bool:  # type: ignore[type-arg]
        return (
            got is not None
            and got[0]["status"] != "open_unknown"
            and not got[1]["localization"]
            and "?" not in got[0]["plain"]
        )

    known = {
        c["source"]["k"] for c in cells("classical_stable") if whole(shown(c))
    }
    assert 24 in known
    stable = [
        (c["target"]["n"], k, whole(shown(c)))
        for c in cells("classical_unstable")
        if (k := c["source"]["i"] - c["target"]["n"]) in known
        and c["target"]["n"] >= k + 2
    ]
    assert (
        26,
        24,
        True,
    ) in stable  # π_50(S^26): only its 2-primary part was shown
    assert [(n, k) for n, k, ok in stable if not ok] == []
