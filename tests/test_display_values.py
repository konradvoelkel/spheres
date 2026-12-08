"""Values the site shows as what they are (UX review 2026-12-06): the bundle's display form and the
hypotheses a value needs on the base shown (`build_browser_data.finish`)."""

from __future__ import annotations

from pathlib import Path
from typing import Any

import pytest
from atlas.loader import load_rt, to_plain
from atlas.model import Atlas, Candidate
from build_browser_data import finish

ROOT = Path(__file__).resolve().parents[1]


@pytest.fixture(scope="module")
def atlas() -> Atlas:
    return Atlas(to_plain(load_rt(ROOT / "data" / "atlas.yaml")))


@pytest.fixture(scope="module")
def cands(atlas: Atlas) -> list[Candidate]:
    return atlas.base_candidates()


@pytest.fixture(scope="module")
def table(
    atlas: Atlas, cands: list[Candidate]
) -> dict[tuple[Any, ...], dict[str, Any]]:
    return atlas.resolve(cands)


def shown(c: Candidate) -> dict[str, Any]:
    return {
        "c": 0,
        "latex": c.latex,
        "plain": c.plain,
        "status": c.status,
        "verification": c.verification,
    }


def cand(cands: list[Candidate], origin: str, **idx: int) -> Candidate:
    return next(
        c
        for c in cands
        if c.origin_id == origin
        and all({**c.target, **c.source}.get(k) == v for k, v in idx.items())
    )


def test_a_value_keeps_the_hypotheses_the_base_lacks(
    atlas: Atlas,
    cands: list[Candidate],
    table: dict[tuple[Any, ...], dict[str, Any]],
) -> None:
    """pi_{6,4}(S^{3,2}) = Z/3 (3-primary) needs char != 2 and k nonreal: under "perfect field k"
    they go with it; over C (char 0, algebraically closed) nothing is missing."""
    c = cand(cands, "pi_6_4_of_s_3_2_three_part")
    d = shown(c)
    finish(atlas, c, d, "perfect_field", table)
    assert sorted(d["requires"]) == ["char_ne_2", "nonreal"]
    d = shown(c)
    finish(atlas, c, d, "C", table)
    assert "requires" not in d


def test_weight_zero_over_c_shows_the_classical_stem(
    atlas: Atlas,
    cands: list[Candidate],
    table: dict[tuple[Any, ...], dict[str, Any]],
) -> None:
    """Motivic stable over C, weight 0: pi^s_3 is printed as Z/24, read from the classical stable
    atlas (Toda's table); the family's own writing is kept."""
    c = cand(cands, "levine_weight_zero", s=3, w=0)
    d = shown(c)
    finish(atlas, c, d, "C", table)
    assert d["latex"] == r"\mathbb{Z}/24"
    assert d["printed"] == r"\pi^s_{3}"
    assert [r[2] for r in d["read"]] == ["toda_stable_stems"]
    # a sheaf (no table given) is not resolved
    d = shown(c)
    finish(atlas, c, d, "C", None)
    assert d["latex"] == r"\pi^s_{3}" and "printed" not in d


@pytest.mark.parametrize(
    "k,latex",
    [
        (33, r"(\mathbb{Z}/2)^{5}"),
        (32, r"(\mathbb{Z}/2)^{4}"),
        (
            23,
            r"\mathbb{Z}/16\oplus\mathbb{Z}/8\oplus\mathbb{Z}/2\oplus\mathbb{Z}/9\oplus\mathbb{Z}/3"
            r"\oplus\mathbb{Z}/5\oplus\mathbb{Z}/7\oplus\mathbb{Z}/13",
        ),
    ],
)
def test_stable_stems_are_shown_normalized(
    atlas: Atlas,
    cands: list[Candidate],
    table: dict[tuple[Any, ...], dict[str, Any]],
    k: int,
    latex: str,
) -> None:
    c = cand(cands, "iwx_stable_stems_20_90", k=k)
    d = shown(c)
    finish(atlas, c, d, "integral", table)
    assert d["latex"] == latex
    assert d["printed"] == c.latex


def test_every_pi_n_of_s_n_has_a_classical_source(
    cands: list[Candidate],
) -> None:
    """pi_n(S^n) = Z is the degree (Hopf; Hatcher, Corollary 4.25) on every sphere, an integral value of the classical
    atlas itself, so that transport, which fills only empty slots, never shows Morel's value carried by complex
    realization there (audit A1, 2026-12-08: pi_10(S^10) was sourced via Morel)."""
    for n in range(1, 36):  # the display window of the classical unstable atlas
        own = [
            c
            for c in cands
            if c.atlas == "classical_unstable"
            and c.target.get("n") == n
            and c.source.get("i") == n
            and not c.localization
            and c.origin in ("entry", "table", "family")
            and c.status == "proved"
        ]
        assert own and all(c.plain == "Z" for c in own), n
        assert any(c.origin_id == "classical_degree" for c in own), n
