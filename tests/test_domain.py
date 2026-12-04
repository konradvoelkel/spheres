"""The typed domain (SPEC §15.3): built after a clean validation, its invariants hold."""

from __future__ import annotations

import dataclasses
from pathlib import Path
from typing import Any

import deal
import pytest
from atlas import domain
from atlas import terms as T
from atlas.loader import load_rt, to_plain
from conftest import minimal

ROOT = Path(__file__).resolve().parents[1]


@pytest.fixture(scope="module")
def plain() -> dict[str, Any]:
    d: dict[str, Any] = to_plain(load_rt(ROOT / "data" / "atlas.yaml"))
    return d


def test_the_atlas_builds(plain: dict[str, Any]) -> None:
    dom = domain.build(plain)
    assert len(dom.entries) == len(plain["entries"])
    assert len(dom.tables) == len(plain["tables"])
    cells = [c for tb in dom.tables.values() for c in tb.cells]
    assert cells and all(c.value.term is not None for c in cells)
    e = next(iter(dom.entries.values()))
    assert isinstance(e.verification, domain.Verification)


def test_the_minimal_fixture_builds() -> None:
    domain.build(minimal())


def test_the_domain_is_immutable(plain: dict[str, Any]) -> None:
    e = next(iter(domain.build(plain).entries.values()))
    field, method = "status", "__setitem__"  # names, so mypy lets us try
    with pytest.raises(dataclasses.FrozenInstanceError):
        setattr(e, field, "conjecture")
    with pytest.raises(AttributeError):  # a read-only mapping
        getattr(e.source, method)("a", 99)


def broken(fn: Any) -> dict[str, Any]:
    d: dict[str, Any] = minimal()
    fn(d)
    return d


@pytest.mark.parametrize(
    "mutate",
    [
        lambda d: d["entries"][0]["base"].update(id="nowhere"),
        lambda d: d["entries"][0].update(atlas="nowhere"),
        lambda d: d["entries"][0]["citations"][0].update(ref="Nobody1999"),
        lambda d: d["entries"][0].update(source={"x": 1}),
        lambda d: d["entries"][0].update(status="maybe"),
        lambda d: d["entries"][0]["verification"].update(
            level="citation_checked", by=None
        ),
        lambda d: d["entries"].append(dict(d["entries"][0])),
    ],
)
def test_invariants_catch_what_the_validator_must_not_miss(
    mutate: Any,
) -> None:
    with pytest.raises(deal.InvContractError):
        domain.build(broken(mutate))


def test_values_are_well_formed_terms(plain: dict[str, Any]) -> None:
    dom = domain.build(plain)
    for f in dom.families.values():
        if f.value.term is not None:
            assert T.well_formed(f.value.term, dom.voc)
