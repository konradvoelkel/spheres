"""The graph of the paper, its text and the atlas fit together (`scripts/paper.py`)."""

from __future__ import annotations

import dataclasses
import os

import paper_tex
import pytest

import paper

pytestmark = pytest.mark.skipif(
    os.environ.get("PAPER") != "1",
    reason="the paper is a paused draft (paper/README.md); PAPER=1 runs it",
)


@pytest.fixture(scope="module")
def real() -> paper.Paper:
    return paper.Paper()


def test_graph_text_and_atlas_agree(real: paper.Paper) -> None:
    assert list(paper.problems(real)) == []


def test_a_cycle_a_gap_and_a_wrong_reference_are_found(
    real: paper.Paper,
) -> None:
    broken = paper.Paper()
    chapters = [
        dataclasses.replace(c, nodes=list(c.nodes)) for c in real.chapters
    ]
    first, second = chapters[1].nodes[:2]
    chapters[1].nodes[0] = dataclasses.replace(first, uses=[second.label])
    chapters[1].nodes[1] = dataclasses.replace(
        second, sources=[["Nobody1900", "p. 1"]]
    )
    dropped = next(n for n in chapters[-1].nodes if n.notes)
    chapters[-1].nodes.remove(dropped)
    broken.chapters = chapters
    found = "\n".join(paper.problems(broken))
    assert f"{first.label} uses {second.label}, which comes later" in found
    assert "Nobody1900 is no reference" in found
    assert f"note claim {dropped.notes[0]} is covered by no node" in found


def test_the_closure_names_what_is_not_proved_here(real: paper.Paper) -> None:
    rests = paper.closure(real)
    assert rests["alg:primary"] == set()
    assert "inp:freudenthal" in rests["sph:freudenthal"]


def test_prose_becomes_tex() -> None:
    got = paper_tex.text("**No** `so_x` at $n≥2$: π_3 & 5%", {}, {"so_x": 1})
    assert got == (
        r"\textbf{No} \atlasid{so\_x} at $n\geq 2$: ${}\pi $\_3 \& 5\%"
    )
