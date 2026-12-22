"""The published-differentials layer: the parsing trap and the rank comparison.

The layer is off by default and `scripts/cofibre_blind_test.py` never reads it, so the blind test stays a test.
"""

import importlib.util
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def load(name):
    spec = importlib.util.spec_from_file_location(
        name, ROOT / "scripts" / f"{name}.py"
    )
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


cp = load("cofibre_published")


def test_a_target_is_a_list_of_coefficients_not_of_indices():
    """(D1) writes `[0]` for a vanishing differential. Read as an index it would be the first basis element,
    which turned every zero d_2 into a differential and put the bound below the known order of 63 stems."""
    assert cp.parse_vector("[0]") == 0
    assert cp.parse_vector("[]") == 0
    assert cp.parse_vector("[1]") == 0b1
    assert cp.parse_vector("[0, 1]") == 0b10
    assert cp.parse_vector("[1, 0, 1]") == 0b101


def test_the_rank_not_the_count_is_what_a_published_rank_bounds():
    """Two sources with one target give rank 1, and their sum survives: the situation of REPORT.md 4."""
    assert cp.rank_f2([0b101, 0b101]) == 1
    assert cp.rank_f2([0b101, 0b011]) == 2
    assert cp.rank_f2([0b101, 0b011, 0b110]) == 2
    assert cp.rank_f2([]) == 0
