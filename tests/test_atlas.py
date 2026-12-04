"""The real atlas: clean, canonical, and the cells the seed is about."""
from __future__ import annotations

import subprocess
import sys

import pytest

from atlas.expr import ExprError, compile_expr
from atlas.loader import load_rt, to_plain
from atlas.model import Atlas, realization_target
from conftest import ATLAS, ROOT, SCHEMA


@pytest.fixture(scope="module")
def atlas():
    return Atlas(to_plain(load_rt(ATLAS)))


@pytest.fixture(scope="module")
def table(atlas):
    return atlas.resolve(atlas.candidates())


def pick(table, pos, base):
    slot = table[pos]
    return slot["cands"][slot["pick"][base]]


def test_atlas_validates_strict():
    r = subprocess.run([sys.executable, str(ROOT / "scripts/validate_atlas.py"), str(ATLAS), str(SCHEMA), "--strict"],
                       capture_output=True, text=True)
    assert r.returncode == 0, r.stdout + r.stderr


def test_atlas_is_canonical():
    r = subprocess.run([sys.executable, str(ROOT / "scripts/fmt_atlas.py"), "--check", str(ATLAS)],
                       capture_output=True, text=True)
    assert r.returncode == 0, r.stdout + r.stderr


def test_cli_exit_codes(tmp_path):
    v = [sys.executable, str(ROOT / "scripts/validate_atlas.py")]
    assert subprocess.run(v + [str(tmp_path / "missing.yaml"), str(SCHEMA)], capture_output=True).returncode == 2
    bad = tmp_path / "bad.yaml"
    bad.write_text("schema_version: 2\n")
    r = subprocess.run(v + [str(bad), str(SCHEMA), "--format", "github"], capture_output=True, text=True)
    assert r.returncode == 1 and r.stdout.startswith("::error file=")


@pytest.mark.parametrize("src", ["__import__('os')", "a.b", "f(1)", "1.5", "2 ** 3", "x[0]", "lambda: 1", "'s'"])
def test_expr_rejects(src):
    with pytest.raises(ExprError):
        compile_expr(src, {"a", "x"})


def test_expr_evaluates():
    assert compile_expr("s >= 2 and (q == 1 or not b)", {"s", "q", "b"})({"s": 2, "q": 3, "b": 0}) is True
    assert compile_expr("1 < a < 3", {"a"})({"a": 2}) is True
    assert compile_expr("2*d - 1", {"d"})({"d": 4}) == 7


@pytest.mark.parametrize("pos,expected", [
    ((4, 2, 4, 2, "sheaf"), "\\GW"),          # morel_line, b = q
    ((4, 2, 5, 3, "sheaf"), "\\W"),           # morel_line, b > q
    ((4, 2, 2, 0, "sheaf"), "\\KMW_{2}"),     # first non-trivial sheaf
    ((3, 2, 3, 2, "sheaf"), "\\GW"),          # a2_minus_0_line, degree
    ((3, 2, 2, 2, "sheaf"), "0"),             # vanishing
    ((2, 1, 3, 2, "sheaf"), "\\GW"),          # Hopf entry
    ((7, 4, 4, 0, "sheaf"), "\\KM_{6}/24\\mathbin{.}\\GWsh^{4}_{5}"),
])
def test_cells_over_perfect_field(table, pos, expected):
    base = "char0_field" if pos[:2] == (7, 4) else "perfect_field"
    assert pick(table, pos, base).latex == expected


def test_spec_z_is_not_filled_by_field_theorems(table):
    assert pick(table, (3, 2, 2, 2, "sheaf"), "Spec_Z").latex == "?"
    assert "Spec_Z" not in table[(4, 2, 2, 0, "sheaf")]["pick"]


def test_hopf_rule_transports_c_sections(table):
    c = pick(table, (2, 1, 6, 4, "sections"), "C")
    assert (c.origin, c.latex, c.via) == ("rule_iso", "\\mathbb{Z}/12", "pi_6_4_of_s_3_2_c")


def test_char0_beats_conjecture_at_c(table):
    pos = (8, 4, 5, 0, "sheaf")
    assert pick(table, pos, "C").status == "proved"
    assert pick(table, pos, "perfect_field").status == "conjecture"
    assert pick(table, pos, "F_q").status == "conjecture"


def test_sections_evaluation(atlas, table):
    c = pick(table, (3, 2, 3, 2, "sections"), "C")
    assert atlas.sections_value(c, "C")["latex"] == "\\mathbb{Z}"
    assert atlas.sections_value(c, "perfect_field")["latex"] == "\\GW(k)"


def test_realization_targets():
    assert realization_target("complex_betti", 2, 1, 3, 2)[:2] == ("classical_unstable", {"a": 3, "p": 2})
    assert realization_target("real_betti", 2, 1, 3, 2)[:2] == ("classical_unstable", {"a": 1, "p": 1})
    assert realization_target("c2_betti", 2, 1, 3, 2)[2] == "\\pi^{C_2}_{1+2\\sigma}(S^{1+\\sigma})"
    assert realization_target("stabilization", 2, 1, 3, 2)[:2] == ("motivic_stable", {"k": 1, "t": 1})
