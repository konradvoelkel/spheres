"""Value terms (SPEC §15.2): parsing, rendering, normal form, comparison."""

from __future__ import annotations

from pathlib import Path

import pytest
from atlas import terms as T
from atlas.compare import cell_resolver, compare_values
from atlas.model import Atlas
from conftest import real_atlas

ROOT = Path(__file__).resolve().parents[1]


@pytest.fixture(scope="module")
def atlas() -> Atlas:
    return real_atlas()


def nf(text: str, A: Atlas) -> T.NF:
    return T.normalize(T.parse(text, A.voc), A.voc)


def all_values(A: Atlas) -> list[str]:
    d = A.d
    vals = [it["value"] for c in ("entries", "families") for it in d[c]]
    vals += [c["value"] for tb in d["tables"] for c in tb["cells"]]
    vals += [
        ev
        for sh in d["vocabularies"]["sheaves"]
        for ev in sh.get("evaluations", [])
    ]
    return sorted({str(v["plain"]) for v in vals if "sheaf" not in v})


def test_every_value_in_the_atlas_is_a_term_and_round_trips(
    atlas: Atlas,
) -> None:
    for text in all_values(atlas):
        t = T.parse(text, atlas.voc)
        again = T.render_plain(t, atlas.voc)
        assert again.replace(" ", "") == text.replace(" ", ""), text
        assert T.parse(again, atlas.voc) == t


@pytest.mark.parametrize(
    ("a", "b"),
    [
        ("0 . Z/2", "Z/2"),
        ("Z/3 . 0", "Z/3"),
        ("K^MW_0", "GW"),
        ("K^MW_-2", "W"),
        ("K^M_3/2 + mu_24", "mu_24 + K^M_3/2"),
    ],
)
def test_equal(a: str, b: str, atlas: Atlas) -> None:
    """Only what has a symbol or an extension: test_contracts compares every finitely generated group."""
    assert T.compare(nf(a, atlas), nf(b, atlas)) == "equal"


@pytest.mark.parametrize(
    ("a", "b", "how"),
    [
        ("Z", "GW", "incomparable"),
        ("Z + GW", "Z/2 + GW", "incomparable"),
        ("F_5 . GW^3_4", "F_5 + GW^3_4", "incomparable"),
        ("?", "Z", "open"),
    ],
)
def test_not_equal(a: str, b: str, how: str, atlas: Atlas) -> None:
    assert T.compare(nf(a, atlas), nf(b, atlas)) == how


def test_zero_and_concrete(atlas: Atlas) -> None:
    assert nf("0", atlas).zero
    assert nf("(Z/2)^0", atlas).zero
    assert not nf("Z/2", atlas).zero
    assert not nf("GW", atlas).concrete


def test_templates_are_instantiated(atlas: Atlas) -> None:
    t = T.parse("K^M_@{2-n}/24 . pi_{@{n+1},@{n}} f0 KQ", atlas.voc)
    assert not T.is_concrete(t)
    with pytest.raises(T.TermError):
        T.normalize(t, atlas.voc)
    c = T.instantiate(t, {"n": 1})
    assert T.is_concrete(c)
    assert T.render_plain(c, atlas.voc) == "K^M_1/24 . pi_{2,1} f0 KQ"


def test_latex(atlas: Atlas) -> None:
    t = T.parse("(Z/2)^2 + pi^s_3", atlas.voc)
    assert T.render_latex(t, atlas.voc) == (
        r"(\mathbb{Z}/2)^{2}\oplus\pi^s_{3}"
    )


@pytest.mark.parametrize(
    "bad", ["Z/0", "Z_2/0", "R", "(Z/2", "Z +", "Z/2)^x", "K^MW_"]
)
def test_parse_errors(bad: str, atlas: Atlas) -> None:
    with pytest.raises(T.TermError):
        T.normalize(T.parse(bad, atlas.voc), atlas.voc)


@pytest.mark.parametrize("bad", ["Z/0", "Z_2/0", "Z/2 + (Z/4)/0"])
def test_the_parser_refuses_a_quotient_by_zero(bad: str, atlas: Atlas) -> None:
    """The validator only parses a value (W067), so the parser has to say it."""
    with pytest.raises(T.TermError, match="quotient by 0"):
        T.parse(bad, atlas.voc)


def test_prime_powers() -> None:
    assert T.prime_powers(504) == (8, 9, 7)
    assert T.prime_powers(1) == ()


def test_symbol_slots_must_be_numbered() -> None:
    with pytest.raises(T.TermError):
        T.make_symbol("X", "X_#1", "X_{#1}")
    with pytest.raises(T.TermError):
        T.make_symbol("X", "X_#0", "X")


def test_cell_symbols_resolve_to_their_values(atlas: Atlas) -> None:
    table = atlas.resolve(atlas.base_candidates())
    res = cell_resolver(atlas, table, "integral")
    a = T.parse("Z/2 + pi^s_3", atlas.voc)
    b = T.parse("Z/2 + Z/24", atlas.voc)
    assert compare_values(atlas, a, "", b, "", res) == "equal"
    c = T.parse("Z/2 + Z/12", atlas.voc)
    assert compare_values(atlas, a, "", c, "", res) == "different"


# ---- the l-adic completion (étale atlas) -----------------------------------------------------


@pytest.mark.parametrize(
    ("plain", "latex"),
    [
        ("Z_l", r"\mathbb{Z}_\ell"),
        ("(Z/12)^_l", r"(\mathbb{Z}/12)^\wedge_\ell"),
        (
            "(Z/12)^_l + (Z/2)^_l",
            r"(\mathbb{Z}/12)^\wedge_\ell\oplus(\mathbb{Z}/2)^\wedge_\ell",
        ),
        ("((Z/2)^2)^_l", r"((\mathbb{Z}/2)^{2})^\wedge_\ell"),
        ("Z_l/4", r"\mathbb{Z}_\ell/4"),
        ("(Z_l)^2", r"(\mathbb{Z}_\ell)^{2}"),
        ("(GW)^_l", r"(\GW)^\wedge_\ell"),
    ],
)
def test_completions_parse_and_render(
    plain: str, latex: str, atlas: Atlas
) -> None:
    t = T.parse(plain, atlas.voc)
    assert T.render_plain(t, atlas.voc) == plain
    assert T.render_latex(t, atlas.voc) == latex
    assert T.parse(plain.replace(" ", ""), atlas.voc) == t


def test_z_l_is_the_completion_of_z(atlas: Atlas) -> None:
    assert T.parse("Z_l", atlas.voc) == T.Compl(T.Int())
    assert T.parse("(Z)^_l", atlas.voc) == T.Compl(T.Int())


@pytest.mark.parametrize(
    ("a", "b"),
    [
        ("(K^MW_0)^_l", "(GW)^_l"),
        ("(GW + Z)^_l", "Z_l + (GW)^_l"),
        ("Z_l . Z", "Z_l + Z"),  # a free quotient splits
    ],
)
def test_completion_normal_form(a: str, b: str, atlas: Atlas) -> None:
    """Only what has a symbol or an extension: test_contracts compares every finitely generated group."""
    assert T.compare(nf(a, atlas), nf(b, atlas)) == "equal"


@pytest.mark.parametrize(
    ("a", "b", "how"),
    [
        ("(GW)^_l", "Z_l", "incomparable"),
        ("Z/2 . Z_l", "Z/2 + Z_l", "incomparable"),  # Z_l is not free
        ("(?)^_l", "Z_l", "open"),
    ],
)
def test_completion_not_equal(a: str, b: str, how: str, atlas: Atlas) -> None:
    assert T.compare(nf(a, atlas), nf(b, atlas)) == how


def test_completed_parts_are_concrete(atlas: Atlas) -> None:
    n = nf("Z_l + (Z/24)^_l", atlas)
    assert n.concrete and not n.zero and not n.integral
    assert n.lrank == 1 and n.ltorsion == (3, 8)
    assert nf("(Z/1)^_l", atlas).zero


@pytest.mark.parametrize(
    ("value", "completed"),
    [
        ("0", "0"),
        ("Z", "Z_l"),
        ("Z/12", "(Z/12)^_l"),
        ("Z/12 + Z/2", "(Z/12)^_l + (Z/2)^_l"),
        ("Z + (Z/2)^2", "Z_l + ((Z/2)^2)^_l"),
        ("(Z/12)^_l", "(Z/12)^_l"),
        ("?", "?"),
    ],
)
def test_complete_as_written_in_a_cell(
    value: str, completed: str, atlas: Atlas
) -> None:
    t = T.parse(value, atlas.voc)
    done = T.complete(t)
    assert T.render_plain(done, atlas.voc) == completed
    if completed != "?":
        assert T.normalize(done, atlas.voc) == T.normalize(
            T.Compl(t), atlas.voc
        )


def test_rationals(atlas: Atlas) -> None:
    """`Q` is a built-in atom (SPEC §13.20): a summand of its own, never integral."""
    voc = atlas.voc
    t = T.parse("Q + Q", voc)
    assert t == T.Sum((T.Rat(), T.Rat()))
    assert T.render_plain(t, voc) == "Q + Q"
    assert T.render_latex(T.Rat(), voc) == r"\mathbb{Q}"
    n = T.normalize(t, voc)
    assert n == T.NF(qrank=2)
    assert not n.integral and not n.zero
    assert T.normalize(T.parse("Q/2", voc), voc).zero  # Q ⊗ Z/2 = 0
    assert T.nf_plain(n) == "Q + Q"
    assert T.compare(n, T.normalize(T.parse("Z + Z", voc), voc)) == "different"
    assert T.rationalize(T.normalize(T.parse("Z + Z/24 + Z", voc), voc)) == n
    assert T.rationalize(T.normalize(T.parse("Z/24", voc), voc)) == T.NF()
    assert T.rationalize(T.normalize(T.parse("Z_2", voc), voc)) is None
    assert T.localize(n, 2) is None  # Q ⊗ Z_2 is not finitely generated


# ---- the display form (UX review 2026-12-06) -------------------------------------------------


@pytest.mark.parametrize(
    "text,shown",
    [
        # stem 33: equal summands merge
        ("(Z/2)^3 + (Z/2)^2", "(Z/2)^5"),
        ("(Z/2)^3 + Z/2", "(Z/2)^4"),
        # stem 23: summands sorted by prime, each from the largest exponent down
        (
            "Z/2 + Z/8 + Z/3 + Z/16 + Z/9 + Z/5 + Z/7 + Z/13",
            "Z/16 + Z/8 + Z/2 + Z/9 + Z/3 + Z/5 + Z/7 + Z/13",
        ),
        ("Z/2 + Z/4", "Z/4 + Z/2"),
        ("Z/4 + (Z/2)^2 + Z/2", "Z/4 + (Z/2)^3"),
        ("Z/2 + Z/3 + Z/2", "(Z/2)^2 + Z/3"),
        ("Z/3 + Z + Z_2", "Z + Z_2 + Z/3"),
        # a cyclic summand of composite order keeps the order as written
        ("Z/264 + Z/2", "Z/264 + Z/2"),
        ("Z/24", "Z/24"),
        ("0", "0"),
        ("Z/2 + 0", "Z/2"),
        ("pi^s_3 . ?", "pi^s_3 . ?"),
    ],
)
def test_tidy_merges_and_sorts_summands(
    atlas: Atlas, text: str, shown: str
) -> None:
    t = T.parse(text, atlas.voc)
    out = T.tidy(t)
    assert T.render_plain(out, atlas.voc) == shown
    # the same group
    assert T.compare(
        T.normalize(t, atlas.voc), T.normalize(out, atlas.voc)
    ) in (
        "equal",
        "open",
    )


@pytest.mark.parametrize(
    "text,cell",
    [
        # stem 23 (Konrad, 2026-12-07): the cell shows the invariant factors, as Toda and Ravenel write it
        (
            "Z/16 + Z/8 + Z/2 + Z/9 + Z/3 + Z/5 + Z/7 + Z/13",
            "Z/65520 + Z/24 + Z/2",
        ),
        ("Z/8 + Z/2 + Z/3", "Z/24 + Z/2"),
        ("Z + Z/4 + Z/2 + Z/3", "Z + Z/12 + Z/2"),
        ("(Z)^2 + Z/4 + Z/2 + Z/3 + Z/3", "(Z)^2 + Z/12 + Z/6"),
        # nothing shorter: the display form stays
        ("(Z/2)^5", None),
        ("Z/8 + Z/2", None),
        ("Z/8 + Z/3", None),
        ("(Z/2)^4 + Z/3", None),
        ("Z/264 + Z/2", None),
        ("Z/24", None),
        ("0", None),
        # not a sum of cyclic groups
        ("Z/8 + Z/2 + Z/3 + Z_2", None),
        ("Z/8 + Z/2 + Z/3 + pi^s_3", None),
    ],
)
def test_invariant_factors_for_a_long_value(
    atlas: Atlas, text: str, cell: str | None
) -> None:
    t = T.parse(text, atlas.voc)
    out = T.invariant_factors(t)
    assert (None if out is None else T.render_plain(out, atlas.voc)) == cell
    if out is not None:
        # the same group
        assert (
            T.compare(T.normalize(t, atlas.voc), T.normalize(out, atlas.voc))
            == "equal"
        )


def test_tidy_resolves_a_bare_cell_symbol(atlas: Atlas) -> None:
    """Motivic stable over C, weight 0: pi^s_3 is shown as the classical stem Z/24 (UX review)."""
    table = atlas.resolve(atlas.base_candidates())
    res = cell_resolver(atlas, table, "C")
    assert (
        T.render_plain(T.tidy(T.parse("pi^s_3", atlas.voc), res), atlas.voc)
        == "Z/24"
    )
    # an extension with an unknown part is not looked into
    t = T.parse("pi^s_3 . ?", atlas.voc)
    assert T.tidy(t, res) == t
    # nor a symbol that is one summand of several (in the C2 atlases it marks the fixed-point summand)
    t = T.parse("Z/2 + pi^s_3", atlas.voc)
    assert T.tidy(t, res) == t


@pytest.mark.parametrize(
    ("value", "shown"),
    [
        ("K^M_2/2 + K^M_1/2", "0"),
        ("K^M_2/24 + Z/2", "Z/2"),
        ("(H^{5,6}/24 + K^M_8/2) . ?", "H^{5,6}/24 . ?"),
        ("Z/2 . K^M_1/12", "Z/2"),
        ("K^M_2 + K^M_0/2", "K^M_2 + K^M_0/2"),  # not a quotient; n = 0
    ],
)
def test_quotients_of_divisible_groups_are_dropped(
    value: str, shown: str, atlas: Atlas
) -> None:
    A = atlas
    t = A.plain_term(value)
    assert t is not None
    got = T.drop_quotients(t, lambda s, n: A.zero_mod(s, n, "C"))
    assert T.render_plain(got, A.voc) == T.render_plain(
        T.parse(shown, A.voc), A.voc
    )
    # over the reals nothing is dropped
    assert T.drop_quotients(t, lambda s, n: A.zero_mod(s, n, "R")) == t


def test_a_normal_form_is_remembered_only_without_a_resolver(
    atlas: Atlas,
) -> None:
    """`normalize` works a term out once per vocabulary; what a symbol stands for at one cell must not get in."""
    voc = T.Vocabulary(atlas.voc.symbols, atlas.voc.normalize_rules)
    t = T.parse("pi^s_3", voc)
    plain = T.normalize(t, voc)
    assert not plain.concrete and voc.forms[t] == plain
    with_value = T.normalize(t, voc, lambda _s: T.parse("Z/24", voc))
    assert with_value == T.NF(torsion=(3, 8))
    assert T.normalize(t, voc) is plain
