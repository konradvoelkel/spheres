"""The derivations as data that Lean checks (scripts/derivation_certificates.py, SPEC §8.5)."""

from __future__ import annotations

import os
import re
import shutil
import subprocess
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from pathlib import Path

import derivation_certificates as D
import pytest
from atlas import domain
from atlas import terms as T
from atlas.candidates import valueless
from atlas.engine import Engine
from atlas.kinds import INFTY
from conftest import minimal, real_atlas

LEAN = D.ROOT / "lean"
BUILT = LEAN / ".lake/build/lib/lean/AtlasOfSpheres.olean"


@pytest.fixture(scope="module")
def engine() -> Engine:
    return real_atlas()


@pytest.fixture(scope="module")
def cert(engine: Engine) -> D.Certificate:
    return D.certificate(engine)


def test_the_file_is_what_the_engine_derived(cert: D.Certificate) -> None:
    assert D.OUT.read_text(encoding="utf-8") == D.render(cert), (
        "run scripts/derivation_certificates.py --write"
    )


def test_every_value_carried_by_the_rule_is_in_the_certificate(
    engine: Engine, cert: D.Certificate
) -> None:
    carried = [
        (c.target["n"], c.source["i"], c.plain)
        for c in engine.base_candidates()
        if c.origin_id == D.RULE and c.plain != "?"
    ]
    voc = engine.voc
    written = [
        (
            s.conclusion.n,
            s.conclusion.i,
            T.render_plain(s.conclusion.value, voc),
        )
        for s in cert.steps
    ]
    assert carried and len(written) == len(carried)
    assert {(n, i) for n, i, _ in written} == {(n, i) for n, i, _ in carried}


def leads(c: D.Certificate, s: D.Step) -> bool:
    """`IsoRule.leads` of the Lean file, written out a second time."""
    if s.premise >= len(c.cited):
        return False
    a, b = c.cited[s.premise].claim, s.conclusion
    return (
        {a.n, b.n} == {c.first, c.second}
        and a.i == b.i >= c.least
        and a.value == b.value
    )


def test_every_step_follows(cert: D.Certificate) -> None:
    assert (cert.first, cert.second, cert.least) == (2, 3, 3)
    assert all(leads(cert, s) for s in cert.steps)
    assert {s.premise for s in cert.steps} == set(range(len(cert.cited)))


def test_values_nest_as_the_statements_do() -> None:
    voc = domain.build(minimal()).voc
    for plain, want in (
        ("0", ".zero"),
        ("Z", ".int"),
        ("Z/12 + Z/2", ".sum (.mod 12) (.mod 2)"),
        ("Z/84 + (Z/2)^2", ".sum (.mod 84) (.sum (.mod 2) (.mod 2))"),
        ("(Z/6)^2 + Z/2", ".sum (.sum (.mod 6) (.mod 6)) (.mod 2)"),
    ):
        assert D.lean_value(T.parse(plain, voc)) == want
    for plain in ("Q", "Z/2 . Z", "?"):
        with pytest.raises(ValueError, match="not a finitely generated"):
            D.lean_value(T.parse(plain, voc))


def test_only_a_half_line_is_a_region() -> None:
    assert D.least("i >= 3") == 3
    for where in ("i >= 3 and i != 7", "i <= 5", "i < 0"):
        with pytest.raises(ValueError, match="not of the form"):
            D.least(where)


def test_every_proved_classical_item_has_its_lemmas(engine: Engine) -> None:
    proved = set((D.ROOT / "lean/proved.txt").read_text("utf-8").split())
    assert set(D.BATCH) == {
        c.origin_id
        for c in engine.base_candidates()
        if c.atlas == "classical_unstable"
        and c.origin in ("family", "rule_vanishing")
        and c.origin_id in proved
        and not valueless(c)
        # a localized value (over ℚ, say) is not a `Value`
        and not c.localization
    }


def test_a_lemma_for_every_value_of_the_batch(engine: Engine) -> None:
    proved = set((D.ROOT / "lean/proved.txt").read_text("utf-8").split())
    assert set(D.BATCH) <= proved, (
        "a lemma on an unproved statement has `sorry`"
    )
    found = D.values(engine)
    assert D.VALUES.read_text(encoding="utf-8") == D.render_values(found), (
        "run scripts/derivation_certificates.py --write"
    )
    carried = {
        (c.target["n"], c.source["i"])
        for c in engine.base_candidates()
        if c.origin_id in D.BATCH
    }
    # π_0 is not a group
    assert {(f.claim.n, f.claim.i) for f in found} == {
        at for at in carried if at[1]
    }


@pytest.mark.skipif(
    os.environ.get("LEAN") != "1"
    or not BUILT.exists()
    or not shutil.which("lake"),
    reason="needs the built Lean library; runs with LEAN=1",
)
def test_lean_refuses_wrong_values(engine: Engine, tmp_path: Path) -> None:
    """A wrong group, and a right-looking lemma for a cell outside the region of the rule."""
    found = D.values(engine)
    first = next(f for f in found if f.item == "serre_stem_1")
    zero = next(f for f in found if f.item == "classical_vanishing")
    other = replace(first, claim=replace(first.claim, value=FOUR))
    outside = D.Cited(
        D.Claim(3, 3, T.Zero()),
        zero.item,
        "⟨inferInstance, by at_numbers classical_vanishing 3 3⟩",
    )
    # for each of the other items, one value with another group
    spoiled = [
        (other, f"n{first.claim.n}_i{first.claim.i}"),
        (outside, "n3_i3"),
    ]
    for item, wrong in (
        ("classical_degree", T.Zero()),
        ("pi_i_s1_vanishing", FOUR),
        ("serre_stem_2", FOUR),
    ):
        x = next(f for f in found if f.item == item)
        bad = replace(x, claim=replace(x.claim, value=wrong))
        spoiled.append((bad, f"n{x.claim.n}_i{x.claim.i}"))
    texts = [D.render_values((zero, bad)) for bad, _ in spoiled]
    files = [tmp_path / f"v{k}.lean" for k in range(len(texts))]
    with ThreadPoolExecutor(2) as pool:
        results = list(pool.map(run_lean, texts, files))
    for text, (code, out), (_, at) in zip(texts, results, spoiled, strict=True):
        assert code != 0 and places(text, out) == {at}, out


# ---- the vanishing sheaves -------------------------------------------------------------------------


@pytest.fixture(scope="module")
def sheaves(engine: Engine) -> tuple[D.Vanishing, ...]:
    return D.vanishing(engine)


def test_the_vanishing_sheaves_are_what_the_atlas_shows(
    engine: Engine, sheaves: tuple[D.Vanishing, ...]
) -> None:
    assert D.SHEAVES.read_text(encoding="utf-8") == D.render_vanishing(
        sheaves
    ), "run scripts/derivation_certificates.py --write"
    proved = set((D.ROOT / "lean/proved.txt").read_text("utf-8").split())
    assert set(D.SHEAF_BATCH) == {
        c.origin_id
        for c in engine.base_candidates()
        if c.atlas == "motivic_unstable"
        and c.origin == "family"
        and c.origin_id in proved
        and c.plain == "0"
        and c.level == "sheaf"
    }
    # every claim is a cell of the atlas at which every value is 0
    at: dict[tuple[int, int, int, int], set[str]] = {}
    for c in engine.candidates():
        if c.atlas == "motivic_unstable" and c.level == "sheaf":
            a, b = c.source["a"], c.source["b"]
            key = (c.target["p"], c.target["q"], a - b, b)
            at.setdefault(key, set()).add(c.plain)
    for x in sheaves:
        assert at[x.p, x.q, x.d, x.b] == {"0"}, x


@pytest.mark.skipif(
    os.environ.get("LEAN") != "1"
    or not BUILT.exists()
    or not shutil.which("lake"),
    reason="needs the built Lean library; runs with LEAN=1",
)
def test_lean_refuses_wrong_vanishing_claims(
    sheaves: tuple[D.Vanishing, ...], tmp_path: Path
) -> None:
    """A proof for one cell under the claim of another, and a sheaf that does not vanish."""
    x = next(
        v
        for v in sheaves
        if v.item == "simplicial_sphere_contracted" and v.d == 3
    )
    wrong = [
        replace(x, d=x.d + 1),
        replace(x, b=x.b + 1),
        replace(x, p=x.p + 1),
        # π_{1,0}(S^{1,0}) is not 0
        D.Vanishing(
            1,
            0,
            1,
            0,
            "group",
            "simplicial_circle_contracted",
            "⟨by decide, fun k _ _ ↦ by at_numbers simplicial_circle_contracted k 0⟩",
        ),
    ]
    texts = [D.render_vanishing((w,)) for w in wrong]
    files = [tmp_path / f"s{k}.lean" for k in range(len(texts))]
    with ThreadPoolExecutor(2) as pool:
        results = list(pool.map(run_lean, texts, files))
    for w, text, (code, out) in zip(wrong, texts, results, strict=True):
        name = f"s{w.p}_{w.q}_d{w.d}_b{w.b}"
        assert code != 0 and places(text, out) == {name}, out


# ---- single cells over C_2 and of other groups --------------------------------------------------


@pytest.mark.parametrize("family", D.FAMILIES, ids=lambda f: f.namespace)
def test_single_cells_are_what_the_engine_derived(
    engine: Engine, family: D.Family
) -> None:
    found = D.lemmas(engine, family)
    assert family.path.read_text(encoding="utf-8") == D.render_family(
        family, found
    ), "run scripts/derivation_certificates.py --write"
    proved = set((D.ROOT / "lean/proved.txt").read_text("utf-8").split())
    assert set(family.items) <= proved
    assert {x.item for x in found} == set(family.items)
    # one lemma for every cell of these items
    cells = {
        (c.atlas, *c.target.values(), *c.source.values())
        for c in engine.base_candidates()
        if c.origin_id in family.items
        and not valueless(c)
        # the stable groups SU(∞), Sp(∞) have no statement
        and c.target.get("n") != INFTY
    }
    assert len(found) == len(cells)
    assert not [x for x in found if str(INFTY) in x.claim]


@pytest.mark.parametrize("family", D.FAMILIES, ids=lambda f: f.namespace)
@pytest.mark.skipif(
    os.environ.get("LEAN") != "1"
    or not BUILT.exists()
    or not shutil.which("lake"),
    reason="needs the built Lean library; runs with LEAN=1",
)
def test_lean_refuses_a_proof_under_another_claim(
    engine: Engine, family: D.Family, tmp_path: Path
) -> None:
    """For each item, the claim of one of its cells with the proof of another."""
    found = D.lemmas(engine, family)
    wrong = []
    for item in family.items:
        of = [x for x in found if x.item == item]
        other = next((y for y in found if y.claim != of[0].claim), of[0])
        wrong.append(replace(of[0], claim=other.claim))
    text = D.render_family(family, tuple(wrong))
    code, out = run_lean(text, tmp_path / "w.lean")
    assert code != 0 and places(text, out) == {x.name for x in wrong}, out


# ---- Lean refuses a wrong certificate -----------------------------------------------------------

FOUR = T.Quot(T.Int(), 4)


def wrong_conclusion(c: D.Certificate) -> D.Certificate:
    """The first value of π_5(S²) becomes Z/4."""
    k = next(k for k, s in enumerate(c.steps) if s.conclusion.i == 5)
    s = c.steps[k]
    bad = replace(s, conclusion=replace(s.conclusion, value=FOUR))
    return replace(c, steps=(*c.steps[:k], bad, *c.steps[k + 1 :]))


def wrong_premise(c: D.Certificate) -> D.Certificate:
    """The last step names the first cited claim."""
    return replace(c, steps=(*c.steps[:-1], replace(c.steps[-1], premise=0)))


def wrong_citation(c: D.Certificate) -> D.Certificate:
    """The cited π_5(S³) and what follows from it both become Z/4: every step follows, but nobody states the premise."""
    k = next(k for k, x in enumerate(c.cited) if x.claim.i == 5)
    x = c.cited[k]
    cited = replace(x, claim=replace(x.claim, value=FOUR))
    return replace(
        c,
        cited=(*c.cited[:k], cited, *c.cited[k + 1 :]),
        steps=tuple(
            replace(s, conclusion=replace(s.conclusion, value=FOUR))
            if s.premise == k
            else s
            for s in c.steps
        ),
    )


def test_the_wrong_certificates_are_wrong_as_they_say(
    cert: D.Certificate,
) -> None:
    for spoil in (wrong_conclusion, wrong_premise):
        bad = spoil(cert)
        assert sum(not leads(bad, s) for s in bad.steps) == 1
    bad = wrong_citation(cert)
    assert bad != cert and all(leads(bad, s) for s in bad.steps)


def run_lean(text: str, at: Path) -> tuple[int, str]:
    at.write_text(text, encoding="utf-8")
    r = subprocess.run(
        ["lake", "env", "lean", str(at)],
        cwd=LEAN,
        capture_output=True,
        text=True,
        check=False,
    )
    return r.returncode, r.stdout + r.stderr


def places(text: str, out: str) -> set[str]:
    """The declarations in which Lean reports an error."""
    lines = text.splitlines()
    found = set()
    for m in re.finditer(r":(\d+):\d+: error", out):
        for line in reversed(lines[: int(m.group(1))]):
            d = re.match(r"(?:theorem|lemma|def) (\S+)", line)
            if d:
                found.add(d.group(1))
                break
    return found


@pytest.mark.skipif(
    os.environ.get("LEAN") != "1"
    or not BUILT.exists()
    or not shutil.which("lake"),
    reason="needs the built Lean library; runs with LEAN=1",
)
def test_lean_accepts_the_certificate_and_refuses_wrong_ones(
    cert: D.Certificate, tmp_path: Path
) -> None:
    axioms = "\n#print axioms AtlasOfSpheres.Derivation.HopfIsomorphism."
    right = D.render(cert) + axioms + "holds_of_cited" + axioms + "holds\n"
    spoils: list[tuple[Callable[[D.Certificate], D.Certificate], str]] = [
        (wrong_conclusion, "check_steps"),
        (wrong_premise, "check_steps"),
        (wrong_citation, "holds_cited"),
    ]
    texts = [right, *(D.render(spoil(cert)) for spoil, _ in spoils)]
    with ThreadPoolExecutor(2) as pool:
        (code, out), *refused = pool.map(
            run_lean,
            texts,
            [tmp_path / f"c{k}.lean" for k in range(len(texts))],
        )
    assert code == 0, out
    assert re.search(
        r"holds_of_cited' depends on axioms: \[propext(, Classical\.choice)?(, Quot\.sound)?\]",
        out,
    ), out
    assert re.search(r"\.holds' depends on axioms: \[[^\]]*sorryAx", out), out
    for text, (code, out), (_, where) in zip(
        texts[1:], refused, spoils, strict=True
    ):
        assert code != 0 and places(text, out) == {where}, out
