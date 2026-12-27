"""The notes that say why the 2-primary summands from stem 30 on are there (SPEC §13.52): every number in them against the groups of the
atlas, every element against the table of generators, every image in tmf against the groups of tmf."""

from __future__ import annotations

import re
from collections import Counter
from typing import Any

import pytest
from conftest import real_plain

GROUP = re.compile(r"\(?\\mathbb\{Z\}/(\d+)\)?(?:\^(\d+))?")
HEAD = re.compile(r"Stem (\d+), \$([^$]+)\$[:,]")
EMPTY = re.compile(r"In (?:the )?stems? (\d+)(?: and (\d+))? nothing is left")
NAMED = re.compile(r"\$([^$]+)\$ \((\d+)\)")
OF_J_OR_MU = re.compile(r"\\(?:rho|mu|zeta)_")
# the notes that go through the stems one by one, and those that follow one reason
BY_STEM = "two_primary_outside_j_"
BY_REASON = ("two_primary_theta_5_brackets", "two_primary_seen_by_tmf_65_to_90")


def orders(s: str, one: re.Pattern[str]) -> Counter[int]:
    out: Counter[int] = Counter()
    for n, e in one.findall(s):
        out[int(n)] += int(e or 1)
    return out


@pytest.fixture(scope="module")
def data() -> dict[str, Any]:
    return real_plain()


@pytest.fixture(scope="module")
def notes(data: dict[str, Any]) -> dict[str, dict[str, Any]]:
    return {n["id"]: n for n in data["notes"]}


@pytest.fixture(scope="module")
def ours(data: dict[str, Any]) -> dict[int, dict[str, int]]:
    """Stem -> the generators of 2-power order outside the image of J and the mu family, with their orders."""
    out: dict[int, dict[str, int]] = {}
    for t in data["element_tables"]:
        if t["id"] in {"stable_elements_30_to_60", "stable_elements_62_to_92"}:
            for e in t["elements"]:
                here = out.setdefault(e["source"]["k"], {})
                if e["order"] % 2 == 0 and not OF_J_OR_MU.search(e["name"]):
                    here[e["name"]] = e["order"]
    return out


@pytest.fixture(scope="module")
def groups(data: dict[str, Any]) -> dict[int, Counter[int]]:
    """Stem -> the 2-primary cyclic summands of the atlas's integral group."""
    out = {}
    for t in [*data["tables"], *data["entries"]]:
        if (
            t["atlas"] != "classical_stable"
            or (t.get("base") or {}).get("id") != "integral"
            or t.get("localization")
        ):
            continue
        for c in t.get("cells") or [t]:
            k = (c.get("source") or {}).get("k")
            v = (c.get("value") or {}).get("plain") or ""
            if isinstance(k, int) and "Z/" in v:
                found = orders(v, re.compile(r"Z/(\d+)\)?(?:\^(\d+))?"))
                two: Counter[int] = Counter()
                for n, m in found.items():
                    if n % 2 == 0:
                        two[n & -n] += m
                out[k] = two
    return out


@pytest.fixture(scope="module")
def tmf(data: dict[str, Any]) -> dict[int, Counter[int]]:
    (t,) = (t for t in data["tables"] if t["id"] == "tmf_two_primary")
    return {
        c["source"]["k"]: orders(
            c["value"]["plain"], re.compile(r"Z/(\d+)\)?(?:\^(\d+))?")
        )
        for c in t["cells"]
    }


def parts(note: dict[str, Any]) -> dict[int, tuple[str, str]]:
    """Stem -> (the group the note gives, the text on this stem)."""
    text = note["text"]
    heads = list(HEAD.finditer(text))
    ends = [m.start() for m in heads[1:]] + [len(text)]
    return {
        int(m[1]): (m[2], text[m.end() : end])
        for m, end in zip(heads, ends, strict=True)
    }


def about(note: dict[str, Any]) -> list[int]:
    return [a["source"]["k"] for a in note["about"]]


def series(notes: dict[str, dict[str, Any]]) -> list[dict[str, Any]]:
    return [
        n
        for i, n in notes.items()
        if i.startswith(BY_STEM) and min(about(n)) >= 30
    ]


def test_the_stems_30_to_92_are_complete(
    notes: dict[str, dict[str, Any]],
    ours: dict[int, dict[str, int]],
    groups: dict[int, Counter[int]],
) -> None:
    """Each stem stands in one note; its group is what the atlas has without the image of J and the mu family; each generator is named."""
    stems = []
    for n in series(notes):
        here = parts(n)
        empty = [int(k) for m in EMPTY.findall(n["text"]) for k in m if k]
        assert sorted([*here, *empty]) == about(n), n["id"]
        stems += about(n)
        for k in empty:
            assert not ours.get(k), k
        for k, (group, text) in here.items():
            want = Counter(ours[k].values())
            assert orders(group, GROUP) == want, k
            assert want <= groups[k], k
            for name in ours[k]:
                assert name in text, (k, name)
    # the table of generators leaves the stems 85 and 86 out
    assert sorted(stems) == [k for k in range(30, 93) if k not in {85, 86}]
    assert not {85, 86} & set(ours)


def test_no_other_group_is_named(
    notes: dict[str, dict[str, Any]],
    groups: dict[int, Counter[int]],
    tmf: dict[int, Counter[int]],
) -> None:
    """A cyclic group in the text on a stem is a summand of the atlas's group there; so is one in a title."""
    for n in series(notes):
        for k, (_, text) in parts(n).items():
            for order in orders(text, GROUP):
                assert order in groups[k], (k, order)
        for order, k in re.findall(
            r"\\mathbb\{Z\}/(\d+)\$.* in stem (\d+)", n["title"]
        ):
            assert int(order) in groups[int(k)], n["id"]
        for order, k in re.findall(
            r"\\mathbb\{Z\}/(\d+)\$ of stem (\d+)", n["text"]
        ):
            assert int(order) in groups[int(k)], n["id"]
    assert tmf[51][8] == 1


def test_what_tmf_sees(
    notes: dict[str, dict[str, Any]],
    ours: dict[int, dict[str, int]],
    tmf: dict[int, Counter[int]],
) -> None:
    """An image that is not zero needs torsion there, an image of order 4 a summand of that order. The stems are those of the theorem."""
    seen = set()
    for n in series(notes):
        for k, (_, text) in parts(n).items():
            if re.search(r"\\mathrm\{tmf\}\$ is not zero", text):
                seen.add(k)
                assert tmf[k], k
            for q in re.findall(
                r"image in \$\\mathrm\{tmf\}\$ has order (\d+), so", text
            ):
                seen.add(k)
                assert int(q) in tmf[k], k
                assert int(q) in ours[k].values(), k
    # stem 32 and 54 say it in other words
    assert "$\\mathrm{tmf}$" in parts(notes[f"{BY_STEM}30_to_32"])[32][1]
    assert (
        "generates $\\mathbb{Z}/4$" in parts(notes[f"{BY_STEM}54_to_57"])[54][1]
    )
    assert 4 in tmf[54]
    # Bruner and Rognes, Table 9.4: the degrees from 30 to 92 in which the torsion has a lift, without 85, where we have no
    # generators
    assert seen | {32, 54} == {
        *(32, 33, 34, 35, 39, 40, 41, 42, 45, 46, 52, 53, 54, 57, 59, 60),
        *(65, 66, 68, 70, 80, 90),
    }
    assert 8 in tmf[20]
    assert not tmf[44]
    assert 2 in tmf[80]
    # what the note on the element of order 8 in stem 71 says about tmf
    assert not tmf[71]


@pytest.mark.parametrize("note", BY_REASON)
def test_named_elements(
    note: str,
    notes: dict[str, dict[str, Any]],
    ours: dict[int, dict[str, int]],
    tmf: dict[int, Counter[int]],
) -> None:
    n = notes[note]
    named = [(x, int(k)) for x, k in NAMED.findall(n["text"])]
    assert sorted({k for _, k in named}) == about(n)
    for x, k in named:
        assert x in ours[k], (k, x)
    if note == "two_primary_theta_5_brackets":
        assert {(x, k) for x, k in named if ours[k][x] != 2} == {
            ("\\eta_6", 64),
            ("\\{h_6c_0\\}", 71),
        }
        assert ours[64]["\\eta_6"] == ours[71]["\\{h_6c_0\\}"] == 4
        assert ours[32]["\\eta_5"] == 2
    else:
        assert all(ours[k][x] == 2 and 2 in tmf[k] for x, k in named)


def test_stem_and_filtration(notes: dict[str, dict[str, Any]]) -> None:
    """The brackets and products of the stems 81 to 92 (and those of 45 and 62 to 80 that were added with them) lie in the stem where they stand; no product has more
    filtration than its class."""
    # the elements in it, with their stem and filtration, and the class
    known = {
        "2": (0, 1),
        "eta": (1, 1),
        "nu": (3, 1),
        "sigma": (7, 1),
        "sigma^2": (14, 2),
        "16rho_15": (15, 8),
        "kappa": (14, 4),
        "nu_4": (18, 2),
        "sigmabar": (19, 3),
        "kappabar": (20, 4),
        "rho_23": (23, 9),
        "mu_25": (25, 13),
        "theta_4": (30, 2),
        "T": (36, 6),
        "h5c1": (50, 4),
        "C": (50, 6),
        "kappabar_2": (44, 4),
        "theta_4.5": (45, 3),
        "w": (45, 9),
        "theta_5": (62, 2),
        "h5n": (62, 6),
        "R": (62, 10),
        "h1H1": (63, 6),
        "h2A'": (64, 7),
        "q1": (64, 10),
        "h2D3": (64, 5),
        "Ph5j": (65, 12),
        "r1": (66, 6),
        "C11": (67, 11),
        "h3A'": (68, 7),
        "h4A": (76, 7),
        "h4Q2": (72, 8),
        "h1h4D3": (77, 6),
        "m1": (77, 7),
        "x78_9": (78, 9),
        "D2n": (79, 13),
        "eta_Ph6c0": (80, 9),
        "x79_11": (79, 11),
        "Dj1": (83, 11),
        "gB23": (85, 14),
        "eta_P2h6c0": (88, 13),
        "zeta_27": (27, 13),
        "X2": (63, 7),
        "eta_6": (64, 2),
        "Q3": (67, 5),
        "h0Q3": (67, 6),
        "h6d0": (77, 5),
        "h0^6h4h6": (78, 8),
        "h1h4h6": (79, 3),
        "h2x76_6": (79, 7),
        "x80,12": (80, 12),
        "P2h1h6": (80, 10),
        "h2h4h6": (81, 3),
        "h6g": (83, 5),
        "x87,7": (87, 7),
        "P3h1h6": (88, 14),
    }
    # stem, filtration of the class, factors
    products = [
        (71, 7, "sigma h2D3"),
        (71, 12, "sigma q1"),
        (81, 5, "eta eta h1h4h6"),
        (81, 7, "sigma sigma Q3"),
        (81, 12, "nu h0^6h4h6"),
        (81, 13, "eta x80,12"),
        (82, 6, "kappabar theta_5"),
        (82, 8, "nu h2x76_6"),
        (82, 12, "eta eta P2h1h6"),
        (83, 7, "nu nu h6d0"),
        (83, 10, "kappabar h1H1"),
        (83, 11, "kappabar X2"),
        (83, 13, "nu x80,12"),
        (84, 4, "nu h2h4h6"),
        (84, 6, "kappabar eta_6"),
        (87, 6, "eta sigma h1h4h6"),
        (87, 9, "kappabar Q3"),
        (87, 12, "rho_23 eta_6"),
        (87, 13, "sigma x80,12"),
        (88, 8, "kappabar_2 kappabar_2"),
        (88, 8, "eta x87,7"),
        (89, 7, "nu nu h6g"),
        (90, 12, "theta_4.5 theta_4.5"),
        (90, 16, "eta eta P3h1h6"),
        (90, 18, "w w"),
        (92, 6, "theta_4 theta_5"),
    ]
    # stem, entries; each entry after the second adds one to the stem
    brackets = [
        (45, "theta_4 2 kappa"),
        (63, "eta nu sigma C"),
        (64, "eta 2 R"),
        (64, "2 eta nu sigma h5c1"),
        (67, "nu eta R"),
        (74, "2 eta h4Q2"),
        (76, "2 eta nu sigma h5n"),
        (77, "eta nu sigma h2A'"),
        (77, "sigma nu r1"),
        (78, "16rho_15 2 theta_5"),
        (79, "nu sigma h3A'"),
        (79, "sigma nu eta 2 Ph5j"),
        (80, "eta nu sigma C11"),
        (81, "nu eta h4A"),
        (82, "2 eta eta_Ph6c0"),
        (82, "eta nu m1"),
        (82, "sigmabar 2 theta_5"),
        (83, "eta_6,kappa eta nu"),
        (84, "nu,nu_4 2 theta_5"),
        (84, "nu eta h2x76_6"),
        (84, "nu eta D2n"),
        (87, "h0Q3 nu_4 eta"),
        (87, "theta_4 kappabar T"),
        (88, "mu_25 2 theta_5"),
        (88, "eta nu Dj1"),
        (90, "2 theta_5 zeta_27"),
        (90, "2 eta eta_P2h6c0"),
        (91, "2 eta nu gB23"),
        (92, "2 sigma^2 h1h4D3"),
        (92, "sigma nu eta 2 x78_9"),
        (92, "sigma nu eta x79_11"),
        (92, "theta_4 2 theta_4 theta_4"),
    ]
    for stem, filtration, word in products:
        xs = [known[x] for x in word.split()]
        assert sum(k for k, _ in xs) == stem, word
        assert sum(f for _, f in xs) <= filtration, word
    for stem, word in brackets:
        entries = word.split()
        xs = [known[x] for e in entries for x in e.split(",")]
        assert sum(k for k, _ in xs) + len(entries) - 2 == stem, word
    covered = {k for n in series(notes) for k in about(n)}
    assert {k for k, *_ in products} | {k for k, _ in brackets} <= covered
