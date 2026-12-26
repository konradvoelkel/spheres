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


def test_the_stems_30_to_80_are_complete(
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
    assert sorted(stems) == list(range(30, 81))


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
    # Bruner and Rognes, Table 9.4: the degrees from 30 to 80 in which the torsion has a lift
    assert seen | {32, 54} == {
        *(32, 33, 34, 35, 39, 40, 41, 42, 45, 46, 52, 53, 54, 57, 59, 60),
        *(65, 66, 68, 70, 80),
    }
    assert 8 in tmf[20]
    assert not tmf[44]
    assert 2 in tmf[80]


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
