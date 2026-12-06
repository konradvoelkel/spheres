"""Families whose bounds are templates in their parameters (SPEC §2.3.1)."""

from __future__ import annotations

from typing import Any

from atlas.model import Atlas
from conftest import CHECKED, ValidateCodes, minimal


def image_of_j(**value: Any) -> dict[str, Any]:
    v = {
        "latex": "?",
        "plain": "?",
        "bounds": {
            "contains": ["\\mathbb{Z}/@{adams_m(4*s - 1)}"],
            "note": "the image of $J$, of order @{adams_m(4*s - 1)}",
        },
    }
    v.update(value)
    return {
        "id": "im_j",
        "atlas": "cls",
        "title": "Image of J",
        "params": ["s"],
        "where": "s >= 1",
        "source": {"k": "4*s - 1"},
        "base": {"id": "integral"},
        "level": "sections",
        "status": "open_unknown",
        "value": v,
        "statement": "s",
        "techniques": [],
        "citations": [{"ref": "Ref1", "locator": "Thm 1.5"}],
        "verification": dict(CHECKED),
        "added": "2026-12-04",
    }


def test_bounds_are_filled_per_cell(validate_codes: ValidateCodes) -> None:
    d = minimal()
    d["atlases"][2]["display"]["k_max"] = 8
    d["families"].append(image_of_j())
    assert validate_codes(d) == []
    cs = Atlas(d).family_candidates(d["families"][-1])
    assert {c.source["k"]: c.bounds for c in cs} == {
        3: {
            "contains": ["\\mathbb{Z}/24"],
            "note": "the image of $J$, of order 24",
        },
        7: {
            "contains": ["\\mathbb{Z}/240"],
            "note": "the image of $J$, of order 240",
        },
    }


def test_a_bad_template_in_bounds_is_an_expression_error(
    validate_codes: ValidateCodes,
) -> None:
    d = minimal()
    d["families"].append(
        image_of_j(bounds={"surjects_onto": ["\\mathbb{Z}/@{x + 1}"]})
    )
    assert "E050" in validate_codes(d)


def test_a_function_outside_its_domain_fails_the_expansion(
    validate_codes: ValidateCodes,
) -> None:
    d = minimal()
    d["families"].append(
        image_of_j(bounds={"contains": ["\\mathbb{Z}/@{adams_m(4*s)}"]})
    )
    assert "E050" in validate_codes(d)


def test_bundle_carries_the_bounds() -> None:
    from build_browser_data import build

    d = minimal()
    d["families"].append(image_of_j())
    b = build(d, None)
    (cls,) = [a for a in b["atlases"] if a["id"] == "cls"]
    (cell,) = [
        c for pg in cls["pages"] for c in pg["cells"] if c["source"] == {"k": 3}
    ]
    assert cell["cands"][0]["bounds"]["contains"] == ["\\mathbb{Z}/24"]


def test_the_image_of_j_is_a_cyclic_summand_of_every_known_stem() -> None:
    """Konrad, 2026-12-06 ("why 8?"): the family `adams_image_of_j_summand` names the image of J in every stem
    4s - 1 from 15 to 87. Where a table gives the whole integral group, each prime-power part of m(2s) is one of its
    elementary divisors, i.e. Z/m(2s) is a cyclic direct summand, as Adams and Quillen say."""
    from atlas import terms as T
    from atlas.coefficients import fg_form
    from atlas.expr import adams_m
    from conftest import ATLAS
    from ruamel.yaml import YAML

    d = YAML(typ="safe").load(ATLAS.read_text("utf-8"))
    fam = next(
        f for f in d["families"] if f["id"] == "adams_image_of_j_summand"
    )
    stems = [c.source["k"] for c in Atlas(d).family_candidates(fam)]
    assert stems == list(range(15, 88, 4))
    voc = T.Vocabulary({})
    known: dict[int, list[int]] = {}
    for t in d["tables"]:
        if t["atlas"] != "classical_stable" or t["base"]["id"] != "integral":
            continue
        for c in t["cells"]:
            v = c["value"]
            if v.get("latex", "?") == "?":
                continue
            g = fg_form(T.normalize(T.parse(v["plain"], voc), voc))
            if g is not None and g[0] == 0:
                known[c["source"]["k"]] = g[1]
    checked = 0
    for k in stems:
        if k not in known:
            continue
        m, parts, q = adams_m(k), [], 2
        while m > 1:
            if m % q == 0:
                e = 1
                while m % q == 0:
                    m //= q
                    e *= q
                parts.append(e)
            q += 1
        for e in parts:
            assert e in known[k], (k, e, known[k])
        checked += 1
    assert checked >= 15  # every stem 15..83 but 71 (and 87, open)


def test_a_bound_does_not_hide_a_value_carried_by_an_isomorphism() -> None:
    """Konrad, 2026-12-06: pi_25(S^2) showed "?" (a family with the bound Z/15) beside pi_25(S^3) = Z/210, though
    the Hopf isomorphism carries the value across. A valueless candidate ranks after every candidate with a value
    (SPEC §2.4); the bound stays beside it."""
    from atlas.kinds import cell_key

    d = minimal()
    d["rules"].append(
        {
            "id": "hopf",
            "atlas": "cl",
            "title": "Hopf",
            "kind": "isomorphism",
            "where": "i >= 3",
            "between": [{"n": 2}, {"n": 3}],
            "base": {"id": "integral"},
            "status": "proved",
            "statement": "s",
            "techniques": [],
            "citations": [{"ref": "Ref1", "locator": "Ex 4.51"}],
            "verification": dict(CHECKED),
            "added": "2026-12-06",
        }
    )
    fam = image_of_j()
    fam.update(
        {
            "id": "bound_s2",
            "atlas": "cl",
            "params": ["i"],
            "where": "i == 3",
            "target": {"n": 2},
            "source": {"i": "i"},
            "group_kind": "abelian",
            "regime": "unstable",
        }
    )
    fam["value"]["bounds"] = {"contains": ["\\mathbb{Z}/2"]}
    d["families"].append(fam)
    A = Atlas(d)
    slot = A.resolve(A.candidates())[
        ("cl", cell_key({"n": 2}, {"i": 3}), "sections")
    ]
    pick = slot["cands"][slot["pick"]["integral"]]
    assert (pick.origin, pick.origin_id) == (
        "rule_iso",
        "hopf",
    ) and pick.plain != "?"
    assert any(
        c.origin_id == "bound_s2" for c in slot["cands"]
    )  # shown beside it, not dropped
