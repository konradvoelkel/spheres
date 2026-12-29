"""Property tests of the engine in `atlas.model` (SPEC §13.5, §13.11, §13.19, §13.29): which value a cell shows, which
bases an item holds on, and what one map or one base rule carries.

Each arrow is tested against its rule written out a second time, on generated cells: a few values with their
localizations in a table (`LOCALIZED`), not computed by the code under test. The tests use the public interface
(`Atlas(data).candidates()`, `Atlas.resolve`) wherever the behaviour can be seen there, and on plain data, so that they do
not depend on how the engine stores its records."""

from __future__ import annotations

import itertools
from types import SimpleNamespace
from typing import Any

import pytest
from atlas import terms as T
from atlas.candidates import Candidate, loc_rank, rank_on
from atlas.coefficients import loc_key
from atlas.kinds import cell_key
from atlas.model import Atlas, _gives_more
from conftest import CHECKED, minimal
from hypothesis import given, settings
from hypothesis import strategies as st

FAST = settings(max_examples=150, deadline=None)
MANY = settings(max_examples=400, deadline=None)

Loc = dict[str, Any] | None
AT2: Loc = {"kind": "completion", "at": 2}
ETA2: Loc = {"kind": "completion", "at": 2, "eta": True}
RAT: Loc = {"kind": "rationalization"}

FIELDS = ("perfect_field", "C")  # C is a special case of a perfect field
UNDER = {"perfect_field": ("perfect_field",), "C": ("C", "perfect_field")}

# ---- which value is shown ------------------------------------------------------------------


def candidate(i: int, **kw: Any) -> Candidate:
    d: dict[str, Any] = {
        "atlas": "cl",
        "target": {"n": 5},
        "source": {"i": 7},
        "level": "sections",
        "origin": "entry",
        "origin_id": f"c{i}",
        "via": None,
        "status": "proved",
        "verification": "unverified",
        "latex": "Z/2",
        "plain": "Z/2",
        "zero": False,
        "sheaf": None,
        "n": None,
        "group_kind": None,
        "bases": ["integral"],
    }
    return Candidate(**(d | kw))


@st.composite
def slots(draw: st.DrawFn) -> list[Candidate]:
    """Candidates of one cell on one base."""
    return [
        candidate(
            i,
            plain=draw(st.sampled_from(["Z/2", "Z", "?"])),
            origin=draw(
                st.sampled_from(["entry", "family", "rule_iso", "transport"])
            ),
            status=draw(st.sampled_from(["proved", "announced"])),
            localization=draw(st.sampled_from([None, AT2, ETA2])),
            specificity={"integral": draw(st.integers(0, 3))},
        )
        for i in range(draw(st.integers(2, 6)))
    ]


@MANY
@given(slots(), st.randoms(use_true_random=False))
def test_the_candidates_of_a_cell_come_best_first(
    cands: list[Candidate], rnd: Any
) -> None:
    """On one base the order of the list is the order of the pick, and neither depends on the order of the data."""
    ((_, slot),) = Atlas.resolve(list(cands)).items()
    ranks = [rank_on(c, "integral") for c in slot["cands"]]
    assert ranks == sorted(ranks)
    assert rank_on(slot["cands"][slot["pick"]["integral"]], "integral") == min(
        ranks
    )
    shuffled = list(cands)
    rnd.shuffle(shuffled)
    ((_, again),) = Atlas.resolve(shuffled).items()
    assert [c.origin_id for c in again["cands"]] == [
        c.origin_id for c in slot["cands"]
    ]
    assert again["pick"] == slot["pick"]


def test_saying_more_is_an_order() -> None:
    """A whole group says more than one of its localizations, and any other part more than the rational one; nothing
    says more than itself, and no two values say more than each other."""

    def gv(loc: Loc) -> dict[str, Any]:
        return {"cand": SimpleNamespace(localization=loc)}

    size = {None: 0, loc_key(AT2): 1, loc_key(RAT): 2}
    assert loc_key(None) is None or loc_key(None) not in (
        loc_key(AT2),
        loc_key(RAT),
    )
    size[loc_key(None)] = 0
    for a, b in itertools.product((None, AT2, RAT), repeat=2):
        assert _gives_more(gv(a), gv(b)) == (
            size[loc_key(a)] < size[loc_key(b)]
        )
        assert _gives_more(gv(a), None)


# ---- the bases an item holds on --------------------------------------------------------------

BASES = ("b0", "b1", "b2", "b3", "b4")
PROPS = ("p", "q")


@st.composite
def base_systems(draw: st.DrawFn) -> dict[str, Any]:
    """Five bases, each a special case of some before it, with properties; requirements met by some of the properties."""
    d: dict[str, Any] = minimal()
    d["vocabularies"]["bases"] = [
        {
            "id": b,
            "label": b,
            "symbol": b,
            "properties": draw(st.lists(st.sampled_from(PROPS), unique=True)),
            "specializes": draw(
                st.lists(st.sampled_from(BASES[:i]), unique=True, max_size=2)
            )
            if i
            else [],
        }
        for i, b in enumerate(BASES)
    ]
    d["vocabularies"]["requirements"] = [
        {"id": "needs_p", "label": "p", "satisfied_by": ["p"]},
        {"id": "needs_any", "label": "p or q", "satisfied_by": ["p", "q"]},
        {"id": "hko_eta_2", "label": "q", "satisfied_by": ["q"]},
    ]
    return d


@FAST
@given(
    base_systems(),
    st.sampled_from(BASES),
    st.lists(
        st.sampled_from(["needs_p", "needs_any", "not_in_the_list"]),
        unique=True,
    ),
)
def test_an_item_holds_on_the_special_cases_that_meet_its_hypotheses(
    d: dict[str, Any], own: str, requires: list[str]
) -> None:
    A = Atlas(d)
    of = {b["id"]: b for b in d["vocabularies"]["bases"]}

    def above(b: str) -> set[str]:
        return {b}.union(*(above(x) for x in of[b]["specializes"]))

    def meets(b: str) -> bool:
        has = of[b]["properties"]
        return all(
            {
                "needs_p": "p" in has,
                "needs_any": bool(has),
                "not_in_the_list": False,
            }[r]
            for r in requires
        )

    out = A.applicable_bases({"id": own, "requires": requires})
    # on its own base the hypotheses are part of what the item says
    assert set(out) == {
        b for b in BASES if own in above(b) and (b == own or meets(b))
    }
    for b, distance in out.items():
        assert (distance == 0) == (b == own)
        assert set(A.ancestors(b)) == above(b)
        # the completion at 2 and η is the plain one only on bases known to allow it, and only at a prime
        assert A.eta_is_plain(b, 2) == ("q" in of[b]["properties"])
        assert not A.eta_is_plain(b, "char")
        assert not A.eta_is_plain(b, 3)  # no such requirement here


# ---- one map ----------------------------------------------------------------------------------

X, Y = "mot", "mst"  # the cells below, joined by P¹-stabilization
CELLS: dict[str, tuple[dict[str, int], dict[str, int]]] = {
    X: ({"p": 5, "q": 2}, {"a": 6, "b": 2}),
    Y: ({}, {"s": 1, "w": 0}),
}
ONLY_X = "p == 5 and q == 2 and a == 6 and b == 2"

# value: its 2-completion, its rationalization and its completion at every ℓ, as the atlas writes them; None: not known
LOCALIZED: dict[str, tuple[str | None, str | None, str | None]] = {
    "Z": ("Z_2", "Q", "Z_l"),
    "Z/24": ("Z/8", "0", "(Z/24)^_l"),
    "Z/2": ("Z/2", "0", "(Z/2)^_l"),
    "0": ("0", "0", "0"),
    "an extension of X by Y": (None, None, None),
}
NO_GROUP = {
    "GW",
    "Z/2 . ?",
}  # a sheaf without evaluations, and a value with an unknown part
WITT = "W"  # a sheaf: Z/2 on C, by an evaluation nobody checked, and unknown on other fields


def localized(plain: str, frm: Loc, to: Loc) -> str | None:
    if loc_key(frm) == loc_key(to):
        return plain
    if frm or to not in (AT2, RAT):
        return None
    return LOCALIZED[plain][0 if to == AT2 else 1]


Item = dict[str, Any]


def items(
    plains: tuple[str, ...] = (*LOCALIZED, WITT),
    locs: tuple[Loc, ...] = (None, None, AT2, RAT),
) -> st.SearchStrategy[Item]:
    return st.fixed_dictionaries(
        {
            "plain": st.sampled_from(plains),
            "base": st.sampled_from(FIELDS),
            "level": st.sampled_from(["sections", "sections", "sheaf"]),
            "status": st.sampled_from(
                ["proved", "proved", "announced", "open_unknown"]
            ),
            "verification": st.sampled_from(["citation_checked", "unverified"]),
            "localization": st.sampled_from(locs),
        }
    )


def as_entry(eid: str, atlas: str, it: Item) -> dict[str, Any]:
    t, s = CELLS[atlas]
    # an open value is written "?", as everywhere in the data
    plain = "?" if it["status"] == "open_unknown" else it["plain"]
    e: dict[str, Any] = {
        "id": eid,
        "atlas": atlas,
        "title": eid,
        "source": s,
        "base": {"id": it["base"]},
        "level": it["level"],
        "group_kind": "abelian",
        "regime": "unstable" if t else "stable",
        "status": it["status"],
        "value": {"sheaf": plain}
        if plain in (WITT, "GW")
        else {"latex": plain, "plain": plain},
        "statement": "s",
        "techniques": [],
        "citations": [{"ref": "Ref1", "locator": "Thm 9"}],
        "verification": dict(CHECKED, level=it["verification"]),
        "added": "2026-12-27",
    }
    if t:
        e["target"] = t
    if it["localization"]:
        e["localization"] = dict(it["localization"])
    return e


def world(x: Item | None, y: Item | None) -> dict[str, Any]:
    d: dict[str, Any] = minimal()
    d["atlases"].append(
        {
            "id": Y,
            "label": "motivic stable",
            "kind": "motivic_stable",
            "path": Y,
            "bases": list(FIELDS),
            "display": {"m_min": -1, "m_max": 3, "w_min": -2, "w_max": 3},
        }
    )
    d["vocabularies"]["maps"].append(
        {
            "id": "sm",
            "label": "P1-stabilization",
            "kind": "stabilization",
            "from": X,
            "to": Y,
            "requires_property": None,
            "to_base": "same",
            "citations": [],
            "verification": {"level": "unverified"},
        }
    )
    for sheaf in d["vocabularies"]["sheaves"]:
        if sheaf["id"] == "W":
            sheaf["evaluations"] = [
                {
                    "base": "C",
                    "latex": "Z/2",
                    "plain": "Z/2",
                    "verification": {"level": "unverified"},
                }
            ]
    # nothing else in the atlas, and windows no wider than the cells: the engine runs hundreds of times
    d["rules"], d["map_rules"], d["families"], d["tables"] = [], [], [], []
    for atlas, display in (
        (0, {"p_max": 5, "q_max": 2, "m_max": 1, "t_max": 2}),
        (1, {"n_max": 3, "k_min": 0, "k_max": 1}),
        (2, {"k_min": 0, "k_max": 1}),
        (3, {"m_min": 1, "m_max": 1, "w_min": 0, "w_max": 0}),
    ):
        d["atlases"][atlas]["display"] = display
    d["entries"] = [
        as_entry(eid, a, it)
        for eid, a, it in (("at_x", X, x), ("at_y", Y, y))
        if it
    ]
    return d


Held = tuple[str, Loc, str, str]  # plain, localization, status, verification


def weakest(*levels: str) -> str:
    return "unverified" if "unverified" in levels else "citation_checked"


def group_on(it: Item | None, base: str) -> Held | None:
    """The group an item gives on a base: nothing that is open, and of a sheaf only an evaluation that is known."""
    if not it or it["base"] not in UNDER[base]:
        return None
    if it["status"] == "open_unknown":
        return None
    plain, checked = it["plain"], it["verification"]
    if plain in NO_GROUP:
        return None
    if plain == WITT:
        if base != "C":
            return None
        plain, checked = "Z/2", weakest(checked, "unverified")
    elif it["level"] == "sheaf" and plain != "0":
        return None
    return plain, it["localization"], it["status"], checked


def sheaf_on(it: Item | None, base: str) -> Held | None:
    if not it or it["level"] != "sheaf" or it["base"] not in UNDER[base]:
        return None
    if it["status"] == "open_unknown":
        return None
    return it["plain"], it["localization"], it["status"], it["verification"]


def more(a: Held, b: Held | None) -> bool:
    """A whole group more than a part, any part more than the rational one (SPEC §13.20)."""
    size = {loc_key(None): 0, loc_key(AT2): 1, loc_key(RAT): 2}
    return b is None or size[loc_key(a[1])] < size[loc_key(b[1])]


Arrived = tuple[str, str, str, str, Any, str, str]


def arrivals(d: dict[str, Any], *atlases: str) -> set[Arrived]:
    """What the engine carried into the cells above: atlas, level, base, value, localization, status, verification."""
    A = Atlas(d)
    out: set[Arrived] = set()
    for c in A.candidates():
        if c.origin != "transport" or c.atlas not in atlases:
            continue
        if c.key != cell_key(*CELLS[c.atlas]):
            continue
        assert c.zero == (c.plain == "0")
        # a group is never a sheaf; a sheaf carried as a sheaf still is one
        assert c.sheaf == (
            WITT if c.level == "sheaf" and c.plain == WITT else None
        )
        for b in c.bases:
            out.add(
                (
                    c.atlas,
                    c.level,
                    b,
                    c.plain,
                    loc_key(c.localization),
                    c.status,
                    c.verification,
                )
            )
    return out


maps = st.fixed_dictionaries(
    {
        "status": st.sampled_from(["proved"] * 7 + ["conjecture"]),
        "qualifier": st.sampled_from([*[None] * 7, "up to extensions"]),
        "base": st.sampled_from(FIELDS),
        "localization": st.sampled_from([None, None, AT2, RAT]),
        "level": st.sampled_from([None, "sheaf"]),
        "verification": st.sampled_from(["citation_checked", "unverified"]),
        "bases": st.sampled_from([None, None, ["C"], ["perfect_field"]]),
        "requires_property": st.sampled_from([None, None, "char_0"]),
    }
)


def map_exists_on(m: dict[str, Any], base: str) -> bool:
    return (m["bases"] is None or base in m["bases"]) and (
        m["requires_property"] is None or base == "C"
    )


def stands_there(
    it: Item | None, level: str, base: str, plain: str, loc: Loc
) -> bool:
    """The same value for the same bases is not entered twice: an item over C holds on C alone, one over every field on
    both bases, which a value carried base by base does not equal."""
    return (
        it is not None
        and base == it["base"] == "C"
        and it["status"] != "open_unknown"
        and (it["level"], it["plain"], it["localization"])
        == (level, plain, loc)
    )


def along(
    x: Item | None, y: Item | None, m: dict[str, Any], base: str
) -> list[tuple[str, str, Held, str | None, Loc]]:
    """(to, level, the value before, its text and localization on arrival) for a map with the property `m` on a base."""
    gx, gy = group_on(x, base), group_on(y, base)
    if m["property"] == "completion":
        # forward only, of whole groups, into a cell without a value (or with a rational one)
        if gx and not gx[1] and (gy is None or gy[1] == RAT):
            return [(Y, "sections", gx, LOCALIZED[gx[0]][2], None)]
        return []
    if m["property"] != "iso":
        return []
    out: list[tuple[str, str, Held, str | None, Loc]] = []
    loc = m["localization"]
    for to, here, there in ((Y, gx, gy), (X, gy, gx)):
        if here and more(here, there):
            plain = localized(here[0], here[1], loc) if loc else here[0]
            out.append((to, "sections", here, plain, loc or here[1]))
    if m["level"] == "sheaf" and not loc:
        sx, sy = sheaf_on(x, base), sheaf_on(y, base)
        for to, here, there in ((Y, sx, sy), (X, sy, sx)):
            if here and more(here, there):
                out.append((to, "sheaf", here, here[0], here[1]))
    return out


def expected(x: Item | None, y: Item | None, m: dict[str, Any]) -> set[Arrived]:
    if m["status"] != "proved" or m["qualifier"]:
        return set()
    return {
        (
            to,
            level,
            base,
            plain,
            loc_key(loc),
            v[2],
            weakest(v[3], m["verification"]),
        )
        for base in FIELDS
        if map_exists_on(m, base) and m["base"] in UNDER[base]
        for to, level, v, plain, loc in along(x, y, m, base)
        if plain is not None
        and not stands_there(x if to == X else y, level, base, plain, loc)
    }


@pytest.mark.parametrize("prop", ["iso", "completion", "injective"])
def test_a_map_rule_carries_what_it_says_and_nothing_else(prop: str) -> None:
    some = st.one_of(items(), items(), st.none())

    @MANY
    @given(some, some, maps)
    def run(x: Item | None, y: Item | None, m: dict[str, Any]) -> None:
        carries_what_it_says(x, y, m | {"property": prop})

    run()


def carries_what_it_says(
    x: Item | None, y: Item | None, m: dict[str, Any]
) -> None:
    d = world(x, y)
    the_map = d["vocabularies"]["maps"][-1]
    the_map["requires_property"] = m["requires_property"]
    if m["bases"]:
        the_map["bases"] = m["bases"]
    rule = {
        **minimal()["map_rules"][0],
        "id": "arrow",
        "map": "sm",
        "where": ONLY_X,
        "property": m["property"],
        "base": {"id": m["base"]},
        "status": m["status"],
        "verification": {"level": m["verification"]},
    }
    for k in ("qualifier", "localization", "level"):
        if m[k] and not (k == "localization" and m["property"] == "completion"):
            rule[k] = m[k]
    d["map_rules"].append(rule)
    assert arrivals(d, X, Y) == expected(x, y, m)


@FAST
@given(
    items(),
    st.none() | items(),
    st.sampled_from(["sm", "sm", "sm", "cx"]),
    st.sampled_from([None, *FIELDS]),
    st.sampled_from([None, AT2]),
)
def test_an_implication_of_an_entry_is_a_map_rule_at_its_cell(
    x: Item, y: Item | None, via: str, at_base: str | None, loc: Loc
) -> None:
    """At the base it names, else the entry's, with the entry's status and verification; for the map it names only."""
    d = world(x, y)
    im: dict[str, Any] = {"via": via, "property": "iso"}
    if at_base:
        im["at_base"] = at_base
    if loc:
        im["localization"] = loc
    d["entries"][0]["implications"] = [im]
    as_rule = {
        "property": "iso",
        "status": x["status"] if via == "sm" else "conjecture",
        "qualifier": None,
        "base": at_base or x["base"],
        "localization": loc,
        "level": None,
        "verification": x["verification"],
        "bases": None,
        "requires_property": None,
    }
    assert arrivals(d, X, Y) == expected(x, y, as_rule)


# ---- chains of maps -----------------------------------------------------------------------------


@FAST
@given(
    st.sampled_from(["mot", "cl", "cls"]),
    st.sampled_from(["Z", "Z/24", "0", "an extension of X by Y"]),
)
def test_a_chain_of_isomorphisms_shows_one_value_wherever_it_starts(
    start: str, plain: str
) -> None:
    """π_{7,2} of S^{5,2} over C, π_7(S^5) and π^s_2 (joined by the complex points and by Freudenthal): one value,
    and every carried one says rightly where it began and what it passed."""
    d: dict[str, Any] = minimal()
    d["map_rules"].append(
        {
            **d["map_rules"][0],
            "id": "points",
            "map": "cx",
            "where": "p == 5 and q == 2 and a == 7 and b == 2",
            "base": {"id": "C"},
        }
    )
    where: dict[str, tuple[dict[str, int], dict[str, int], str]] = {
        "mot": ({"p": 5, "q": 2}, {"a": 7, "b": 2}, "C"),
        "cl": ({"n": 5}, {"i": 7}, "integral"),
        "cls": ({}, {"k": 2}, "integral"),
    }
    t, s, base = where[start]
    e = as_entry(
        "seed",
        X,
        {
            "plain": plain,
            "base": base,
            "level": "sections",
            "status": "proved",
            "verification": "citation_checked",
            "localization": None,
        },
    )
    del e["target"]
    e |= {"atlas": start, "source": s} | ({"target": t} if t else {})
    d["entries"] = [e]
    A = Atlas(d)
    table = A.resolve(A.candidates())
    for atlas, (t1, s1, b1) in where.items():
        slot = table[atlas, cell_key(t1, s1), "sections"]
        c = slot["cands"][slot["pick"][b1]]
        assert c.plain == plain
        if atlas == start:
            assert (c.origin, c.origin_id) == ("entry", "seed")
            assert len(slot["cands"]) == 1  # it never comes back
            continue
        assert (c.origin, c.root) == ("transport", "seed")
        began, end = c.trail[0], c.trail[-1]
        assert began == (start, cell_key(t, s), base)
        assert end == (atlas, cell_key(t1, s1), b1)
        assert len(set(c.trail)) == len(c.trail) == len(c.chain) + 1
        assert c.via == " → ".join(c.chain)


# ---- values that name a cell ------------------------------------------------------------------------

STEMS = {
    "id": "pi_s",
    "plain": "pi^s_#0",
    "latex": r"\pi^s_{#0}",
    "role": "cell",
    "cell": {"atlas": "cls", "source": {"k": "#0"}},
    "description": "stable stem",
}
MOTIVIC_STEMS = {
    **STEMS,
    "id": "pi_m",
    "plain": "pi^m_#0",
    "latex": r"\pi^m_{#0}",
    "cell": {
        "atlas": "mot",
        "target": {"p": 5, "q": 2},
        "source": {"a": "#0", "b": 2},
    },
}


def naming() -> Atlas:
    d = minimal()
    d["vocabularies"]["symbols"] = [STEMS, MOTIVIC_STEMS]
    return Atlas(d)


NAMING = naming()


def grow(child: st.SearchStrategy[T.Term]) -> st.SearchStrategy[T.Term]:
    return st.one_of(
        st.lists(child, min_size=2, max_size=3).map(
            lambda ps: T.Sum(tuple(ps))
        ),
        st.builds(T.Ext, child, child),
        st.builds(T.Quot, child, st.integers(2, 9)),
        st.builds(T.Pow, child, st.integers(2, 3)),
        st.builds(T.Compl, child),
    )


named_terms = st.recursive(
    st.one_of(
        st.just(T.Int()),
        st.just(T.Quot(T.Int(), 2)),
        st.integers(1, 3).map(lambda k: T.Sym("pi_s", (k,))),
        st.just(T.Sym("pi_m", (7,))),
        st.just(T.Sym("KMW", (1,))),
    ),
    grow,
    max_leaves=5,
)


def symbols_of(t: Any) -> set[tuple[str, tuple[Any, ...]]]:
    if isinstance(t, T.Sym):
        return {(t.id, t.idx)}
    if isinstance(t, T.Sum):
        return set().union(*map(symbols_of, t.parts))
    if isinstance(t, T.Ext):
        return symbols_of(t.sub) | symbols_of(t.quot)
    if isinstance(t, T.Quot | T.Pow | T.Compl):
        return symbols_of(t.base)
    return set()


@MANY
@given(named_terms)
def test_the_cells_and_the_fields_a_value_names(t: T.Term) -> None:
    """A value names a cell wherever the cell's symbol stands in it; it is the same group over every base only if all
    its symbols name classical groups."""
    plain = T.render_plain(t, NAMING.voc)
    found = symbols_of(NAMING.plain_term(plain))
    for k in (1, 2, 3):
        assert NAMING.names_cell(plain, "cls", cell_key({}, {"k": k})) == (
            ("pi_s", (k,)) in found
        )
    assert NAMING.names_cell(
        plain, "mot", cell_key({"p": 5, "q": 2}, {"a": 7, "b": 2})
    ) == (("pi_m", (7,)) in found)
    assert NAMING._same_on_every_base(plain) == all(
        name == "pi_s" for name, _ in found
    )


# ---- one base rule (SPEC §13.29) ---------------------------------------------------------------------


read_by_base_rules = items(
    (*LOCALIZED, WITT, *sorted(NO_GROUP)), (None, AT2, ETA2)
)


def base_rule(loc: Loc, requires: list[str]) -> dict[str, Any]:
    return {
        "id": "bc",
        "atlas": X,
        "title": "from C",
        "kind": "base_change",
        "from_base": "C",
        "base": {"id": "perfect_field", "requires": requires},
        "level": "sections",
        "status": "proved",
        "statement": "s",
        "techniques": [],
        "citations": [{"ref": "Ref1", "locator": "Thm 7"}],
        "verification": dict(CHECKED),
        "added": "2026-12-27",
        "localization": loc,
    }


@settings(max_examples=500, deadline=None)
@given(
    st.none() | read_by_base_rules,
    st.none() | read_by_base_rules,
    st.booleans(),
    st.sampled_from([AT2, ETA2]),
    st.booleans(),
    st.sampled_from(["proved", "announced"]),
    st.sampled_from(["citation_checked", "unverified"]),
)
def test_a_base_rule_carries_what_it_says_and_nothing_else(
    over_c: Item | None,
    own: Item | None,
    own_hypothesis: bool,
    loc: Loc,
    hypothesis: bool,
    status: str,
    checked: str,
) -> None:
    """From C to a perfect field, completed: the best value on C that can be brought to the rule's localization, unless
    the field has its own there; the fixture's C is not known to make the completion at η plain."""
    over_c = over_c and {**over_c, "base": "C"}
    own = own and {**own, "base": "perfect_field"}
    d = world(over_c, None)
    if own:
        d["entries"].append(as_entry("own", X, own))
        if (
            own_hypothesis
        ):  # C meets it; as a value of the field it holds only under it
            d["entries"][-1]["base"]["requires"] = ["char_ne_2"]
    requires = ["char_ne_2"] if hypothesis else []
    rule = base_rule(loc, requires)
    d["rules"].append(
        rule | {"status": status, "verification": {"level": checked}}
    )
    # on C both hold; groups before values of sheaves, whole ones before completed, proved ones before announced, and
    # what is said of C itself before what is said of every field
    readable = [
        (
            it["level"] == "sheaf",
            loc_rank(it["localization"]),
            it["status"] == "announced",
            it is own,
            it,
        )
        for it in (over_c, own)
        if it
    ]
    want: set[Arrived] = set()
    for *_, it in sorted(readable, key=lambda r: r[:4]):
        v = group_on(it, "C")
        plain = v and localized(v[0], v[1], loc)
        if not v or plain is None:
            continue
        taken = (
            (hypothesis or not own_hypothesis)
            and own
            and own["level"] == "sections"
            and loc_key(own["localization"]) == loc_key(loc)
        )
        if it is not own and not taken:
            want.add(
                (
                    X,
                    "sections",
                    "perfect_field",
                    str(plain),
                    loc_key(loc),
                    "announced" if "announced" in (status, v[2]) else "proved",
                    weakest(v[3], checked),
                )
            )
        break
    assert arrivals(d, X) == want
    for c in Atlas(d).candidates():
        if c.origin == "transport":
            assert c.hypotheses == requires


def test_a_carried_value_keeps_its_hypothesis_its_sheaf_and_its_index() -> None:
    """Along a map after a base rule the hypothesis of the rule's base stays with the value; a sheaf carried as a sheaf
    is still that sheaf, so that its evaluations apply."""
    x: Item = {
        "plain": "Z/24",
        "base": "C",
        "level": "sections",
        "status": "proved",
        "verification": "citation_checked",
        "localization": None,
    }
    arrow = {
        **minimal()["map_rules"][0],
        "id": "arrow",
        "map": "sm",
        "where": ONLY_X,
        "base": {"id": "perfect_field"},
        "level": "sheaf",
    }
    d = world(x, None)
    d["map_rules"].append(arrow)
    d["rules"].append(base_rule(AT2, ["char_ne_2"]))
    (c,) = [
        c
        for c in Atlas(d).candidates()
        if c.atlas == Y and "perfect_field" in c.bases
    ]
    assert (c.plain, c.hypotheses, c.root) == ("Z/8", ["char_ne_2"], "at_x")
    assert c.chain == ("bc", "sm") and c.trail[0][2] == "C"
    d = world({**x, "base": "perfect_field", "level": "sheaf"}, None)
    d["entries"][0]["value"] = {"sheaf": "KMW", "index": 3}
    d["map_rules"].append(arrow)
    got = [c for c in Atlas(d).candidates() if c.atlas == Y]
    assert {b for c in got for b in c.bases} == set(FIELDS)
    for c in got:
        assert (c.level, c.sheaf, c.n, c.plain) == (
            "sheaf",
            "KMW",
            3,
            "K^MW_3",
        )


# ---- one direct sum (SPEC §2.4.2) --------------------------------------------------------------------

SUMMANDS = (({"n": 3}, {"i": 3}), ({"n": 5}, {"i": 5}))
SUMMED = ({"n": 4}, {"i": 4})
groups = st.fixed_dictionaries(
    {
        # an opaque group, one with an unknown part and free text: none of them can be summed
        "plain": st.sampled_from(
            ["Z", "Z/24", "Z/2", "0"] * 3 + ["W", "Z/2 . ?", "text of X"]
        ),
        "base": st.just("integral"),
        "level": st.just("sections"),
        "status": st.sampled_from(
            ["proved", "announced"] * 4 + ["open_unknown"]
        ),
        "verification": st.sampled_from(["citation_checked", "unverified"]),
        "localization": st.sampled_from([None, None, AT2, RAT]),
    }
)


@MANY
@given(
    st.tuples(groups, groups),
    st.sampled_from([0, 1, *[None] * 8]),
    st.sampled_from([None, None, None, AT2, RAT, "integral"]),
    st.sampled_from(["proved", "announced"]),
    st.sampled_from(["citation_checked", "unverified"]),
)
def test_a_direct_sum_is_the_sum_of_what_its_cells_hold(
    parts: tuple[Item, Item],
    missing: int | None,
    own: Any,
    status: str,
    checked: str,
) -> None:
    """Of whole groups, or of all of them brought to the one localization that some of them have; into a cell that holds
    nothing or a rational value; no better proved or checked than its worst part."""
    d = world(None, None)
    d["atlases"][1]["display"] = {"n_max": 5, "k_min": 0, "k_max": 1}

    def put(eid: str, at: Any, it: Item) -> None:
        e = as_entry(eid, X, it)
        d["entries"].append(
            e | {"atlas": "cl", "target": at[0], "source": at[1]}
        )

    for i, (at, it) in enumerate(zip(SUMMANDS, parts, strict=True)):
        if i != missing:
            put(f"part{i}", at, it)
    if own:
        whole = {**parts[0], "plain": "Z", "status": "proved"}
        put(
            "own",
            SUMMED,
            {**whole, "localization": None if own == "integral" else own},
        )
    d["rules"].append(
        {
            "id": "split",
            "atlas": "cl",
            "title": "A splitting",
            "kind": "direct_sum",
            "where": "n == 4 and i == 4",
            "summands": [
                {"target": {"n": "n - 1"}, "source": {"i": "i - 1"}},
                {"target": {"n": 5}, "source": {"i": "i + 1"}},
            ],
            "base": {"id": "integral"},
            "status": status,
            "statement": "s",
            "techniques": [],
            "citations": [{"ref": "Ref1", "locator": "Thm 6"}],
            "verification": {"level": checked},
            "added": "2026-12-27",
        }
    )
    got = [c for c in Atlas(d).candidates() if c.origin == "rule_sum"]
    locs = [it["localization"] for it in parts if it["localization"]]
    known = all(
        it["plain"] in LOCALIZED and it["status"] != "open_unknown"
        for it in parts
    )
    if (
        missing is not None
        or not known
        or own not in (None, RAT)
        or (len(locs) == 2 and locs[0] != locs[1])
    ):
        assert got == []
        return
    loc = locs[0] if locs else None
    written = [localized(it["plain"], it["localization"], loc) for it in parts]
    (c,) = got
    assert c.key == cell_key(*SUMMED) and c.bases == ["integral"]
    assert sorted(c.plain.split(" + ")) == sorted(
        [str(p) for p in written if p != "0"] or ["0"]
    )
    assert c.zero == (c.plain == "0")
    assert loc_key(c.localization) == loc_key(loc)
    assert c.status == (
        "announced"
        if "announced" in (status, *(it["status"] for it in parts))
        else "proved"
    )
    assert c.verification == weakest(
        checked, *(it["verification"] for it in parts)
    )
