"""The family of atlases as data (SPEC §13): vocabularies, bases, values, cells, maps between cells.

A cell position is (atlas, cell key, level). Candidates come from entries and tables (explicit),
families, isomorphism rules, vanishing rules, and transport along a proved isomorphism of a map.
For every base the winning candidate is recorded (explicit on that base > explicit on a more general
base > family > isomorphism rule > transport > vanishing).
"""

from __future__ import annotations

import re
from collections.abc import Iterable
from dataclasses import asdict, dataclass, field
from typing import Any

from .expr import compile_expr
from .kinds import KINDS, Idx, cell_key, transform

STATUS_ORDER = ["proved", "conditional", "conjecture", "open_unknown"]
VERIF_ORDER = ["expert_reviewed", "citation_checked", "unverified"]
ORIGIN_RANK = {
    "entry": 0,
    "table": 0,
    "family": 1,
    "rule_iso": 2,
    "transport": 3,
    "rule_vanishing": 4,
}
MOTIVIC_KINDS = {"motivic_unstable", "motivic_stable"}

TEMPLATE = re.compile(r"@\{([^{}]*)\}")


def fill_template(text: str, env: dict[str, int]) -> str:
    """Replace @{expr} by the integer value of expr over env (family parameters)."""
    return TEMPLATE.sub(
        lambda m: str(compile_expr(m.group(1), set(env))(env)), text
    )


def template_exprs(text: str) -> list[str]:
    return TEMPLATE.findall(text or "")


def weaker(order: list[str], *vals: str) -> str:
    return max(vals, key=order.index)


def by_id(items: Iterable[dict] | None) -> dict[str, dict]:
    out: dict[str, dict] = {}
    for it in items or []:
        if isinstance(it, dict) and "id" in it:
            out.setdefault(it["id"], it)
    return out


def levels_of(kind: str) -> tuple[str, ...]:
    return ("sheaf", "sections") if kind in MOTIVIC_KINDS else ("sections",)


@dataclass
class Candidate:
    atlas: str
    target: Idx
    source: Idx
    level: str
    origin: str
    origin_id: str
    via: str | None
    status: str
    verification: str
    latex: str
    plain: str
    zero: bool
    sheaf: str | None
    n: int | None
    group_kind: str | None
    bases: list[str]
    specificity: dict[str, int] = field(default_factory=dict)
    techniques: list[dict] = field(default_factory=list)
    hypotheses: list[str] = field(default_factory=list)
    note: str | None = None

    @property
    def key(self) -> tuple:
        return cell_key(self.target, self.source)

    @property
    def pos(self) -> tuple:
        return (self.atlas, self.key, self.level)

    def to_json(self) -> dict[str, Any]:
        d = asdict(self)
        d.pop("specificity", None)
        return d


class Atlas:
    def __init__(self, plain: dict):
        self.d = plain
        v = plain.get("vocabularies") or {}
        self.atlases = by_id(plain.get("atlases"))
        self.bases = by_id(v.get("bases"))
        self.requirements = by_id(v.get("requirements"))
        self.techniques = by_id(v.get("techniques"))
        self.categories = by_id(v.get("technique_categories"))
        self.maps = by_id(v.get("maps"))
        self.sheaves = by_id(v.get("sheaves"))
        self.references = by_id(plain.get("references"))
        self.entries = by_id(plain.get("entries"))
        self.tables = by_id(plain.get("tables"))
        self.families = by_id(plain.get("families"))
        self.rules = by_id(plain.get("rules"))
        self.map_rules = by_id(plain.get("map_rules"))
        self._anc: dict[str, list[str]] = {}

    def kind(self, atlas_id: str) -> str:
        return (self.atlases.get(atlas_id) or {}).get("kind", "")

    # ---- bases -------------------------------------------------------------------------
    def ancestors(self, bid: str) -> list[str]:
        if bid in self._anc:
            return self._anc[bid]
        order, frontier, seen = [bid], [bid], {bid}
        while frontier:
            nxt = []
            for x in frontier:
                for parent in (self.bases.get(x) or {}).get(
                    "specializes", []
                ) or []:
                    if parent not in seen:
                        seen.add(parent)
                        order.append(parent)
                        nxt.append(parent)
            frontier = nxt
        self._anc[bid] = order
        return order

    def satisfies(self, bid: str, requires: Iterable[str]) -> bool:
        props = set((self.bases.get(bid) or {}).get("properties", []))
        for r in requires:
            req = self.requirements.get(r)
            if req is None or not (set(req.get("satisfied_by", [])) & props):
                return False
        return True

    def atlas_bases(self, atlas_id: str) -> list[str]:
        return list((self.atlases.get(atlas_id) or {}).get("bases", []) or [])

    def applicable_bases(
        self, base_use: dict, atlas_id: str | None = None
    ) -> dict[str, int]:
        own = base_use.get("id")
        req = base_use.get("requires", []) or []
        allowed = self.atlas_bases(atlas_id) if atlas_id else list(self.bases)
        out: dict[str, int] = {}
        for bid in allowed:
            anc = self.ancestors(bid)
            if own not in anc:
                continue
            if bid != own and not self.satisfies(bid, req):
                continue
            out[bid] = anc.index(own)
        return out

    # ---- values ------------------------------------------------------------------------
    def render_value(
        self, value: dict, env: dict[str, int] | None = None
    ) -> dict[str, Any]:
        env = env or {}
        if "sheaf" in value:
            sid = value["sheaf"]
            sh = self.sheaves[sid]
            n = None
            if sh.get("indexed"):
                n = int(compile_expr(value.get("index", 0), set(env))(env))
                for rule in sh.get("normalize", []) or []:
                    if compile_expr(rule["when"], {"n"})({"n": n}):
                        out = self.render_value({"sheaf": rule["to"]})
                        out["normalized_from"] = (sid, n)
                        return out
                latex = sh["latex"].replace("#", str(n))
                plain = sh["plain"].replace("#", str(n))
            else:
                latex, plain = sh["latex"], sh["plain"]
            return {
                "latex": latex,
                "plain": plain,
                "zero": False,
                "sheaf": sid,
                "n": n,
            }
        latex, plain = value["latex"], value["plain"]
        if env:
            latex, plain = fill_template(latex, env), fill_template(plain, env)
        return {
            "latex": latex,
            "plain": plain,
            "zero": bool(value.get("zero", latex.strip() == "0")),
            "sheaf": None,
            "n": None,
        }

    def sections_value(
        self, cand: Candidate, base_id: str
    ) -> dict[str, Any] | None:
        if cand.zero:
            return {
                "latex": "0",
                "plain": "0",
                "origin": "zero",
                "citations": [],
                "verification": cand.verification,
            }
        if not cand.sheaf:
            return None
        sh = self.sheaves.get(cand.sheaf) or {}
        if sh.get("constant"):
            return {
                "latex": cand.latex,
                "plain": cand.plain,
                "origin": "constant",
                "citations": [],
                "verification": cand.verification,
            }
        for ev in sh.get("evaluations", []) or []:
            if ev.get("base") != base_id:
                continue
            if ev.get("when") and not compile_expr(ev["when"], {"n"})(
                {"n": cand.n if cand.n is not None else 0}
            ):
                continue
            return {
                "latex": ev["latex"],
                "plain": ev["plain"],
                "origin": "evaluation",
                "note": ev.get("note"),
                "citations": ev.get("citations", []),
                "verification": weaker(
                    VERIF_ORDER, cand.verification, ev["verification"]["level"]
                ),
            }
        sym = (self.bases.get(base_id) or {}).get("symbol", "k")
        return {
            "latex": f"{cand.latex}({sym})",
            "plain": f"{cand.plain}({base_id})",
            "origin": "formal",
            "citations": [],
            "verification": cand.verification,
        }

    # ---- window ------------------------------------------------------------------------
    def window(self, atlas_id: str) -> list[tuple[Idx, Idx]]:
        """All (target, source) cells shown for an atlas, from its `display`."""
        a = self.atlases.get(atlas_id) or {}
        d = a.get("display") or {}
        k = self.kind(atlas_id)
        out: list[tuple[Idx, Idx]] = []
        if k in ("motivic_unstable", "c2_unstable"):
            for p in range(1, d.get("p_max", 0) + 1):
                for q in range(0, min(p, d.get("q_max", 0)) + 1):
                    for t in range(-q, d.get("t_max", 0) + 1):
                        for m in range(-1, d.get("m_max", 0) + 1):
                            b, a_ = q + t, p + m + t
                            if a_ >= b >= 0:
                                out.append(
                                    ({"p": p, "q": q}, {"a": a_, "b": b})
                                )
        elif k in ("motivic_stable", "c2_stable"):
            for w in range(d.get("w_min", 0), d.get("w_max", 0) + 1):
                for m in range(d.get("m_min", 0), d.get("m_max", 0) + 1):
                    out.append(({}, {"s": m + w, "w": w}))
        elif k in ("classical_unstable", "etale"):
            for n in range(1, d.get("n_max", 0) + 1):
                for kk in range(d.get("k_min", 0), d.get("k_max", 0) + 1):
                    if n + kk >= 0:
                        out.append(({"n": n}, {"i": n + kk}))
        elif k == "classical_stable":
            for kk in range(d.get("k_min", 0), d.get("k_max", 0) + 1):
                out.append(({}, {"k": kk}))
        return out

    def in_window(self, atlas_id: str, t: Idx, s: Idx) -> bool:
        if not hasattr(self, "_win"):
            self._win = {}
        if atlas_id not in self._win:
            self._win[atlas_id] = {
                cell_key(a, b) for a, b in self.window(atlas_id)
            }
        return cell_key(t, s) in self._win[atlas_id]

    def coords(self, atlas_id: str, t: Idx, s: Idx) -> Idx:
        return KINDS[self.kind(atlas_id)].coords(t, s)

    # ---- expansion ---------------------------------------------------------------------
    def _cand(
        self,
        atlas_id: str,
        t: Idx,
        s: Idx,
        level: str,
        origin: str,
        oid: str,
        item: dict,
        rv: dict,
        app: dict[str, int],
        via: str | None = None,
        note: str | None = None,
    ) -> Candidate:
        return Candidate(
            atlas=atlas_id,
            target=dict(t),
            source=dict(s),
            level=level,
            origin=origin,
            origin_id=oid,
            via=via,
            status=item["status"],
            verification=item["verification"]["level"],
            latex=rv["latex"],
            plain=rv["plain"],
            zero=rv["zero"],
            sheaf=rv["sheaf"],
            n=rv["n"],
            group_kind=item.get("group_kind"),
            bases=sorted(app),
            specificity=app,
            techniques=item.get("techniques", []),
            hypotheses=item["base"].get("requires", []) or [],
            note=note,
        )

    def entry_candidate(self, e: dict) -> Candidate:
        rv = self.render_value(e["value"])
        app = self.applicable_bases(e["base"], e["atlas"])
        return self._cand(
            e["atlas"],
            e.get("target") or {},
            e["source"],
            e["level"],
            "entry",
            e["id"],
            e,
            rv,
            app,
        )

    def table_candidates(self, tb: dict) -> list[Candidate]:
        app = self.applicable_bases(tb["base"], tb["atlas"])
        out = []
        for c in tb.get("cells", []) or []:
            rv = self.render_value(c["value"])
            out.append(
                self._cand(
                    tb["atlas"],
                    c.get("target") or {},
                    c["source"],
                    tb["level"],
                    "table",
                    tb["id"],
                    tb,
                    rv,
                    app,
                    note=c.get("note"),
                )
            )
        return out

    def family_candidates(self, f: dict) -> list[Candidate]:
        cache = self.__dict__.setdefault("_fam_cache", {})
        if f["id"] not in cache:
            cache[f["id"]] = self._family_candidates(f)
        return cache[f["id"]]

    def _family_candidates(self, f: dict) -> list[Candidate]:
        params = f["params"]
        names = set(params)
        where = compile_expr(f["where"], names)
        tgt = {
            k: compile_expr(v, names)
            for k, v in (f.get("target") or {}).items()
        }
        src = {k: compile_expr(v, names) for k, v in f["source"].items()}
        app = self.applicable_bases(f["base"], f["atlas"])
        disp = (self.atlases.get(f["atlas"]) or {}).get("display") or {}
        bound = max([abs(v) for v in disp.values()] + [1]) * 2 + 2
        out: list[Candidate] = []
        seen: set = set()

        def rec(i: int, env: dict[str, int]):
            if i == len(params):
                if not where(env):
                    return
                t = {k: int(fn(env)) for k, fn in tgt.items()}
                s = {k: int(fn(env)) for k, fn in src.items()}
                key = cell_key(t, s)
                if key in seen or not self.in_window(f["atlas"], t, s):
                    return
                seen.add(key)
                rv = self.render_value(f["value"], env)
                out.append(
                    self._cand(
                        f["atlas"],
                        t,
                        s,
                        f["level"],
                        "family",
                        f["id"],
                        f,
                        rv,
                        app,
                    )
                )
                return
            for v in range(-bound, bound + 1):
                env[params[i]] = v
                rec(i + 1, env)
            env.pop(params[i], None)

        rec(0, {})
        return out

    def vanishing_candidates(self, r: dict) -> list[Candidate]:
        kind = KINDS[self.kind(r["atlas"])]
        where = compile_expr(r["where"], kind.vanishing_names)
        app = self.applicable_bases(r["base"], r["atlas"])
        rv = {
            "latex": "0",
            "plain": "0",
            "zero": True,
            "sheaf": None,
            "n": None,
        }
        out = []
        for t, s in self.window(r["atlas"]):
            if where(kind.coords(t, s)):
                level = levels_of(self.kind(r["atlas"]))[0]
                out.append(
                    self._cand(
                        r["atlas"],
                        t,
                        s,
                        level,
                        "rule_vanishing",
                        r["id"],
                        r,
                        rv,
                        app,
                    )
                )
        return out

    def iso_candidates(
        self, r: dict, existing: list[Candidate]
    ) -> list[Candidate]:
        where = compile_expr(
            r["where"], set(KINDS[self.kind(r["atlas"])].source)
        )
        s1, s2 = [dict(x) for x in r["between"]]
        app = self.applicable_bases(r["base"], r["atlas"])
        out = []
        for c in existing:
            if (
                c.atlas != r["atlas"]
                or c.origin not in ("entry", "table", "family")
                or not where(c.source)
            ):
                continue
            for src, dst in ((s1, s2), (s2, s1)):
                if c.target != src or not self.in_window(
                    r["atlas"], dst, c.source
                ):
                    continue
                bases = sorted(set(c.bases) & set(app))
                if bases:
                    out.append(
                        Candidate(
                            atlas=c.atlas,
                            target=dict(dst),
                            source=dict(c.source),
                            level=c.level,
                            origin="rule_iso",
                            origin_id=r["id"],
                            via=c.origin_id,
                            status=weaker(STATUS_ORDER, c.status, r["status"]),
                            verification=weaker(
                                VERIF_ORDER,
                                c.verification,
                                r["verification"]["level"],
                            ),
                            latex=c.latex,
                            plain=c.plain,
                            zero=c.zero,
                            sheaf=c.sheaf,
                            n=c.n,
                            group_kind=c.group_kind,
                            bases=bases,
                            specificity={
                                b: c.specificity.get(b, 0) for b in bases
                            },
                            techniques=list(c.techniques)
                            + list(r.get("techniques", [])),
                            hypotheses=sorted(
                                set(c.hypotheses)
                                | set(r["base"].get("requires", []) or [])
                            ),
                        )
                    )
        return out

    def active_entries(self) -> list[dict]:
        superseded = {
            e.get("supersedes")
            for e in self.entries.values()
            if e.get("supersedes")
        }
        return [e for e in self.entries.values() if e["id"] not in superseded]

    def base_candidates(self) -> list[Candidate]:
        cands = [self.entry_candidate(e) for e in self.active_entries()]
        for tb in self.tables.values():
            cands += self.table_candidates(tb)
        for f in self.families.values():
            cands += self.family_candidates(f)
        for r in self.rules.values():
            if r.get("kind") == "isomorphism":
                cands += self.iso_candidates(r, list(cands))
        for r in self.rules.values():
            if r.get("kind") == "vanishing":
                cands += self.vanishing_candidates(r)
        return cands

    @staticmethod
    def resolve(cands: list[Candidate]) -> dict[tuple, dict[str, Any]]:
        table: dict[tuple, dict[str, Any]] = {}
        for c in cands:
            table.setdefault(c.pos, {"cands": [], "pick": {}})["cands"].append(
                c
            )
        for slot in table.values():
            cs = slot["cands"]
            cs.sort(
                key=lambda c: (
                    ORIGIN_RANK[c.origin],
                    min(c.specificity.values(), default=99),
                    c.origin_id,
                )
            )
            for i, c in enumerate(cs):
                for b in c.bases:
                    cur = slot["pick"].get(b)
                    key = (ORIGIN_RANK[c.origin], c.specificity.get(b, 99))
                    if cur is None or key < (
                        ORIGIN_RANK[cs[cur].origin],
                        cs[cur].specificity.get(b, 99),
                    ):
                        slot["pick"][b] = i
        return table

    # ---- maps between atlases ------------------------------------------------------------
    def map_bases(self, m: dict) -> list[str]:
        """Bases of the source atlas on which the map exists."""
        need = m.get("requires_property")
        return [
            b
            for b in self.atlas_bases(m["from"])
            if not need
            or need in (self.bases.get(b) or {}).get("properties", [])
        ]

    def map_level(self, m: dict) -> tuple[str, str]:
        """Level used on each side: realizations compare groups, i.e. sections."""
        return "sections", "sections"

    def edges(self) -> list[dict[str, Any]]:
        """Every map edge between two windowed cells, with the properties recorded for it."""
        out = []
        for mid, m in self.maps.items():
            fk, tk = self.kind(m["from"]), self.kind(m["to"])
            for t, s in self.window(m["from"]):
                img = transform(m["kind"], fk, tk, t, s)
                if img is None or not self.in_window(m["to"], *img):
                    continue
                props = []
                c = KINDS[fk].coords(t, s)
                for r in self.map_rules.values():
                    if r["map"] != mid:
                        continue
                    if compile_expr(r["where"], KINDS[fk].vanishing_names)(c):
                        props.append(
                            {
                                "property": r["property"],
                                "qualifier": r.get("qualifier"),
                                "by": r["id"],
                                "kind": "map_rule",
                                "status": r["status"],
                                "base": r["base"]["id"],
                                "verification": r["verification"]["level"],
                            }
                        )
                for e in self.active_entries():
                    if (
                        e["atlas"] != m["from"]
                        or (e.get("target") or {}) != t
                        or e["source"] != s
                    ):
                        continue
                    for im in e.get("implications", []) or []:
                        if im.get("via") == mid:
                            props.append(
                                {
                                    "property": im["property"],
                                    "qualifier": im.get("qualifier"),
                                    "by": e["id"],
                                    "kind": "entry",
                                    "status": e["status"],
                                    "base": im.get("at_base")
                                    or e["base"]["id"],
                                    "verification": e["verification"]["level"],
                                }
                            )
                out.append(
                    {
                        "map": mid,
                        "from": m["from"],
                        "to": m["to"],
                        "source_cell": (t, s),
                        "target_cell": img,
                        "to_base": m["to_base"],
                        "bases": self.map_bases(m),
                        "props": props,
                    }
                )
        return out

    def group_value(
        self, table: dict, atlas_id: str, key: tuple, base: str
    ) -> dict[str, Any] | None:
        """The group a cell has over a base: a sections pick, or for motivic atlases the sheaf pick
        evaluated on the base (only when that evaluation is concrete: zero, constant, cited)."""
        slot = table.get((atlas_id, key, "sections"))
        if slot and base in slot["pick"]:
            c = slot["cands"][slot["pick"][base]]
            if c.status == "open_unknown":
                return None
            if c.sheaf and self.kind(atlas_id) in MOTIVIC_KINDS:
                sv = self.sections_value(c, base)
                if sv and sv["origin"] != "formal":
                    return {
                        "cand": c,
                        "latex": sv["latex"],
                        "plain": sv["plain"],
                        "verification": sv["verification"],
                    }
                return None
            return {
                "cand": c,
                "latex": c.latex,
                "plain": c.plain,
                "verification": c.verification,
            }
        slot = table.get((atlas_id, key, "sheaf"))
        if slot and base in slot["pick"]:
            c = slot["cands"][slot["pick"][base]]
            if c.status == "open_unknown":
                return None
            sv = self.sections_value(c, base)
            if sv and sv["origin"] != "formal":
                return {
                    "cand": c,
                    "latex": sv["latex"],
                    "plain": sv["plain"],
                    "verification": sv["verification"],
                }
        return None

    def candidates(self) -> list[Candidate]:
        """Base candidates plus values transported along proved, unqualified isomorphisms (one pass)."""
        cands = self.base_candidates()
        table = self.resolve(cands)
        extra: list[Candidate] = []
        for ed in self.edges():
            iso = [
                p
                for p in ed["props"]
                if p["property"] == "iso"
                and not p.get("qualifier")
                and p["status"] == "proved"
            ]
            if not iso:
                continue
            (t0, s0), (t1, s1) = ed["source_cell"], ed["target_cell"]
            for base in ed["bases"]:
                hits = [p for p in iso if p["base"] in self.ancestors(base)]
                if not hits:
                    continue
                tb = base if ed["to_base"] == "same" else ed["to_base"]
                src = self.group_value(
                    table, ed["from"], cell_key(t0, s0), base
                )
                dst = self.group_value(table, ed["to"], cell_key(t1, s1), tb)
                if src and not dst:
                    extra.append(
                        self._transport(
                            src, ed["to"], t1, s1, [tb], ed["map"], hits[0]
                        )
                    )
                elif dst and not src:
                    extra.append(
                        self._transport(
                            dst, ed["from"], t0, s0, [base], ed["map"], hits[0]
                        )
                    )
        seen, uniq = set(), []
        for c in extra:
            k = (c.pos, tuple(c.bases))
            if k not in seen:
                seen.add(k)
                uniq.append(c)
        return cands + uniq

    def _transport(
        self,
        gv: dict,
        atlas_id: str,
        t: Idx,
        s: Idx,
        bases: list[str],
        mid: str,
        prop: dict,
    ) -> Candidate:
        c = gv["cand"]
        return Candidate(
            atlas=atlas_id,
            target=dict(t),
            source=dict(s),
            level="sections",
            origin="transport",
            origin_id=prop["by"],
            via=mid,
            status=weaker(STATUS_ORDER, c.status, prop["status"]),
            verification=weaker(
                VERIF_ORDER, gv["verification"], prop["verification"]
            ),
            latex=gv["latex"],
            plain=gv["plain"],
            zero=gv["latex"].strip() == "0",
            sheaf=None,
            n=None,
            group_kind=c.group_kind,
            bases=bases,
            specificity={b: 0 for b in bases},
            techniques=list(c.techniques),
            hypotheses=[],
            note=f"transported from {c.origin_id} along {mid}",
        )
