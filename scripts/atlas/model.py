"""The atlas as data: vocabularies, base specialization, values, and the expanded cell table.

A *cell position* is (p, q, a, b, level). Candidates for a position come from explicit entries,
families, isomorphism rules and vanishing rules; for every base the bundle records which
candidate wins (SPEC §2.4: entry on that base > entry on a more general base > family > rule).
"""
from __future__ import annotations

import re
from dataclasses import dataclass, field, asdict
from typing import Any, Iterable

from .expr import CELL_NAMES, ExprError, compile_expr, coords

STATUS_ORDER = ["proved", "conditional", "conjecture", "open_unknown"]
VERIF_ORDER = ["expert_reviewed", "citation_checked", "unverified"]
ORIGIN_RANK = {"entry": 0, "family": 1, "rule_iso": 2, "rule_vanishing": 3}


TEMPLATE = re.compile(r"@\{([^{}]*)\}")


def fill_template(text: str, env: dict[str, int]) -> str:
    """Replace @{expr} by the integer value of expr over env (family parameters)."""
    return TEMPLATE.sub(lambda m: str(compile_expr(m.group(1), set(env))(env)), text)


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


@dataclass
class Candidate:
    p: int
    q: int
    a: int
    b: int
    level: str
    origin: str            # entry | family | rule_iso | rule_vanishing
    origin_id: str         # entry / family / rule id
    via: str | None        # for rule_iso: the id of the copied candidate's origin
    status: str
    verification: str
    latex: str
    plain: str
    zero: bool
    sheaf: str | None
    n: int | None
    group_kind: str | None
    bases: list[str]
    specificity: dict[str, int] = field(default_factory=dict)  # base -> distance to the item's base
    techniques: list[dict] = field(default_factory=list)
    hypotheses: list[str] = field(default_factory=list)

    @property
    def pos(self) -> tuple[int, int, int, int, str]:
        return (self.p, self.q, self.a, self.b, self.level)

    def to_json(self) -> dict[str, Any]:
        d = asdict(self)
        d.update(coords(self.p, self.q, self.a, self.b))
        return d


class Atlas:
    def __init__(self, plain: dict):
        self.d = plain
        v = plain.get("vocabularies") or {}
        self.bases = by_id(v.get("bases"))
        self.requirements = by_id(v.get("requirements"))
        self.techniques = by_id(v.get("techniques"))
        self.categories = by_id(v.get("technique_categories"))
        self.realizations = by_id(v.get("realizations"))
        self.sheaves = by_id(v.get("sheaves"))
        self.references = by_id(plain.get("references"))
        self.entries = by_id(plain.get("entries"))
        self.families = by_id(plain.get("families"))
        self.rules = by_id(plain.get("rules"))
        self.targets = by_id(plain.get("external_targets"))
        self.display = plain.get("display") or {}
        self._anc: dict[str, list[str]] = {}

    # ---- bases -------------------------------------------------------------------------
    def ancestors(self, bid: str) -> list[str]:
        """bid itself, then every base it specializes, nearest first (cycles are cut)."""
        if bid in self._anc:
            return self._anc[bid]
        order, frontier, seen = [bid], [bid], {bid}
        while frontier:
            nxt = []
            for x in frontier:
                for parent in (self.bases.get(x) or {}).get("specializes", []) or []:
                    if parent not in seen:
                        seen.add(parent); order.append(parent); nxt.append(parent)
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

    def applicable_bases(self, base_use: dict) -> dict[str, int]:
        """Bases the item applies to, with the specialization distance (0 = the item's own base)."""
        own = base_use.get("id")
        req = base_use.get("requires", []) or []
        out: dict[str, int] = {}
        for bid in self.bases:
            anc = self.ancestors(bid)
            if own not in anc:
                continue
            if bid != own and not self.satisfies(bid, req):
                continue
            out[bid] = anc.index(own)
        return out

    # ---- values ------------------------------------------------------------------------
    def render_value(self, value: dict, env: dict[str, int] | None = None) -> dict[str, Any]:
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
            return {"latex": latex, "plain": plain, "zero": False, "sheaf": sid, "n": n}
        latex, plain = value["latex"], value["plain"]
        if env:
            latex, plain = fill_template(latex, env), fill_template(plain, env)
        return {"latex": latex, "plain": plain, "zero": bool(value.get("zero", latex.strip() == "0")),
                "sheaf": None, "n": None}

    def sections_value(self, cand: Candidate, base_id: str) -> dict[str, Any] | None:
        """Value on the base itself, derived from a sheaf-level candidate, if derivable."""
        if cand.zero:
            return {"latex": "0", "plain": "0", "origin": "zero", "citations": [], "verification": cand.verification}
        if not cand.sheaf:
            return None
        sh = self.sheaves.get(cand.sheaf) or {}
        if sh.get("constant"):
            return {"latex": cand.latex, "plain": cand.plain, "origin": "constant", "citations": [],
                    "verification": cand.verification}
        for ev in sh.get("evaluations", []) or []:
            if ev.get("base") != base_id:
                continue
            if ev.get("when") and not compile_expr(ev["when"], {"n"})({"n": cand.n if cand.n is not None else 0}):
                continue
            return {"latex": ev["latex"], "plain": ev["plain"], "origin": "evaluation", "note": ev.get("note"),
                    "citations": ev.get("citations", []),
                    "verification": weaker(VERIF_ORDER, cand.verification, ev["verification"]["level"])}
        sym = (self.bases.get(base_id) or {}).get("symbol", "k")
        return {"latex": f"{cand.latex}({sym})", "plain": f"{cand.plain}({base_id})", "origin": "formal",
                "citations": [], "verification": cand.verification}

    # ---- window ------------------------------------------------------------------------
    def window_targets(self) -> list[tuple[int, int]]:
        pm, qm = self.display.get("p_max", 0), self.display.get("q_max", 0)
        return [(p, q) for p in range(1, pm + 1) for q in range(0, min(p, qm) + 1)]

    def window_sources(self, p: int, q: int) -> list[tuple[int, int]]:
        mm, tm = self.display.get("m_max", 0), self.display.get("t_max", 0)
        out = []
        for t in range(-q, tm + 1):
            for m in range(-1, mm + 1):
                b = q + t
                a = p + m + t
                if a >= b >= 0:
                    out.append((a, b))
        return out

    def in_window(self, p: int, q: int, a: int, b: int) -> bool:
        if not (1 <= p <= self.display.get("p_max", 0) and 0 <= q <= min(p, self.display.get("q_max", 0))):
            return False
        c = coords(p, q, a, b)
        return (a >= b >= 0 and -1 <= c["m"] <= self.display.get("m_max", 0)
                and -q <= c["t"] <= self.display.get("t_max", 0))

    # ---- expansion ---------------------------------------------------------------------
    def entry_candidate(self, e: dict) -> Candidate:
        rv = self.render_value(e["value"])
        app = self.applicable_bases(e["base"])
        return Candidate(
            p=e["target"]["p"], q=e["target"]["q"], a=e["source"]["a"], b=e["source"]["b"], level=e["level"],
            origin="entry", origin_id=e["id"], via=None, status=e["status"],
            verification=e["verification"]["level"], latex=rv["latex"], plain=rv["plain"], zero=rv["zero"],
            sheaf=rv["sheaf"], n=rv["n"], group_kind=e.get("group_kind"), bases=sorted(app), specificity=app,
            techniques=e.get("techniques", []), hypotheses=e["base"].get("requires", []) or [])

    def family_candidates(self, f: dict) -> list[Candidate]:
        params = f["params"]
        names = set(params)
        where = compile_expr(f["where"], names)
        tp, tq = compile_expr(f["target"]["p"], names), compile_expr(f["target"]["q"], names)
        sa, sb = compile_expr(f["source"]["a"], names), compile_expr(f["source"]["b"], names)
        d = self.display
        bound = d.get("p_max", 0) + d.get("q_max", 0) + d.get("m_max", 0) + d.get("t_max", 0) + 2
        app = self.applicable_bases(f["base"])
        out: list[Candidate] = []
        seen: set = set()

        def rec(i: int, env: dict[str, int]):
            if i == len(params):
                if not where(env):
                    return
                p, q, a, b = tp(env), tq(env), sa(env), sb(env)
                if not self.in_window(p, q, a, b) or (p, q, a, b) in seen:
                    return
                seen.add((p, q, a, b))
                rv = self.render_value(f["value"], env)
                out.append(Candidate(
                    p=p, q=q, a=a, b=b, level=f["level"], origin="family", origin_id=f["id"], via=None,
                    status=f["status"], verification=f["verification"]["level"], latex=rv["latex"],
                    plain=rv["plain"], zero=rv["zero"], sheaf=rv["sheaf"], n=rv["n"],
                    group_kind=f.get("group_kind"), bases=sorted(app), specificity=app,
                    techniques=f.get("techniques", []), hypotheses=f["base"].get("requires", []) or []))
                return
            for v in range(-2, bound + 1):
                env[params[i]] = v
                rec(i + 1, env)
            env.pop(params[i], None)

        rec(0, {})
        return out

    def vanishing_candidates(self, r: dict) -> list[Candidate]:
        where = compile_expr(r["where"], CELL_NAMES)
        app = self.applicable_bases(r["base"])
        out = []
        for p, q in self.window_targets():
            for a, b in self.window_sources(p, q):
                if where(coords(p, q, a, b)):
                    for level in ("sheaf",):
                        out.append(Candidate(
                            p=p, q=q, a=a, b=b, level=level, origin="rule_vanishing", origin_id=r["id"], via=None,
                            status=r["status"], verification=r["verification"]["level"], latex="0", plain="0",
                            zero=True, sheaf=None, n=None, group_kind=None, bases=sorted(app), specificity=app,
                            techniques=r.get("techniques", []), hypotheses=r["base"].get("requires", []) or []))
        return out

    def iso_candidates(self, r: dict, existing: list[Candidate]) -> list[Candidate]:
        where = compile_expr(r["where"], {"a", "b"})
        (s1, s2) = [(x["p"], x["q"]) for x in r["between"]]
        app = self.applicable_bases(r["base"])
        out = []
        for c in existing:
            if c.origin not in ("entry", "family") or not where({"a": c.a, "b": c.b}):
                continue
            for src, dst in ((s1, s2), (s2, s1)):
                if (c.p, c.q) != src or not self.in_window(dst[0], dst[1], c.a, c.b):
                    continue
                bases = sorted(set(c.bases) & set(app))
                if not bases:
                    continue
                out.append(Candidate(
                    p=dst[0], q=dst[1], a=c.a, b=c.b, level=c.level, origin="rule_iso", origin_id=r["id"],
                    via=c.origin_id, status=weaker(STATUS_ORDER, c.status, r["status"]),
                    verification=weaker(VERIF_ORDER, c.verification, r["verification"]["level"]),
                    latex=c.latex, plain=c.plain, zero=c.zero, sheaf=c.sheaf, n=c.n, group_kind=c.group_kind,
                    bases=bases, specificity={b: c.specificity.get(b, 0) for b in bases},
                    techniques=list(c.techniques) + list(r.get("techniques", [])),
                    hypotheses=sorted(set(c.hypotheses) | set(r["base"].get("requires", []) or []))))
        return out

    def stable_range_flags(self) -> dict[tuple[int, int, int, int], list[str]]:
        flags: dict[tuple[int, int, int, int], list[str]] = {}
        for r in self.rules.values():
            if r.get("kind") != "stable_range":
                continue
            where = compile_expr(r["where"], CELL_NAMES)
            for p, q in self.window_targets():
                for a, b in self.window_sources(p, q):
                    if where(coords(p, q, a, b)):
                        flags.setdefault((p, q, a, b), []).append(r["id"])
        return flags

    def active_entries(self) -> list[dict]:
        superseded = {e.get("supersedes") for e in self.entries.values() if e.get("supersedes")}
        return [e for e in self.entries.values() if e["id"] not in superseded]

    def candidates(self) -> list[Candidate]:
        cands = [self.entry_candidate(e) for e in self.active_entries()]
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
        """position -> {"cands": [...], "pick": {base: index}} with the winner per base."""
        table: dict[tuple, dict[str, Any]] = {}
        for c in cands:
            table.setdefault(c.pos, {"cands": [], "pick": {}})["cands"].append(c)
        for slot in table.values():
            cs = slot["cands"]
            cs.sort(key=lambda c: (ORIGIN_RANK[c.origin], min(c.specificity.values(), default=99), c.origin_id))
            for i, c in enumerate(cs):
                for b in c.bases:
                    cur = slot["pick"].get(b)
                    key = (ORIGIN_RANK[c.origin], c.specificity.get(b, 99))
                    if cur is None or key < (ORIGIN_RANK[cs[cur].origin], cs[cur].specificity.get(b, 99)):
                        slot["pick"][b] = i
        return table


def realization_target(kind: str, p: int, q: int, a: int, b: int) -> tuple[str, dict[str, int], str]:
    """(external target kind, coords, LaTeX of the group) for a realization of pi_{a,b}(S^{p,q})."""
    def rep(n: int, m: int) -> str:
        if m == 0:
            return str(n)
        sig = r"\sigma" if m == 1 else f"{m}\\sigma"
        return sig if n == 0 else f"{n}+{sig}"

    if kind == "complex_betti":
        return "classical_unstable", {"a": a, "p": p}, rf"\pi_{{{a}}}(S^{{{p}}})"
    if kind == "real_betti":
        return "classical_unstable", {"a": a - b, "p": p - q}, rf"\pi_{{{a - b}}}(S^{{{p - q}}})"
    if kind == "c2_betti":
        return ("c2_equivariant", {"a0": a - b, "a1": b, "p0": p - q, "p1": q},
                rf"\pi^{{C_2}}_{{{rep(a - b, b)}}}(S^{{{rep(p - q, q)}}})")
    if kind == "etale":
        return "etale", {"a": a, "p": p, "twist": b}, rf"\pi_{{{a}}}(S^{{{p}}})^{{\wedge}}_{{\ell}}"
    if kind == "stabilization":
        return "motivic_stable", {"k": a - p, "t": b - q}, rf"\pi_{{{a - p},{b - q}}}(\mathbb{{1}})"
    raise ValueError(kind)


def target_key(kind: str, c: dict[str, int], base: str | None = None) -> str:
    key = kind + ":" + ",".join(f"{k}={c[k]}" for k in sorted(c))
    return key + (f"@{base}" if base else "")
