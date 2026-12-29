"""What the typed domain, the engine and the checks share about values: the levels of an atlas kind, the vocabulary of
terms, and the templates of a family's value (SPEC §15.2, §2.3)."""

from __future__ import annotations

import re
from typing import Any

from . import terms as T
from .expr import compile_expr

# map-rule and implication properties that may hold only after localization (SPEC §13.19)
LOCALIZABLE_PROPS = ("iso", "injective", "surjective", "split_surjective")
MOTIVIC_KINDS = {
    "motivic_unstable",
    "motivic_stable",
    "eta_periodic",
    "motivic_sl",
    "motivic_sp",
    "motivic_spin",
    "motivic_exceptional",
    "motivic_spectra",
}

TEMPLATE = re.compile(r"@\{([^{}]*)\}")


def fill_template(text: str, env: dict[str, int]) -> str:
    """Replace @{expr} by the integer value of expr over env (family parameters)."""
    return TEMPLATE.sub(
        lambda m: str(compile_expr(m.group(1), set(env))(env)), text
    )


def template_exprs(text: str) -> list[str]:
    return TEMPLATE.findall(text or "")


BOUND_KEYS = ("contains", "surjects_onto")


def bounds_texts(
    value: dict[str, Any],
) -> list[tuple[tuple[str | int, ...], str]]:
    """The texts of a value's bounds with their paths inside `value` (templates may be among them)."""
    b = value.get("bounds") or {}
    out: list[tuple[tuple[str | int, ...], str]] = [
        (("bounds", k, i), str(x))
        for k in BOUND_KEYS
        for i, x in enumerate(b.get(k) or [])
    ]
    if b.get("note"):
        out.append((("bounds", "note"), str(b["note"])))
    return out


def levels_of(kind: str) -> tuple[str, ...]:
    return ("sheaf", "sections") if kind in MOTIVIC_KINDS else ("sections",)


def vocabulary(
    sheaves: dict[str, dict[str, Any]], symbols: dict[str, dict[str, Any]]
) -> T.Vocabulary:
    """Term symbols: the sheaves (with their normalize rules) and `vocabularies.symbols`.

    A symbol whose patterns are broken is left out here; the validator reports it (E053).
    """
    syms: dict[str, T.Symbol] = {}
    rules: dict[str, tuple[tuple[str, str], ...]] = {}
    for sid, sh in sheaves.items():
        if sh.get("constant"):
            continue  # the constant sheaf Z is the built-in Z
        try:
            syms[sid] = T.make_symbol(sid, sh["plain"], sh["latex"], "sheaf")
        except (T.TermError, KeyError):
            continue
        rules[sid] = tuple(
            (str(r["when"]), str(r["to"]))
            for r in sh.get("normalize", []) or []
        )
    for sid, sy in symbols.items():
        try:
            syms[sid] = T.make_symbol(
                sid, sy["plain"], sy["latex"], sy.get("role", "group")
            )
        except (T.TermError, KeyError):
            continue
    return T.Vocabulary(syms, rules)
