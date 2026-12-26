"""The atlas's prose (Markdown with TeX formulas) as LaTeX, for `scripts/paper.py`."""

from __future__ import annotations

import re
from collections.abc import Container

SYMBOLS = {
    "≥": r"\geq ", "≤": r"\leq ", "≠": r"\neq ", "≅": r"\cong ", "≃": r"\simeq ",
    "≡": r"\equiv ", "→": r"\to ", "↦": r"\mapsto ", "⊕": r"\oplus ", "⊗": r"\otimes ",
    "∧": r"\wedge ", "∖": r"\smallsetminus ", "∞": r"\infty ", "∈": r"\in ", "×": r"\times ",
    "·": r"\cdot ", "∘": r"\circ ", "−": "-", "±": r"\pm ", "∪": r"\cup ", "⊂": r"\subset ",
    "′": "'", "″": "''", "ᵐ": "^m", "⁻": "^-", "²": "^2", "³": "^3", "¹": "^1", "⁴": "^4", "⁰": "^0",
    "₀": "_0", "₁": "_1", "₂": "_2", "₃": "_3", "₄": "_4", "₆": "_6", "₇": "_7", "₈": "_8", "ₙ": "_n", "∗": "*",
    "ℤ": r"\mathbb{Z}", "ℝ": r"\mathbb{R}", "ℂ": r"\mathbb{C}", "ℚ": r"\mathbb{Q}", "ℙ": r"\mathbb{P}",
    "𝔸": r"\mathbb{A}", "𝔾": r"\mathbb{G}", "𝔽": r"\mathbb{F}", "𝒜": r"\mathcal{A}", "𝟙": r"\mathbb{1}",
    "∂": r"\partial ", "√": r"\sqrt{}", "∑": r"\sum ", "∐": r"\coprod ", "ℓ": r"\ell ", "…": r"\dots ",
    "⟨": r"\langle ", "⟩": r"\rangle ", "∩": r"\cap ", "⁵": "^5", "⁶": "^6", "₅": "_5", "₉": "_9", "∼": r"\sim ",
    "≪": r"\ll ", "≫": r"\gg ", "↪": r"\hookrightarrow ", "↠": r"\twoheadrightarrow ", "⋆": r"\star ",
    "₍": "_(", "₎": ")", "⁎": "*", "≈": r"\approx ", "∅": r"\emptyset ", "ᵢ": "_i", "ₖ": "_k", "ᵏ": "^k", "ⁿ": "^n",
    "̄": "", "̂": "",
}  # fmt: skip
GREEK = dict(
    zip(
        "αβγδεζηθικλμνξπρστυφχψωΓΔΘΛΞΠΣΦΨΩϕϵ",
        [
            r"alpha",
            r"beta",
            r"gamma",
            r"delta",
            r"varepsilon",
            r"zeta",
            r"eta",
            r"theta",
            r"iota",
            r"kappa",
            r"lambda",
            r"mu",
            r"nu",
            r"xi",
            r"pi",
            r"rho",
            r"sigma",
            r"tau",
            r"upsilon",
            r"varphi",
            r"chi",
            r"psi",
            r"omega",
            r"Gamma",
            r"Delta",
            r"Theta",
            r"Lambda",
            r"Xi",
            r"Pi",
            r"Sigma",
            r"Phi",
            r"Psi",
            r"Omega",
            r"phi",
            r"epsilon",
        ],
        strict=True,
    )
)
SYMBOLS |= {k: rf"\{v} " for k, v in GREEK.items()}
SPECIAL = {
    "%": r"\%", "&": r"\&", "#": r"\#", "_": r"\_", "^": r"\^{}", "~": r"\textasciitilde{}",
    "{": r"\{", "}": r"\}", "\\": r"\textbackslash{}", "$": r"\$",
}  # fmt: skip

TOKEN = re.compile(
    r"(?P<math>\$[^$]+\$)|`(?P<code>[^`]+)`|\*\*(?P<bold>.+?)\*\*"
    r"|\[(?P<link>[^\]]+)\]\((?P<url>[^)]+)\)"
)


def text(source: str, nodes: Container[str], items: Container[str]) -> str:
    """One paragraph of the atlas's prose; an id in backticks becomes a link to the index."""
    out, last = [], 0
    for m in TOKEN.finditer(source):
        out.append(plain(source[last : m.start()]))
        last = m.end()
        if m["math"]:
            out.append(math(m["math"]))
        elif m["code"]:
            code = plain(m["code"])
            out.append(
                rf"\atlasid{{{code}}}"
                if m["code"] in items
                else rf"\texttt{{{code}}}"
            )
        elif m["bold"]:
            out.append(rf"\textbf{{{text(m['bold'], nodes, items)}}}")
        else:
            out.append(text(m["link"], nodes, items))
    out.append(plain(source[last:]))
    return re.sub(r"\s*\n\s*", " ", "".join(out)).strip()


def math(s: str) -> str:
    return "".join(SYMBOLS.get(ch, ch) for ch in s)


def plain(s: str) -> str:
    """Text without markup. Symbols that the text font lacks are set as formulas."""
    return "".join(
        f"${{}}{SYMBOLS[ch]}$" if ch in SYMBOLS else SPECIAL.get(ch, ch)
        for ch in s
    )
