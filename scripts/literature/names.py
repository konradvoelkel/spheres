"""Names, titles, ids and quotes: one normal form for the spellings of arXiv, bibliographies and extracted text."""

from __future__ import annotations

import re
import unicodedata
from typing import Any

FOLD = str.maketrans(
    {
        "ø": "o",
        "Ø": "O",
        "æ": "ae",
        "Æ": "Ae",
        "ß": "ss",
        "đ": "d",
        "ł": "l",
        "Ł": "L",
        "ı": "i",
        "ð": "d",
        "þ": "th",
    }
)
PARTICLES = {
    "van",
    "von",
    "de",
    "der",
    "den",
    "del",
    "della",
    "di",
    "da",
    "du",
    "la",
    "le",
    "dos",
    "das",
    "ten",
    "ter",
}


def fold(s: str) -> str:
    s = unicodedata.normalize("NFKD", s.translate(FOLD))
    return "".join(c for c in s if not unicodedata.combining(c))


def split_name(name: str) -> tuple[str, str]:
    """('Given names', 'Surname') from 'Given Surname', 'G. Surname' or 'Surname, Given'."""
    name = " ".join(name.replace("~", " ").split())
    if "," in name:
        sur, given = (x.strip() for x in name.split(",", 1))
        return given, sur
    parts = name.split(" ")
    if len(parts) == 1:
        return "", parts[0]
    i = len(parts) - 1
    while i > 1 and parts[i - 1].lower() in PARTICLES:
        i -= 1
    return " ".join(parts[:i]), " ".join(parts[i:])


def author_slug(name: str) -> str:
    given, sur = split_name(name)
    sur = re.sub(r"[^a-z]+", "", fold(sur).lower())
    ini = re.sub(r"[^a-z]", "", fold(given).lower())[:1]
    return f"{sur}-{ini}" if ini else sur


def arxiv_query_for(name: str) -> str:
    given, sur = split_name(name)
    return f'"{sur}, {given}"' if given else f'"{sur}"'


GREEK = {
    "α": "alpha", "β": "beta", "γ": "gamma", "δ": "delta", "ε": "epsilon", "ζ": "zeta",
    "η": "eta", "θ": "theta", "κ": "kappa", "λ": "lambda", "μ": "mu", "ν": "nu", "ξ": "xi",
    "π": "pi", "ρ": "rho", "σ": "sigma", "τ": "tau", "φ": "phi", "χ": "chi", "ψ": "psi",
    "ω": "omega", "Γ": "Gamma", "Δ": "Delta", "Θ": "Theta", "Λ": "Lambda", "Π": "Pi",
    "Σ": "Sigma", "Φ": "Phi", "Ψ": "Psi", "Ω": "Omega",
}  # fmt: skip
_TEX_FONT = re.compile(
    r"\\(?:mathbb|mathrm|mathcal|mathbf|mathit|mathsf|mathfrak|operatorname|text|textrm|textbf|textit|emph|bf|rm|it)\b\s*"
)


def title_key(title: str) -> str:
    """A title for matching: LaTeX and Unicode spellings of one title give one key, so arXiv's
    `$\\mathbb{R}$-motivic $v_1$-periodic` matches a reference list's `R-motivic v1-periodic`, and
    `$\\eta$`, `$η$` and `eta` agree."""
    t = "".join(GREEK.get(ch, ch) for ch in title)
    t = _TEX_FONT.sub("", t)
    t = re.sub(r"\\([A-Za-z]+)", r"\1", t)  # \eta -> eta
    t = re.sub(r"[$_^{}]", "", t)  # v_1 -> v1, A^1 -> A1, {R} -> R
    t = re.sub(
        r"(?<=\w)[-\u2010\u2011](?=\w)", "", t
    )  # non-existence = nonexistence, eta-inverted = η-inverted
    return " ".join(re.sub(r"[^a-z0-9]+", " ", fold(t).lower()).split())


def paper_id_for(
    arxiv: str | None,
    title: str = "",
    authors: list[str] | None = None,
    year: Any = None,
) -> str:
    if arxiv:
        return "arxiv-" + arxiv.replace("/", "_")
    sur = author_slug(authors[0]).split("-")[0] if authors else "anon"
    words = title_key(title).split()[:6]
    return f"ref-{sur}-{year or 'nd'}-" + "-".join(words)[:60].rstrip("-")


def norm_text(s: str) -> str:
    s = unicodedata.normalize("NFKC", s)
    s = re.sub(r"-\s*\n\s*", "", s)  # hyphenation at line ends
    s = (
        s.replace("’", "'")
        .replace("‘", "'")
        .replace("“", '"')
        .replace("”", '"')
    )
    s = s.replace("–", "-").replace("—", "-").replace("−", "-")
    return " ".join(s.split()).lower()


def anchor_quote(text: str, quote: str) -> int | None:
    """PDF page (1-based) where the quote occurs in the extracted text, or None. '...' splits the
    quote into fragments that must occur in order, each within 3000 characters of the last."""
    pages = text.split("\f")
    starts, pos = [], 0
    flat_parts = []
    for p in pages:
        n = norm_text(p)
        starts.append(pos)
        flat_parts.append(n)
        pos += len(n) + 1
    flat = " ".join(flat_parts)
    frags = [
        norm_text(f)
        for f in re.split(r"\.\.\.|…|\[\.\.\.\]", quote)
        if norm_text(f)
    ]
    if not frags or sum(len(f) for f in frags) < 20:
        return None
    i = 0
    while True:
        first = flat.find(frags[0], i)
        if first < 0:
            return None
        at, ok = first + len(frags[0]), True
        for f in frags[1:]:
            j = flat.find(f, at)
            if j < 0 or j - at > 3000:
                ok = False
                break
            at = j + len(f)
        if ok:
            return max(k for k, s in enumerate(starts) if s <= first) + 1
        i = first + 1


def norm_arxiv(a: Any) -> str:
    """'arXiv:1407.8418v3' -> '1407.8418'; '' for no id."""
    s = str(a or "").strip()
    s = re.sub(r"^arxiv:\s*", "", s, flags=re.IGNORECASE)
    return re.sub(r"v\d+$", "", s)


def same_work(p: dict[str, Any], r: dict[str, Any]) -> bool:
    """A journal title that extends the arXiv title (or the other way round), by the same first author:
    'Smooth models of motivic spheres' and '... and the clutching construction'. At least three words in
    common, on a word boundary. When both records list two or more authors, the surnames must agree as sets:
    'Topological modular forms' (Douglas, Francis, Henriques, Hill; the book) is not '... and conformal nets'
    (Douglas, Henriques). A record with a single author (often a bibliography's first author only) is
    compared by that author alone."""
    a, b = sorted(
        (title_key(p.get("title") or ""), title_key(r.get("title") or "")),
        key=len,
    )
    if len(a.split()) < 3 or not (b == a or b.startswith(a + " ")):
        return False
    pa, ra = p.get("authors") or [], r.get("authors") or []
    if not pa or not ra:
        return False

    def sur(name: str) -> str:
        return fold(split_name(name)[1]).lower()

    if sur(pa[0]) != sur(ra[0]):
        return False
    if len(pa) > 1 and len(ra) > 1:
        return {sur(x) for x in pa} == {sur(x) for x in ra}
    return True
