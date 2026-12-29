"""The coefficients view (SPEC §13.15): what the explorer may compute from an integral value.

The grid can show the groups with other coefficients: ⊗ℚ, ⊗ℤ_(p), ⊗ℤ_p (p-completion) and with the
characteristic of the base inverted. The atlas computes such a value only from an integral value
that is a finitely generated abelian group given explicitly (ℤ, ℤ/n, sums, cell symbols resolved to
such groups); everything else (GW(k), K^MW_n(k), extensions, `?`) gets no computed value.

Here, the Python half: the structured form of a value that the browser computes from
(`fg_form`, shipped in the bundle), the characteristic a base fixes (`characteristic`), and the
inversion of that characteristic (`invert_char`), which W068 uses for values with the
characteristic inverted, and `localize_nf`, which brings an integral value to any localization of
SPEC §13.11 (completion, inversion, rationalization): W068, transport along a map rule that holds
after localization (§13.19) and direct sums (§2.4.2) share it. The display arithmetic for every view is `web/assets/coef.js`; both
follow the cases in `tests/fixtures/coefficients.json`.
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from typing import Any

import deal

from . import terms as T

# [rank, torsion prime powers] or [rank, torsion prime powers, primes of the Z_p summands]
FG = list[Any]


@dataclass(frozen=True)
class Char:
    """The characteristic of a base as far as the base fixes it: `exact` 1 (the exponential
    characteristic of characteristic 0) or a prime; or `exact` None and an unknown prime p with
    p >= `at_least` (finite fields of odd characteristic: 3; Spec Z_(p), p > 5: 7)."""

    exact: int | None = None
    at_least: int | None = None

    def __post_init__(self) -> None:
        if (self.exact is None) == (self.at_least is None):
            raise deal.InvContractError("exactly one of exact and at_least")
        if (
            self.exact is not None
            and self.exact != 1
            and not T.is_prime(self.exact)
        ):
            raise deal.InvContractError(f"characteristic {self.exact}")


def characteristic(base: Mapping[str, Any]) -> Char | None:
    """The base's `characteristic` field (0, a prime, or {at_least: n}); None where the base
    does not fix it (a perfect field, Spec Z, the topological bases)."""
    return char_of(base.get("characteristic"))


def char_of(c: int | Mapping[str, Any] | None) -> Char | None:
    """The same of the field itself."""
    if c is None:
        return None
    if isinstance(c, Mapping):
        return Char(at_least=int(c["at_least"]))
    if int(c) == 0:
        return Char(exact=1)
    return Char(exact=int(c)) if T.is_prime(int(c)) else None  # else E034


def _prime_of(q: int) -> int:
    """The prime of a prime power."""
    p = 2
    while q % p:
        p += 1
    return p


@deal.pre(lambda nf: T.nf_ok(nf))
@deal.ensure(lambda nf, result: result is None or len(result) in (2, 3))
def fg_form(nf: T.NF) -> FG | None:
    """[rank, torsion] (plus [primes of Z_p summands] if any) of an explicit finitely generated
    group; [rank, []] of a rationalized value Q^rank (SPEC §13.20); None for anything else
    (opaque or unknown summands, ℓ-adic parts, Q beside Z, Z/n or Z_p)."""
    if not nf.concrete or nf.lrank or nf.ltorsion:
        return None
    if nf.qrank:
        if nf.rank or nf.torsion or nf.padic:
            return None
        return [nf.qrank, []]
    out: FG = [nf.rank, list(nf.torsion)]
    if nf.padic:
        out.append(list(nf.padic))
    return out


@deal.pre(lambda nf, ch: T.nf_ok(nf))
@deal.post(lambda r: r is None or T.nf_ok(r))
def invert_char(nf: T.NF, ch: Char) -> T.NF | None:
    """The group ⊗ ℤ[1/p], p the characteristic, of an explicit integral group: the free rank
    stays (ℤ[1/p] is written ℤ in a value with the characteristic inverted), the p-primary
    torsion vanishes. None where that depends on the unknown p (a torsion prime >= at_least) or
    the group is not explicit and integral."""
    if not nf.concrete or not nf.integral:
        return None
    if ch.exact is not None:
        keep = tuple(q for q in nf.torsion if ch.exact == 1 or q % ch.exact)
        return T.NF(rank=nf.rank, torsion=keep)
    assert ch.at_least is not None
    if any(_prime_of(q) >= ch.at_least for q in nf.torsion):
        return None
    return T.NF(rank=nf.rank, torsion=nf.torsion)


def loc_key(loc: Mapping[str, Any] | None) -> tuple[Any, ...] | None:
    """What makes two localizations the same: kind, place, and whether η is completed too (SPEC §13.29).
    None for an integral value. The note does not count."""
    if not loc:
        return None
    at = loc.get("at")
    return (
        loc.get("kind"),
        tuple(at) if isinstance(at, list) else at,
        bool(loc.get("eta")),
    )


def _same(a: Mapping[str, Any] | None, b: Mapping[str, Any] | None) -> bool:
    return loc_key(a) == loc_key(b)


@deal.pre(lambda nf, to, frm=None, char=None: T.nf_ok(nf))
@deal.post(lambda r: r is None or T.nf_ok(r))
@deal.ensure(
    lambda nf, to, frm=None, char=None, result=None: (
        not _same(frm, to) or result == nf
    )
)
def localize_nf(
    nf: T.NF,
    to: Mapping[str, Any] | None,
    frm: Mapping[str, Any] | None = None,
    char: Char | None = None,
) -> T.NF | None:
    """A value's normal form, written at the localization `frm` (None: integral), brought to the
    localization `to` (SPEC §13.11): unchanged where the two agree; from an integral value,
    completed at p (`T.localize`), with the characteristic inverted (`invert_char`, given the
    base's characteristic `char`), with fixed primes inverted (`T.invert`, SPEC §13.41) or rationalized (`T.rationalize`). None where that is not
    determined: another localization to start from, opaque summands, an inversion without a
    characteristic, `to` integral, or `to` a completion at ℓ and η: the atlas does not compute the
    (ℓ,η)-completion of an integral group (SPEC §13.29)."""
    if _same(frm, to):
        return nf
    if frm or not to:
        return None
    kind = to.get("kind")
    if kind == "completion" and to.get("eta"):
        return None
    if kind == "completion":
        return T.localize(nf, int(to["at"]))
    if kind == "inversion":
        primes = T.inverted_primes(to)
        if primes is not None:
            return T.invert(nf, primes)
        return invert_char(nf, char) if char is not None else None
    if kind == "rationalization":
        return T.rationalize(nf)
    return None
