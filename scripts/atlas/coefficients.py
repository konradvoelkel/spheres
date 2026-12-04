"""The coefficients view (SPEC §13.15): what the explorer may compute from an integral value.

The grid can show the groups with other coefficients: ⊗ℚ, ⊗ℤ_(p), ⊗ℤ_p (p-completion) and with the
characteristic of the base inverted. The atlas computes such a value only from an integral value
that is a finitely generated abelian group given explicitly (ℤ, ℤ/n, sums, cell symbols resolved to
such groups); everything else (GW(k), K^MW_n(k), extensions, `?`) gets no computed value.

Here, the Python half: the structured form of a value that the browser computes from
(`fg_form`, shipped in the bundle), the characteristic a base fixes (`characteristic`), and the
inversion of that characteristic (`invert_char`), which W068 uses for values with the
characteristic inverted. The display arithmetic for every view is `web/assets/coef.js`; both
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
    c = base.get("characteristic")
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
    group; None for anything else (opaque or unknown summands, ℓ-adic parts)."""
    if not nf.concrete or nf.lrank or nf.ltorsion:
        return None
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
