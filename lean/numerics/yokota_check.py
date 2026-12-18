"""Numerical check of the formulas of `AtlasOfSpheres/Theory/Groups/ExceptionalGroups.lean` for E₇ and E₈.

The Lean file transcribes formulas of I. Yokota, *Exceptional Lie groups* (arXiv:0902.0431v1): the cross
product `P × Q` of Freudenthal's space (§4.1), the bracket of `𝔢₈^ℂ` (Theorem 5.1.1) and its Hermitian form
(§5.5). Lean checks only special cases of the identities behind them. This script evaluates the same
formulas on random elements in double precision and prints the errors of the identities, each next to
the size of the terms: Yokota's Lemma 4.1.1, the Jacobi identity, the dimension 133 of the span of the
`P × Q`, that `τλ̃` is an automorphism, and that the Hermitian form is positive and invariant under the
fixed points of `τλ̃`.

numpy is not a dependency of the project:

    uv run --with numpy python lean/numerics/yokota_check.py
"""

from __future__ import annotations

import numpy as np

RNG = np.random.default_rng(1)


def _quaternion_table() -> np.ndarray:
    t = np.zeros((4, 4, 4))
    for a, b, c, s in [
        (0, 0, 0, 1), (0, 1, 1, 1), (0, 2, 2, 1), (0, 3, 3, 1),
        (1, 0, 1, 1), (1, 1, 0, -1), (1, 2, 3, 1), (1, 3, 2, -1),
        (2, 0, 2, 1), (2, 1, 3, -1), (2, 2, 0, -1), (2, 3, 1, 1),
        (3, 0, 3, 1), (3, 1, 2, 1), (3, 2, 1, -1), (3, 3, 0, -1),
    ]:  # fmt: skip
        t[a, b, c] = s
    return t


def _octonion_table() -> np.ndarray:
    """The Cayley–Dickson double of the quaternions: (a, b)(c, d) = (ac − d̄b, da + bc̄)."""
    q = _quaternion_table()
    conj = np.diag([1.0, -1, -1, -1])
    t = np.zeros((8, 8, 8))
    t[:4, :4, :4] = q  # ac
    t[4:, 4:, :4] = -np.einsum("dD,Dbk->bdk", conj, q)  # −d̄b, indexed (b, d)
    t[:4, 4:, 4:] = np.einsum("dak->adk", q)  # da, indexed (a, d)
    t[4:, :4, 4:] = np.einsum("cC,bCk->bck", conj, q)  # bc̄
    return t


OCT = _octonion_table()
OCT_CONJ = np.diag([1.0, -1, -1, -1, -1, -1, -1, -1])
I56 = np.eye(56, dtype=complex)


def herm(diag: np.ndarray, off: np.ndarray) -> np.ndarray:
    """The Hermitian 3 × 3 matrix over the complex octonions with diagonal `diag` and x₁, x₂, x₃ at the
    places (2, 3), (3, 1), (1, 2)."""
    a = np.zeros((3, 3, 8), complex)
    for i in range(3):
        a[i, i, 0] = diag[i]
    for i, (r, c) in enumerate([(1, 2), (2, 0), (0, 1)]):
        a[r, c] = off[i]
        a[c, r] = OCT_CONJ @ off[i]
    return a


ONE = herm(np.ones(3), np.zeros((3, 8)))


def jordan(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    ab = np.einsum("abi,bcj,ijk->ack", a, b, OCT)
    ba = np.einsum("abi,bcj,ijk->ack", b, a, OCT)
    return (ab + ba) / 2


def tr(a: np.ndarray) -> complex:
    return a[0, 0, 0] + a[1, 1, 0] + a[2, 2, 0]


def form(a: np.ndarray, b: np.ndarray) -> complex:
    return tr(jordan(a, b))


def cross(x: np.ndarray, y: np.ndarray) -> np.ndarray:
    """Freudenthal's multiplication X × Y (`albertCross`)."""
    return (
        2 * jordan(x, y)
        - tr(x) * y
        - tr(y) * x
        + (tr(x) * tr(y) - form(x, y)) * ONE
    ) / 2


def vee(a: np.ndarray, b: np.ndarray, x: np.ndarray) -> np.ndarray:
    """(A ∨ B) X (`albertVee`)."""
    return form(b, x) * a / 2 + form(a, b) * x / 6 - 2 * cross(b, cross(a, x))


def flat_j(a: np.ndarray) -> np.ndarray:
    return np.concatenate(
        [[a[0, 0, 0], a[1, 1, 0], a[2, 2, 0]], a[1, 2], a[2, 0], a[0, 1]]
    )


def flat(p: tuple) -> np.ndarray:
    return np.concatenate([flat_j(p[0]), flat_j(p[1]), [p[2], p[3]]])


def unflat(v: np.ndarray) -> tuple:
    def j(w: np.ndarray) -> np.ndarray:
        return herm(w[:3], w[3:].reshape(3, 8))

    return (j(v[:27]), j(v[27:54]), v[54], v[55])


def fcross(p: np.ndarray, q: np.ndarray, r: np.ndarray) -> np.ndarray:
    """(P × Q) R (`freudenthalCross`), on vectors of ℂ⁵⁶."""
    (x, y, xi, eta), (z, w, ze, om), (u, v, a, b) = (
        unflat(p),
        unflat(q),
        unflat(r),
    )
    ca = -(2 * cross(y, w) - xi * z - ze * x) / 4
    cb = (2 * cross(x, z) - eta * w - om * y) / 4
    nu = (form(x, w) + form(z, y) - 3 * (xi * om + ze * eta)) / 8
    phi_u = -(vee(x, w, u) + vee(z, y, u)) / 2
    phit_v = -(vee(w, x, v) + vee(y, z, v)) / 2
    return flat(
        (
            phi_u - nu * u / 3 + 2 * cross(cb, v) + b * ca,
            2 * cross(ca, u) - phit_v + nu * v / 3 + a * cb,
            form(ca, v) + nu * a,
            form(cb, u) - nu * b,
        )
    )


def skew(p: np.ndarray, q: np.ndarray) -> complex:
    """{P, Q} (`freudenthalSkew`)."""
    (x, y, xi, eta), (z, w, ze, om) = unflat(p), unflat(q)
    return form(x, w) - form(z, y) + xi * om - ze * eta


def hermitian(p: np.ndarray, q: np.ndarray) -> complex:
    """⟨P, Q⟩ (`freudenthalHermitian`)."""
    (x, y, xi, eta), (z, w, ze, om) = unflat(p), unflat(q)
    return (
        form(np.conj(x), z)
        + form(np.conj(y), w)
        + np.conj(xi) * ze
        + np.conj(eta) * om
    )


def cross_matrix(p: np.ndarray, q: np.ndarray) -> np.ndarray:
    return np.stack([fcross(p, q, I56[j]) for j in range(56)], axis=1)


def lam(v: np.ndarray) -> np.ndarray:
    x, y, xi, eta = unflat(v)
    return flat((y, -x, eta, -xi))


LAMBDA = np.stack([lam(I56[j]) for j in range(56)], axis=1)


def kappa(v: np.ndarray) -> np.ndarray:
    """τλ (`freudenthalKappa`)."""
    return LAMBDA @ np.conj(v)


def kappa_conj(f: np.ndarray) -> np.ndarray:
    """τλ Φ (τλ)⁻¹."""
    return -LAMBDA @ np.conj(f) @ LAMBDA


def bracket(r1: tuple, r2: tuple) -> tuple:
    """The bracket of 𝔢₈^ℂ (`e8Bracket`)."""
    f1, p1, q1, a1, s1, t1 = r1
    f2, p2, q2, a2, s2, t2 = r2
    return (
        f1 @ f2 - f2 @ f1 + cross_matrix(p1, q2) - cross_matrix(p2, q1),
        f1 @ p2 - f2 @ p1 + a1 * p2 - a2 * p1 + s1 * q2 - s2 * q1,
        f1 @ q2 - f2 @ q1 - a1 * q2 + a2 * q1 + t1 * p2 - t2 * p1,
        -skew(p1, q2) / 8 + skew(p2, q1) / 8 + s1 * t2 - s2 * t1,
        skew(p1, p2) / 4 + 2 * a1 * s2 - 2 * a2 * s1,
        -skew(q1, q2) / 4 - 2 * a1 * t2 + 2 * a2 * t1,
    )


def sigma(r: tuple) -> tuple:
    """τλ̃, whose fixed points are the compact real form."""
    f, p, q, a, s, t = r
    return (
        kappa_conj(f),
        kappa(q),
        -kappa(p),
        -np.conj(a),
        -np.conj(t),
        -np.conj(s),
    )


def e8_hermitian(r1: tuple, r2: tuple) -> complex:
    """⟨R₁, R₂⟩ (`e8Hermitian`)."""
    f1, p1, q1, a1, s1, t1 = r1
    f2, p2, q2, a2, s2, t2 = r2
    return (
        -np.trace(kappa_conj(f1) @ f2) / 3
        + hermitian(p1, p2)
        + hermitian(q1, q2)
        + 8 * np.conj(a1) * a2
        + 4 * np.conj(s1) * s2
        + 4 * np.conj(t1) * t2
    )


def form8(r1: tuple, r2: tuple) -> complex:
    """(R₁, R₂)₈, with −4 s₁t₂ (the Definition on p. 159 prints −s₁t₂; Theorem 5.3.2 has the 4)."""
    f1, p1, q1, a1, s1, t1 = r1
    f2, p2, q2, a2, s2, t2 = r2
    return (
        -np.trace(f1 @ f2) / 3
        - skew(q1, p2)
        + skew(p1, q2)
        - 8 * a1 * a2
        - 4 * t1 * s2
        - 4 * s1 * t2
    )


def combine(*terms: tuple) -> tuple:
    out = [0 * x for x in terms[0][1]]
    for c, r in terms:
        out = [o + c * x for o, x in zip(out, r, strict=True)]
    return tuple(out)


def size(r: tuple | np.ndarray) -> float:
    parts = r if isinstance(r, tuple) else (r,)
    return max(float(np.abs(np.asarray(x)).max()) for x in parts)


def rvec() -> np.ndarray:
    return RNG.normal(size=56) + 1j * RNG.normal(size=56)


def rnum() -> complex:
    return complex(*RNG.normal(size=2))


def relement() -> tuple:
    f = sum(rnum() * cross_matrix(rvec(), rvec()) for _ in range(3))
    return (f, rvec(), rvec(), rnum(), rnum(), rnum())


def report(name: str, error: float, scale: float) -> None:
    print(f"{name:<58} error {error:.1e}  (terms of size {scale:.1e})")
    assert error < 1e-9 * max(scale, 1.0), name


def check_e7() -> None:
    p, q, r = rvec(), rvec(), rvec()
    x = unflat(p)[0]
    report(
        "Hamilton–Cayley: (X × X) ∘ X = det X",
        size(jordan(cross(x, x), x) - form(x, cross(x, x)) / 3 * ONE),
        size(jordan(cross(x, x), x)),
    )
    pq = fcross(p, q, r)
    report(
        "Lemma 4.1.1 (1): P × Q = Q × P", size(pq - fcross(q, p, r)), size(pq)
    )
    report(
        "Lemma 4.1.1 (2): (P × Q)P − (P × P)Q + ⅜{P, Q}P = 0",
        size(fcross(p, q, p) - fcross(p, p, q) + 3 / 8 * skew(p, q) * p),
        size(fcross(p, q, p)),
    )
    report(
        "Lemma 4.1.1 (3)",
        size(
            fcross(p, r, q)
            - fcross(q, r, p)
            + skew(q, r) / 8 * p
            - skew(p, r) / 8 * q
            - skew(p, q) / 4 * r
        ),
        size(fcross(p, r, q)),
    )
    xs, ws, u, v = (unflat(rvec())[0] for _ in range(4))
    report(
        "the transpose of X ∨ W is W ∨ X",
        abs(form(vee(ws, xs, v), u) - form(v, vee(xs, ws, u))),
        abs(form(vee(ws, xs, v), u)),
    )
    report(
        "⟨P, Q⟩ = {τλP, Q}",
        abs(hermitian(p, q) - skew(kappa(p), q)),
        abs(hermitian(p, q)),
    )
    m = np.stack([cross_matrix(rvec(), rvec()).ravel() for _ in range(150)])
    sv = np.linalg.svd(m, compute_uv=False)
    rank = int((sv > 1e-9 * sv[0]).sum())
    print(f"the P × Q span a space of dimension {rank}")
    assert rank == 133


def check_e8() -> None:
    r1, r2, r3 = relement(), relement(), relement()
    jacobi = combine(
        (1, bracket(r1, bracket(r2, r3))),
        (1, bracket(r2, bracket(r3, r1))),
        (1, bracket(r3, bracket(r1, r2))),
    )
    report(
        "the Jacobi identity", size(jacobi), size(bracket(r1, bracket(r2, r3)))
    )
    b12 = bracket(r1, r2)
    report(
        "τλ̃ is an automorphism of the bracket",
        size(combine((1, sigma(b12)), (-1, bracket(sigma(r1), sigma(r2))))),
        size(b12),
    )
    report(
        "τλ̃ is an involution",
        size(combine((1, sigma(sigma(r1))), (-1, r1))),
        size(r1),
    )
    report(
        "(·, ·)₈ is invariant",
        abs(form8(bracket(r3, r1), r2) + form8(r1, bracket(r3, r2))),
        abs(form8(bracket(r3, r1), r2)),
    )
    report(
        "⟨R₁, R₂⟩ = (τλ̃R₁, R₂)₈",
        abs(e8_hermitian(r1, r2) - form8(sigma(r1), r2)),
        abs(e8_hermitian(r1, r2)),
    )
    fixed = combine((1, r3), (1, sigma(r3)))
    report(
        "⟨·, ·⟩ is invariant under the fixed points of τλ̃",
        abs(
            e8_hermitian(bracket(fixed, r1), r2)
            + e8_hermitian(r1, bracket(fixed, r2))
        ),
        abs(e8_hermitian(bracket(fixed, r1), r2)),
    )
    for r in (r1, r2, r3):
        h = e8_hermitian(r, r)
        assert h.real > 0, h
        assert abs(h.imag) < 1e-9 * h.real, h
        hf = -np.trace(kappa_conj(r[0]) @ r[0]) / 3
        assert hf.real > 0, hf
    print("⟨R, R⟩ > 0, and its part on 𝔢₇^ℂ is positive")


if __name__ == "__main__":
    check_e7()
    check_e8()
    print("all checks passed")
