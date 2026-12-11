#!/usr/bin/env python3
"""Principal-prime certificates proving that `𝓞 ℚ(ζ_p)` is a PID (Marcus `X6`, p = 17, 19).

Mathlib's Minkowski criterion `isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_
mem_primesOver_of_mem_Icc` reduces "ℤ[ζ_p] is a PID" to: for every rational prime `q` below the
Minkowski floor, either every prime over `q` has norm `q ^ f > ⌊M⌋` (f the order of `q` mod p), or
one prime over `q` is principal. For the primes that need a certificate this tool finds a
generator and writes the certificate as Lean source. A certificate is a handful of identities in
`ℤ[ζ_p]` that Lean re-checks, so nothing computed here has to be trusted.

Usage (from books/marcus-number-fields/):
    python3 -I tools/cyclotomic_pid.py table --p 17
    python3 -I tools/cyclotomic_pid.py search --p 17 --out FILE.json [--seed S] [--radii 3,5,7]
    python3 -I tools/cyclotomic_pid.py emit --p 17 --certs FILE.json --out FILE.lean

`table` prints the Minkowski floor and the primes needing a certificate, by inertia degree.
`search` finds, for each such prime `q`, a generator of one prime over `q`. `emit` writes the
Lean module with the certificates (`Marcus/Ch1/CyclotomicSeventeenCertificates.lean`, etc.).
Only Python's standard library and NumPy are used; nothing is installed.

How a generator is found. Write `θ` for the image of `ζ_p` in `𝓞`. A prime over `q` of inertia
degree `f` is `P = (q, G(θ))` with `G` a monic irreducible factor of `Φ_p mod q`; as a lattice,
`P = {a ∈ ℤ[X], deg a < p - 1 : G ∣ a in 𝔽_q[X]}`. A generator is an `a` in that lattice with
`|N a(θ)| = q ^ f`. It is found by meet-in-the-middle: split `a = a' + X^k a''` (k = (p-1)/2)
and impose the linear condition `a'(ρ) = -ρ^k a''(ρ)` in `𝔽_{q^f} = 𝔽_q[X]/(h)`, `ρ` a root of
`G`. All vectors of each half with squared length ≤ s are enumerated (s grows until a generator
appears); matching pairs are elements of `P`; their norms are screened in floating point (an
FFT of the coefficient vector gives all conjugates) and then computed exactly.

A certificate (Lean re-proves every line):
* `f = 1`: `G = X - r`, `a(r) ≡ 0 (q)`, `q = a(θ) c(θ)`, `θ - r = a(θ) d(θ)`.
* `f > 1`: `G` is irreducible mod `q` (Lean: its degree is the order of `q` mod `p`, and an
  irreducible factor of `Φ_p mod q` cannot have smaller degree) and `G H = Φ_p - q R`,
  `a = c₁ q + c₂ G` in `ℤ[X]`, `q = a(θ) c(θ)`, `G(θ) = a(θ) d(θ)`.
In both cases `P = (q, G(θ))` contains `a(θ)` while its generators lie in `(a(θ))`, so `P` is
principal.
"""
import argparse
import json
import math
import random
import sys
import time
from pathlib import Path

import numpy as np


# ---------------------------------------------------------------- primes, Minkowski bound

def primes_upto(n):
    """Erathosthenes; `n` ≤ 2 ** 31 or so."""
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\0\0"
    for i in range(2, math.isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    return [i for i in range(n + 1) if sieve[i]]


def prime_factors(n):
    out, d = [], 2
    while d * d <= n:
        while n % d == 0:
            out.append(d)
            n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n) + 1))


def minkowski_floor(p):
    """⌊(4/π)^r2 · n!/n^n · √(p^(p-2))⌋ with n = p - 1, r2 = (p - 1)/2, as an integer."""
    n = p - 1
    d = p ** (p - 2)
    m = (4 / math.pi) ** (n // 2) * math.factorial(n) / n ** n * math.sqrt(d)
    return int(math.floor(m + 1e-6))       # the margin to the next integer is ≫ 1e-6 here


def order_mod(q, p):
    """Order of `q` in `(ℤ/p)ˣ` for `p ∤ q`: the inertia degree of `q` in `ℚ(ζ_p)`."""
    x, f = q % p, 1
    while x != 1:
        x = x * q % p
        f += 1
    return f


def certificate_table(p):
    """(Minkowski floor, {f: [rational primes q ≠ p with q ^ f ≤ floor]})."""
    floor = minkowski_floor(p)
    table = {}
    for q in primes_upto(floor):
        if q == p:
            continue
        f = order_mod(q, p)
        if q ** f <= floor:
            table.setdefault(f, []).append(q)
    return floor, table


# ---------------------------------------------------------------- ℤ[X] helpers (coefficient lists)

def trim(a):
    """Drop trailing zero coefficients; the zero polynomial is `[0]`, never `[]`."""
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a or [0]


def poly_add(a, b):
    n = max(len(a), len(b))
    return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def poly_sub(a, b):
    n = max(len(a), len(b))
    return trim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)])


def poly_mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    c[i + j] += x * y
    return trim(c)


def poly_divmod(a, b):
    """`a = q b + r` in `ℤ[X]` with `b` monic; `deg r < deg b`."""
    a = list(a) + [0] * max(len(b) - len(a), 0)
    db = len(b) - 1
    q = [0] * (len(a) - db)
    for i in range(len(a) - 1, db - 1, -1):
        k = a[i]
        if k:
            q[i - db] = k
            for j in range(db + 1):
                a[i - db + j] -= k * b[j]
    return trim(q), trim(a[:db])


def poly_exact_quot(a, b):
    """`a / b` in `ℤ[X]`; fails if the division is not exact (`b` monic)."""
    q, r = poly_divmod(a, b)
    assert r == [0] or all(x == 0 for x in r), f"inexact quotient, remainder {r}"
    return q


def cyclotomic_prime_poly(p):
    """`Φ_p = 1 + X + ... + X^(p-1)` over `ℤ`."""
    return [1] * p


# ---------------------------------------------------------------- ℤ[ζ_p] = ℤ[X]/(Φ_p)

class Cyclo:
    """Elements of `ℤ[ζ_p]` are lists of length `p - 1`: the coefficient of `ζ^i` sits at `i`."""

    def __init__(self, p):
        self.p, self.n = p, p - 1

    def mul(self, a, b):
        n = self.n
        c = [0] * (2 * n - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    if bj:
                        c[i + j] += ai * bj
        for i in range(2 * n - 2, n - 1, -1):       # ζ^(n+k) = -(ζ^k + ... + ζ^(k+n-1))
            ci = c[i]
            if ci:
                c[i] = 0
                for k in range(n):
                    c[i - n + k] -= ci
        return c[:n]

    def conj(self, a, j):
        """`a(X^j) mod Φ_p`: the Galois conjugate `a(ζ^j)`. Powers use `ζ^p = 1`, and `ζ^(p-1)` is
        reduced once more by `ζ^(p-1) = -(1 + ζ + ... + ζ^(p-2))`."""
        p, n = self.p, self.n
        out = [0] * n
        for i, ai in enumerate(a):
            if ai:
                e = i * j % p
                if e == n:
                    for k in range(n):
                        out[k] -= ai
                else:
                    out[e] += ai
        return out

    def norm(self, a):
        """`N a(θ) = ∏_{j=1}^{p-1} a(ζ^j)` (an integer)."""
        t = list(a) + [0] * (self.n - len(a))
        for j in range(2, self.n + 1):
            t = self.mul(t, self.conj(a, j))
        assert all(x == 0 for x in t[1:]), "non-constant norm product"
        return t[0]

    def div(self, b, a):
        """`b / a` in `ℤ[ζ_p]`: `b · ∏_{j≥2} a(ζ^j) / N(a)`. Fails unless the quotient is integral,
        which it is exactly when `(a) ∣ (b)`. Elements may be polynomials of degree < p - 1."""
        a = a + [0] * (self.n - len(a))
        b = b + [0] * (self.n - len(b))
        na = self.norm(a)
        t = b
        for j in range(2, self.n + 1):
            t = self.mul(t, self.conj(a, j))
        assert all(x % na == 0 for x in t), "non-integral quotient: (a) does not divide (b)"
        return [x // na for x in t]


# ---------------------------------------------------------------- 𝔽_q[X]

class FqX:
    """Polynomials over `𝔽_q` (coefficient lists reduced mod q)."""

    def __init__(self, q):
        self.q = q

    def trim(self, a):
        return trim([x % self.q for x in a])

    def add(self, a, b):
        return self.trim(poly_add(a, b))

    def sub(self, a, b):
        return self.trim(poly_sub(a, b))

    def mul(self, a, b):
        return self.trim(poly_mul(a, b))

    def mod(self, a, m):
        a = [x % self.q for x in a]
        dm = len(m) - 1
        for i in range(len(a) - 1, dm - 1, -1):
            c = a[i]
            if c:
                a[i] = 0
                for j in range(dm + 1):
                    a[i - dm + j] = (a[i - dm + j] - c * m[j]) % self.q
        return trim(a[:dm])

    def divmod(self, a, m):
        a = [x % self.q for x in a]
        dm = len(m) - 1
        inv = pow(m[-1], -1, self.q)
        q = [0] * max(len(a) - dm, 1)
        for i in range(len(a) - 1, dm - 1, -1):
            c = a[i] * inv % self.q
            if c:
                q[i - dm] = c
                for j in range(dm + 1):
                    a[i - dm + j] = (a[i - dm + j] - c * m[j]) % self.q
        return trim(q), trim(a[:dm])

    def powmod(self, a, e, m):
        r = [1]
        a = self.mod(a, m)
        while e:
            if e & 1:
                r = self.mod(self.mul(r, a), m)
            a = self.mod(self.mul(a, a), m)
            e >>= 1
        return r

    def gcd(self, a, b):
        a, b = self.trim(a), self.trim(b)
        while b != [0]:
            a, b = b, self.mod(a, b)
        inv = pow(a[-1], -1, self.q)
        return [(x * inv) % self.q for x in a]

    def irreducible(self, h):
        """Rabin's test for a monic `h` of degree ≥ 1."""
        d = len(h) - 1
        if d == 0 or self.powmod([0, 1], self.q ** d, h) != [0, 1]:
            return False
        x = [0, 1]
        return all(self.gcd(self.sub(self.powmod(x, self.q ** (d // r), h), x), h) == [1]
                   for r in prime_factors(d))

    def irreducible_of_degree(self, d, rng):
        """A monic irreducible of degree `d` over `𝔽_q`."""
        while True:
            h = [rng.randrange(self.q) for _ in range(d)] + [1]
            if self.irreducible(h):
                return h


# ---------------------------------------------------------------- the prime and its residue field

def centered(v, q):
    """The coefficients of `v`, each replaced by the representative of its class mod `q` in
    `(-q/2, q/2]`."""
    return [(x + q // 2) % q - q // 2 for x in v]


class SmallPrime:
    """One rational prime `q` below the Minkowski floor, with a prime `P` over it: `G` is a
    monic degree-`f` factor of `Φ_p mod q` (coefficients centered around `0`), `H` and `R` are
    polynomials with small coefficients satisfying `G H + q R = Φ_p`, and `ρ` is a root of `G`
    in `𝔽_{q^f} = 𝔽_q[X]/(h)`."""

    def __init__(self, p, q, rng):
        self.p, self.q = p, q
        self.f = order_mod(q, p)
        F = FqX(q)
        if self.f == 1:
            while True:                       # an element of order p in 𝔽_qˣ
                r = pow(rng.randrange(2, q), (q - 1) // p, q)
                if r != 1 and pow(r, p, q) == 1:
                    break
            self.rho, self.h = [r], None
            self.G = [-r, 1]                       # G = X - r with 0 ≤ r < q
        else:
            self.h = F.irreducible_of_degree(self.f, rng)
            e = (q ** self.f - 1) // p
            while True:                       # an element of order p in (𝔽_q[X]/h)ˣ
                g = [rng.randrange(q) for _ in range(self.f)]
                rho = F.powmod(g, e, self.h) if g != [0] else [1]
                if rho != [1] and F.powmod(rho, p, self.h) == [1]:
                    break
            self.rho = rho
            self.G = centered(self.minpoly(F)[:-1], q) + [1]   # keep the leading coefficient 1
        # G ∣ Φ_p in 𝔽_q[X]: Φ_p = G H + q R over ℤ, with H of small coefficients
        Phi = cyclotomic_prime_poly(p)
        quot, rem = poly_divmod(Phi, self.G)
        assert all(x % q == 0 for x in rem), "G does not divide Φ_p"
        H = centered(quot, q)
        self.H = H
        diff = poly_sub(Phi, poly_mul(self.G, H))
        assert all(x % q == 0 for x in diff), "H is not a cofactor mod q"
        self.R = [x // q for x in diff]
        assert poly_sub(poly_add(poly_mul(self.G, self.H), [q * x for x in self.R]),
                        Phi) == [0]

    def minpoly(self, F):
        """`∏_{k<f} (T - ρ^(q^k))`, the minimal polynomial of `ρ` over `𝔽_q`, lifted to `ℤ[X]`
        with digits in `[0, q)`."""
        f, q, h = self.f, self.q, self.h

        def pad(v):                                # a field element as a vector of length f
            return (list(v) + [0] * f)[:f]

        zero = [0] * f
        G = [[1] + zero[1:]]                       # coefficients of T^j, as field elements
        r = self.rho
        for _ in range(f):
            G = [list(zero)] + G                   # T · G
            for j in range(len(G) - 1):            # subtract ρ · G
                pr = pad(F.mod(F.mul(r, G[j + 1]), h))
                G[j] = [(x - y) % q for x, y in zip(G[j], pr)]
            r = F.powmod(r, q, h)
        assert all(all(v == 0 for v in g[1:]) for g in G), "not defined over 𝔽_q"
        return [g[0] for g in G]


# ---------------------------------------------------------------- meet-in-the-middle search

def lattice_points(dim, s):
    """All vectors of `ℤ^dim` with squared length ≤ `s`, as an (N, dim) int64 array."""
    m = math.isqrt(s)
    out = []

    def rec(prefix, remaining, budget):
        if remaining == 0:
            out.append(prefix)
            return
        for v in range(-m, m + 1):
            if v * v <= budget:
                rec(prefix + [v], remaining - 1, budget - v * v)

    rec([], dim, s)
    return np.array(out, dtype=np.int64).reshape(-1, dim)


class ResidueKeys:
    """Keys of `a(ρ)` in `𝔽_{q^f}` for rows `a`, encoded as base-`q` digit strings."""

    def __init__(self, prime):
        self.q, self.f = prime.q, prime.f
        q, f = self.q, self.f
        self.rho = prime.rho[0]
        if f == 1:
            self.M = None
        else:
            F = FqX(q)
            self.M = np.zeros((f, f), dtype=np.int64)          # rows: ρ · e_j
            for j in range(f):
                pr = F.mod(F.mul([1 if i == j else 0 for i in range(f)], prime.rho), prime.h)
                for i in range(f):
                    self.M[j, i] = pr[i] if i < len(pr) else 0

    def digits(self, A, shift=0):
        """Digits of `X^shift · a(ρ)` for each row `a` of `A` (shape (N, k)): an (N, f) array."""
        N, k = A.shape
        q, f = self.q, self.f
        t = np.zeros((N, f), dtype=np.int64)
        for i in range(k - 1, -1, -1):            # Horner: t ← t ρ + a_i
            t = (t @ self.M) % q if f > 1 else t * self.rho % q
            t[:, 0] = (t[:, 0] + A[:, i]) % q
        for _ in range(shift):                    # multiply by ρ^shift
            t = (t @ self.M) % q if f > 1 else t * self.rho % q
        return t

    def encode(self, digits):
        key = np.zeros(digits.shape[0], dtype=np.int64)
        for j in range(self.f):
            key += digits[:, j] * self.q ** j
        return key


def float_norms(cands, p):
    """Floating-point `∏_{j=1}^{p-1} a(ζ^j)` for each row `a` of length `p - 1`."""
    B = cands.shape[0]
    padded = np.zeros((B, p), dtype=np.float64)
    padded[:, :p - 1] = cands
    F = np.fft.fft(padded, axis=1)
    return np.prod(F[:, 1:], axis=1).real


def find_generator(cy, prime, rng, radii=(3, 5, 7, 10, 13, 17), verbose=True):
    """An `a ∈ P = (q, G(θ))` with `|N a(θ)| = q^f`, of least squared length among those with
    halves of squared length ≤ s for the first `s` in `radii` that works."""
    p, n = cy.p, cy.n
    q, f, target = prime.q, prime.f, prime.q ** prime.f
    keys = ResidueKeys(prime)
    k = n - n // 2                      # low half: coefficients 0..k-1
    k2 = n - k
    modulus = q ** f
    cache = {}
    for s in radii:
        for dim in (k, k2):
            if (dim, s) not in cache:
                cache[(dim, s)] = lattice_points(dim, s)
        L, Hh = cache[(k, s)], cache[(k2, s)]
        dL = keys.digits(L) % q
        dH = keys.digits(Hh, shift=k) % q
        keyL = keys.encode(dL)
        keyH = keys.encode(dH)
        want = keys.encode((-dL) % q)
        order = np.argsort(keyH, kind="stable")
        sortedH = keyH[order]
        lo = np.searchsorted(sortedH, want, side="left")
        hi = np.searchsorted(sortedH, want, side="right")
        cnt = hi - lo
        B = int(cnt.sum())
        if B == 0:
            continue
        li = np.repeat(np.arange(len(L), dtype=np.int64), cnt)
        offs = np.arange(B, dtype=np.int64) - np.repeat(np.cumsum(cnt) - cnt, cnt)
        hj = order[np.repeat(lo, cnt) + offs]
        best = None
        chunk = 500_000
        for start in range(0, B, chunk):
            sl = slice(start, start + chunk)
            cands = np.concatenate([L[li[sl]], Hh[hj[sl]]], axis=1)
            nf = float_norms(cands, p)
            close = np.nonzero(np.abs(np.abs(nf) - target) < 1e-6 * target)[0]
            for idx in close:
                a = [int(x) for x in cands[idx]]
                if cy.norm(a) in (target, -target):
                    key = (sum(x * x for x in a), max(abs(x) for x in a), a)
                    if best is None or key < best:
                        best = key
            if best is not None and start + chunk >= min(B, 4 * chunk):
                break        # keep the best of the first two million pairs
        if best is not None:
            return best[2]
        if verbose:
            print(f"    q={q} f={f}: {B} pairs at radius {s}, none; increasing", flush=True)
    return None


# ---------------------------------------------------------------- certificates

def make_certificate(cy, prime, a):
    """The integer data of one certificate, with small coefficients; every identity is
    re-checked here exactly. For `f = 1` the data are `G = X - r` and `a, c, d, kq, kd` with
    `G = X - r`, `q = a c + kq Φ_p`, `X - r = a d + kd Φ_p` in `ℤ[X]`. For `f > 1` they are
    `G, H, R` with `G H + q R = Φ_p`, and `a = q c₁ + G c₂`, `q = a c + kq Φ_p`,
    `G = a d + kd Φ_p`."""
    p = cy.p
    Phi = cyclotomic_prime_poly(p)
    q, f, G = prime.q, prime.f, prime.G
    assert cy.norm(a) in (q ** f, -q ** f)
    a = trim(a)
    cert = {"q": q, "f": f, "G": G, "a": a, "H": prime.H, "R": prime.R}
    c2, rem = poly_divmod(a, G)                   # a = c2 G + rem, deg rem < f
    assert all(x % q == 0 for x in rem), "a is not in the prime (q, G)"
    c2 = centered(c2, q)                          # a = c1 q + c2 G with c2 small
    c1 = [x // q for x in poly_sub(a, poly_mul(c2, G))]
    assert poly_add(poly_mul([x * q for x in c1], [1]), poly_mul(c2, G)) == a
    assert all(x % q == 0 for x in poly_sub(a, poly_mul(c2, G)))
    cert["c1"], cert["c2"] = c1, c2
    c = cy.div([q], a)                            # q / a(θ)
    d = cy.div(G, a)                              # G(θ) / a(θ)
    cert["c"], cert["d"] = c, d
    cert["kq"] = poly_exact_quot(poly_sub(poly_mul(a, c), [q]), Phi)      # a c - q = kq Φ
    cert["kd"] = poly_exact_quot(poly_sub(poly_mul(a, d), G), Phi)        # a d - G = kd Φ
    return cert


def run_search(p, seed, out, radii):
    cy = Cyclo(p)
    rng = random.Random(seed)
    floor, table = certificate_table(p)
    certs = []
    t0 = time.time()
    for f in sorted(table):
        for q in table[f]:
            t1 = time.time()
            prime = SmallPrime(p, q, rng)
            a = find_generator(cy, prime, rng, radii)
            if a is None:
                print(f"FAILED q={q} f={f}", flush=True)
                certs.append({"q": q, "f": f, "failed": True})
                continue
            cert = make_certificate(cy, prime, a)
            certs.append(cert)
            print(f"q={q} f={f} |a|²={sum(x*x for x in a)} max|a|={max(abs(x) for x in a)} "
                  f"maxcoef={max(abs(x) for v in (cert['c'], cert['d']) for x in v)} "
                  f"{time.time()-t1:.1f}s", flush=True)
    Path(out).write_text(json.dumps({"p": p, "floor": floor, "seed": seed, "certs": certs},
                                    indent=0), encoding="utf-8")
    failed = [c["q"] for c in certs if c.get("failed")]
    print(f"wrote {out}: {len(certs)} certificates ({len(failed)} failed) in {time.time()-t0:.0f}s")
    return 1 if failed else 0




# ---------------------------------------------------------------- Lean source

WORDS = {11: "eleven", 13: "thirteen", 17: "seventeen", 19: "nineteen"}


def poly_expr(v, var="X"):
    """`v` as a Lean polynomial expression, e.g. `-1 - X ^ 2 + 3 * X ^ 5` (or with `θ`)."""
    terms = []
    for i, c in enumerate(v):
        if c == 0:
            continue
        if i == 0:
            body = str(abs(c))
        else:
            body = ("" if abs(c) == 1 else f"{abs(c)} * ") + (var if i == 1 else f"{var} ^ {i}")
        terms.append(("+" if c > 0 else "-", body))
    if not terms:
        return "0"
    out = ("" if terms[0][0] == "+" else "-") + terms[0][1]
    for sign, body in terms[1:]:
        out += f" {sign} {body}"
    return out


def horner_expr(v, var="X"):
    """`v` in Horner form `c₀ + X * (c₁ + X * (…))`. Powers `X ^ k` are slow to elaborate in
    ℤ[X] at the pin; nested products are not."""
    v = list(v)
    while len(v) > 1 and v[-1] == 0:
        v.pop()
    if v == [0]:
        return "0"
    h = str(v[-1])
    for c in reversed(v[:-1]):
        h = f"{c} + {var} * ({h})" if c else f"{var} * ({h})"
    return h


def geom_sum_expr(p, var):
    """`1 + θ + … + θ ^ (p - 1)` in Horner form."""
    h = "1"
    for _ in range(p - 1):
        h = f"1 + {var} * ({h})"
    return h


def g_expr(cert):
    """`G` in the form its `Monic` proof expects, with that proof: `X - C r` (degree 1) or
    `X ^ f + rest`."""
    f, G = cert["f"], cert["G"]
    if f == 1:
        return f"X - C ({-G[0]} : ℤ)", f"monic_X_sub_C (x := ({-G[0]} : ℤ))"
    return f"X ^ {f} + ({horner_expr(G[:-1])})", "monic_X_pow_add (by compute_degree!)"


def certificate_lemma(p, cert):
    """One Lean lemma: a prime over `q` is principal."""
    q, f = cert["q"], cert["f"]
    w = WORDS[p]
    name = f"{w}_certificate_{q}"
    th = lambda v: horner_expr(v, "θ")     # noqa: E731
    X = poly_expr
    G, monic = g_expr(cert)
    if f == 1:
        hgh = [f"  · rw [show ({G} : ℤ[X]) = (X - ({-cert['G'][0]} : ℤ[X])) by simp]",
               "    simp only [Finset.sum_range_succ]", "    ring"]
    else:
        hgh = ["  · simp only [Finset.sum_range_succ]", "    ring"]
    expand = ["  · simp only [aeval_mul, map_add, map_sub, map_neg, map_mul, map_pow, map_one,",
              "      map_ofNat, aeval_X, Polynomial.aeval_C, algebraMap_int_eq, eq_intCast]"]

    def P(v):
        return f"({horner_expr(v)} : ℤ[X])"

    lines = [
        f"/-- `{q}`: the prime over `{q}` attached to `{X(cert['G'])}` is generated by",
        f"`{X(cert['a'])}` at `θ`. -/",
        f"theorem {name} (K : Type u) [Field K] [NumberField K] [IsCyclotomicExtension {{{p}}} ℚ K] :",
        f"    ∃ P ∈ Ideal.primesOver (Ideal.span {{({q} : ℤ)}}) (𝓞 K), Submodule.IsPrincipal P := by",
        f"  have : Fact (Nat.Prime {p}) := ⟨by norm_num⟩",
        f"  have : Fact (Nat.Prime {q}) := ⟨by norm_num⟩",
        f"  let θ := (zeta_spec {p} ℚ K).toInteger",
        f"  have hsum : ({geom_sum_expr(p, 'θ')} : 𝓞 K) = 0 := by",
        f"    have h := pow_sum_cyclotomic (p := {p}) K θ rfl",
        "    simp only [Finset.sum_range_succ] at h",
        "    linear_combination h",
        f"  refine exists_primesOver_isPrincipal_of_factor (p := {p}) (q := {q}) (by norm_num) K θ rfl",
        f"    ({G} : ℤ[X]) {P(cert['H'])} {P(cert['R'])} ({monic}) ?_ ?_",
        f"    {P(cert['a'])} {P(cert['c1'])} {P(cert['c2'])} {P(cert['c'])} {P(cert['d'])}",
        f"    (by {'simp; ' if f == 1 else ''}ring) ?_ ?_",
    ] + hgh + [
        f"  · have h : orderOf (({q} : ℕ) : ZMod {p}) = {f} :=",
        f"      (orderOf_eq_iff (n := {f}) (by norm_num)).mpr (by decide +revert)",
        "    rw [h]",
        "    compute_degree!",
    ] + expand + [
        f"    linear_combination ({th(cert['kq'])}) * hsum",
    ] + expand + [
        f"    linear_combination ({th(cert['kd'])}) * hsum",
    ]
    return name, "\n".join(lines)


def emit_certificates(p, certs):
    """The Lean module with the certificates and the dispatching lemma."""
    w = WORDS[p]
    cs = sorted((c for c in certs if not c.get("failed")), key=lambda c: c["q"])
    split = [c["q"] for c in cs if c["f"] == 1]
    nonsplit = [c["q"] for c in cs if c["f"] != 1]
    out = [
        "import Mathlib",
        "import Marcus.Ch1.CyclotomicCertificates",
        "",
        "/-!",
        f"# Principal-prime certificates for the {w}th cyclotomic ring",
        "",
        "Generated by `tools/cyclotomic_pid.py`; do not edit. Every lemma here is an explicit",
        "certificate, re-proved in Lean by `Marcus.Aux.ch1.exists_primesOver_isPrincipal_of_factor`.",
        f"`{w}_split_primes` lists the primes below the Minkowski floor that split completely;",
        f"`{w}_nonsplit_primes` lists those whose primes have smaller inertia degree but norm",
        f"below the floor. For each of them `{w}_certificate_q` exhibits a principal prime, and",
        f"`{w}_certificate` dispatches on `q`.",
        "-/",
        "",
        "namespace Marcus.Aux.ch1",
        "",
        "open NumberField Polynomial",
        "open InfinitePlace Nat Real cyclotomic IsCyclotomicExtension IsCyclotomicExtension.Rat",
        "open RingOfIntegers NumberField.Ideal",
        "",
        "universe u",
        "",
        "-- The certificates share one `simp only` set per goal. The unused-argument linter would",
        "-- re-run each `simp only` once per lemma on a certificate-sized goal, which exceeds the",
        "-- default heartbeat budget; the sets are fixed by the generator instead.",
        "set_option linter.unusedSimpArgs false",
        "",
        "-- Primality of the certified primes is proved by `norm_num`: kernel `decide` on",
        "-- `Nat.Prime` uses well-founded recursion and exhausts the recursion-depth budget. The",
        "-- certificate checks (`simp only` + `linear_combination` on degree-`p - 1` Horner forms)",
        "-- need more than the default 200000 heartbeats per lemma.",
        "set_option maxHeartbeats 800000",
        "",
        f"/-- The split primes below the Minkowski floor. -/",
        f"def {w}_split_primes : Finset ℕ := {finset_expr(split)}",
        "",
        f"/-- The primes of inertia degree `> 1` below the Minkowski floor. -/",
        f"def {w}_nonsplit_primes : Finset ℕ := {finset_expr(nonsplit)}",
        "",
        "/-- All primes below the Minkowski floor that need a certificate. -/",
        f"def {w}_exceptional : Finset ℕ := {w}_nonsplit_primes ∪ {w}_split_primes",
        "",
    ]
    for c in cs:
        _, text = certificate_lemma(p, c)
        out += [text, ""]
    # dispatch
    def group(qs):
        return " | ".join(["rfl"] * len(qs)) if qs else "-"
    pattern = f"({group(nonsplit)}) | ({group(split)})"
    out += [
        f"/-- For every exceptional prime `q`, some prime of `𝓞 K` over `q` is principal. -/",
        f"theorem {w}_certificate (K : Type u) [Field K] [NumberField K] [IsCyclotomicExtension {{{p}}} ℚ K]",
        f"    {{q : ℕ}} (hq : q ∈ {w}_exceptional) :",
        f"    ∃ P ∈ Ideal.primesOver (Ideal.span {{(q : ℤ)}}) (𝓞 K), Submodule.IsPrincipal P := by",
        f"  simp only [{w}_exceptional, {w}_nonsplit_primes, {w}_split_primes, Finset.mem_union,",
        f"    Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at hq",
        f"  rcases hq with {pattern}",
    ]
    for c in cs:
        out.append(f"  · exact " + (f"{w}_certificate_{c['q']} K"))
    out += ["", "end Marcus.Aux.ch1", ""]
    return "\n".join(out)


def finset_expr(qs):
    if not qs:
        return "∅"
    return "{" + ", ".join(str(q) for q in qs) + "}"

def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("cmd", choices=["table", "search", "emit"])
    ap.add_argument("--p", type=int, required=True)
    ap.add_argument("--out")
    ap.add_argument("--seed", type=int, default=177017)
    ap.add_argument("--radii", help="comma-separated half-radii, e.g. 3,5,7,10")
    ap.add_argument("--certs", help="certificates JSON written by `search`")
    args = ap.parse_args()
    if args.cmd == "table":
        floor, table = certificate_table(args.p)
        print(f"p = {args.p}: Minkowski floor {floor}")
        for f in sorted(table):
            qs = table[f]
            print(f"  f = {f}: {len(qs)} primes: {qs if len(qs) < 40 else qs[:12] + ['...']}")
        return 0
    radii = tuple(int(x) for x in args.radii.split(",")) if args.radii else (3, 5, 7, 10, 13, 17)
    if args.cmd == "emit":
        data = json.loads(Path(args.certs).read_text(encoding="utf-8"))
        assert data["p"] == args.p
        Path(args.out).write_text(emit_certificates(args.p, data["certs"]), encoding="utf-8")
        print(f"wrote {args.out}")
        return 0
    return run_search(args.p, args.seed, args.out, radii)


if __name__ == "__main__":
    sys.exit(main())
