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

In the emitted Lean source every polynomial is a coefficient list (`polyOf l`) and every
identity is an identity of lists, padded with zeros so that both sides have the same length,
decided by the kernel: `G H + q R = Φ_p`, `a = c₁ q + c₂ G`, `a c = q + kq Φ_p` and
`a d = G + kd Φ_p` in `ℤ[X]`, where `kq` and `kd` are the quotients `(a c - q) / Φ_p` and
`(a d - G) / Φ_p`. (Written as sums of monomials and left to `ring`, each identity costs a
proof term of several hundred kilobytes and seconds of elaboration.)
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
    """`v` as a readable polynomial, e.g. `-1 - X ^ 2 + 3 * X ^ 5` (or with `θ`); for
    docstrings only."""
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


# The certificate identities are decided by the kernel on coefficient lists, with the list
# operations exactly as they are defined in `Marcus/Ch1/CyclotomicCertificates.lean`.


def add_conv(u, v):
    if not u:
        return list(v)
    if not v:
        return list(u)
    return [u[0] + v[0]] + add_conv(u[1:], v[1:])


def smul_conv(a, v):
    return [a * b for b in v]


def mul_conv(u, v):
    if not u:
        return []
    return add_conv(smul_conv(u[0], v), [0] + mul_conv(u[1:], v))


def pad(v, n):
    """`v` padded with zeros to length `n` (all certificate lists have length `p`, or `2p - 1`
    for the two-fold products)."""
    v = list(v)
    assert len(v) <= n, (v, n)
    return v + [0] * (n - len(v))


def list_lit(v):
    return "[" + ", ".join(str(x) for x in v) + "]"


def padded(cert, p):
    """The certificate as coefficient lists of length `p`, with every identity checked as a
    literal identity between lists (so that `decide` proves it)."""
    q, f = cert["q"], cert["f"]
    G = pad(cert["G"], p)                      # G = lrest ++ [1] ++ 0…, lrest of length f
    lrest = cert["G"][:-1]
    assert cert["G"][-1] == 1 and len(lrest) == f
    L = {k: pad(cert[k], p) for k in ("H", "R", "a", "c1", "c2", "c", "d", "kq", "kd")}
    lq = [q] + [0] * (p - 1)                   # (q : ℤ) :: replicate (p-1) 0
    phi = [1] * p
    E = {
        # G * H + q * R = Φ
        "GH": (add_conv(mul_conv(G, L["H"]), mul_conv(lq, L["R"])), phi + [0] * (p - 1)),
        # a = c1 * q + c2 * G
        "ha": (add_conv(mul_conv(L["c1"], lq), mul_conv(L["c2"], G)), L["a"] + [0] * (p - 1)),
        # a * c = q + kq * Φ
        "hc": (mul_conv(L["a"], L["c"]), add_conv(lq, mul_conv(L["kq"], phi))),
        # a * d = G + kd * Φ
        "hd": (mul_conv(L["a"], L["d"]), add_conv(G, mul_conv(L["kd"], phi))),
    }
    for name, (u, v) in E.items():
        assert u == v, f"list identity {name} fails for q = {q}"
    L["G"], L["lrest"], L["lq"] = G, lrest, lq
    return L


def certificate_lemma(p, cert):
    """One Lean lemma: a prime over `q` is principal."""
    q, f = cert["q"], cert["f"]
    w = WORDS[p]
    name = f"{w}_certificate_{q}"
    L = padded(cert, p)
    Phi = f"polyOf (List.replicate {p} 1)"
    R = lambda v: f"polyOf {list_lit(v)}"                # noqa: E731
    P = lambda v: f"({R(v)} : ℤ[X])"                     # noqa: E731
    G, lrest = P(L["G"]), list_lit(L["lrest"])
    to_lists = "rw [polyOf_natCast_pad q (p - 1), ← polyOf_mulConv, ← polyOf_mulConv, ← polyOf_addConv]"
    unpack_G = (f"have hG : {G} = polyOf ({lrest} ++ [1]) := polyOf_congr (by decide) |>.trans "
                f"(polyOf_append_zeros ({lrest} ++ [1]) {p - f - 1})")
    finish = ";\n      exact polyOf_congr (by decide)"
    lines = [
        f"/-- `{q}`: the prime over `{q}` attached to `{poly_expr(cert['G'])}` is generated by",
        f"`{poly_expr(cert['a'])}` at `θ`. -/",
        f"theorem {name} (K : Type u) [Field K] [NumberField K] [IsCyclotomicExtension {{{p}}} ℚ K] :",
        f"    ∃ P ∈ Ideal.primesOver (Ideal.span {{({q} : ℤ)}}) (𝓞 K), Submodule.IsPrincipal P := by",
        f"  have : Fact (Nat.Prime {p}) := ⟨by norm_num⟩",
        f"  have : Fact (Nat.Prime {q}) := ⟨by norm_num⟩",
        f"  let θ := (zeta_spec {p} ℚ K).toInteger",
        f"  have hΦ : aeval θ ({Phi}) = ((0 : ℤ) : 𝓞 K) := aeval_polyOf_replicate K θ rfl",
        f"  {unpack_G}",
        f"  refine exists_primesOver_isPrincipal_of_factor (p := {p}) (q := {q}) (by norm_num) K θ rfl",
        f"    {G} {P(L['H'])} {P(L['R'])}",
        f"    (by rw [hG]; exact monic_polyOf_append_one {lrest}) ?_ ?_",
        f"    {P(L['a'])} {P(L['c1'])} {P(L['c2'])} {P(L['c'])} {P(L['d'])} ?_ ?_ ?_",
        f"  · rw [polyOf_natCast_pad {q} {p - 1}, ← polyOf_mulConv, ← polyOf_mulConv, ← polyOf_addConv,",
        f"      polyOf_geom_pad {p} {p - 1}]",
        "    exact polyOf_congr (by decide)",
        f"  · rw [hG, natDegree_polyOf_append_one,",
        f"      (orderOf_eq_iff (n := {f}) (by norm_num)).mpr (by decide +revert)]",
        "    decide",
        f"  · rw [← polyOf_append_zeros {list_lit(L['a'])} {p - 1}, polyOf_natCast_pad {q} {p - 1},",
        f"      ← polyOf_mulConv, ← polyOf_mulConv, ← polyOf_addConv]",
        "    exact polyOf_congr (by decide)",
        f"  · have hid : ({R(L['a'])} * {R(L['c'])} : ℤ[X]) =",
        f"        (({q} : ℕ) : ℤ[X]) + {P(L['kq'])} * ({Phi} : ℤ[X]) := by",
        f"      rw [polyOf_natCast_pad {q} {p - 1}, ← polyOf_mulConv, ← polyOf_mulConv, ← polyOf_addConv]",
        "      exact polyOf_congr (by decide)",
        "    rw [hid]",
        "    simp only [aeval_add, aeval_mul, map_natCast, hΦ, Int.cast_zero, mul_zero, add_zero,",
        "      algebraMap_int_eq]",
        f"  · have hid : ({R(L['a'])} * {R(L['d'])} : ℤ[X]) = {G} + {P(L['kd'])} * ({Phi} : ℤ[X]) := by",
        f"      rw [← polyOf_mulConv, ← polyOf_mulConv, ← polyOf_addConv]",
        "      exact polyOf_congr (by decide)",
        "    rw [hid]",
        "    simp only [aeval_add, aeval_mul, hΦ, Int.cast_zero, mul_zero, add_zero]",
    ]
    return name, "\n".join(lines)


def completeness(p, split):
    """The Lean lines proving that the split-prime list is complete, as a kernel computation:
    for every `k < K` (with `K` the least integer with `pK + 1 > ⌊M⌋`), either `pk + 1` has a
    divisor among the primes at most `⌊√M⌋` other than `p`, or it is in the list. The divisor
    test comes first, so that composites exit before the list is scanned."""
    w = WORDS[p]
    floor, _ = certificate_table(p)
    K = (floor - 1) // p + 1
    small = [q for q in primes_upto(math.isqrt(floor)) if q != p]
    assert all(k == 0 or (p * k + 1) in split or any((p * k + 1) % d == 0 for d in small)
               for k in range(K)), "the split-prime list is not complete"
    opts = (["set_option maxRecDepth 8000 in"] if K <= 1000 else
            ["set_option maxHeartbeats 400000 in", "set_option maxRecDepth 64000 in"])
    comment = ([f"-- `decide` over the {K} values of `k` exceeds the default recursion depth."]
               if K <= 1000 else
               ["-- About a minute of kernel time: the computation exceeds the default heartbeat",
                "-- and recursion-depth budgets."])
    return [
        f"/-- The primes at most `{math.isqrt(floor)}` other than `{p}`: a composite `n ≤ {floor}`",
        "has one of them as a divisor. -/",
        f"def {w}_small_primes : Finset ℕ := {finset_expr(small)}",
        "",
    ] + comment + opts + [
        f"/-- Completeness of `{w}_split_primes`, as a kernel computation: for `k < {K}`,",
        f"either `{p}k + 1` has a divisor among `{w}_small_primes`, or it is in the list. -/",
        f"theorem {w}_split_primes_table : ∀ k ∈ Finset.range {K}, k = 0 ∨",
        f"    (∃ d ∈ {w}_small_primes, d ∣ ({p} * k + 1)) ∨ {p} * k + 1 ∈ {w}_split_primes := by",
        "  decide",
    ]


def emit_certificates(p, certs):
    """The Lean module with the certificates and the dispatching lemmas."""
    w = WORDS[p]

    def stmt(setname):
        return (f"(K : Type u) [Field K] [NumberField K] [IsCyclotomicExtension {{{p}}} ℚ K] "
                f"{{q : ℕ}} (hq : q ∈ {setname}) :\n"
                "    ∃ P ∈ Ideal.primesOver (Ideal.span {(q : ℤ)}) (𝓞 K), Submodule.IsPrincipal P")

    def dispatcher(name, setname, qs):
        """A lemma dispatching `q ∈ setname` to the certificates of the primes `qs`."""
        out = [
            f"/-- For every prime of `{setname}`, some prime of `𝓞 K` over it is principal. -/",
            f"theorem {name} {stmt(setname)} := by",
            f"  simp only [{setname}, Finset.mem_insert, Finset.mem_singleton] at hq",
            f"  rcases hq with {rcases_pattern(qs)}",
        ]
        for q in qs:
            out.append(f"  · exact {w}_certificate_{q} K")
        return out

    cs = sorted((c for c in certs if not c.get("failed")), key=lambda c: c["q"])
    split = [c["q"] for c in cs if c["f"] == 1]
    nonsplit = [c["q"] for c in cs if c["f"] != 1]
    split_chunks = chunks(split)
    out = [
        "import Mathlib",
        "import Marcus.Ch1.CyclotomicCertificates",
        "",
        "/-!",
        f"# Principal-prime certificates for the {w}th cyclotomic ring",
        "",
        "Generated by `tools/cyclotomic_pid.py`; do not edit. Every lemma here is an explicit",
        "certificate, re-proved in Lean by `Marcus.Aux.ch1.exists_primesOver_isPrincipal_of_factor`:",
        "the polynomials are coefficient lists (`polyOf`), and each identity between them is",
        "decided by the kernel on the lists. Primality of the certified primes is proved by",
        "`norm_num`, because kernel `decide` on `Nat.Prime` runs well-founded recursion past the",
        "recursion-depth budget.",
        "",
        f"`{w}_split_primes` lists the primes below the Minkowski floor that split completely and",
        f"`{w}_nonsplit_primes` those whose primes have smaller inertia degree but norm below the",
        f"floor (`{w}_exceptional` is their union); all primes below the floor need a certificate.",
        f"For each of them `{w}_certificate_q` exhibits a principal prime, and `{w}_certificate`",
        "dispatches on `q`.",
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
    ]
    if len(split_chunks) == 1:
        out += [
            f"/-- The split primes below the Minkowski floor. -/",
            f"def {w}_split_primes : Finset ℕ := {finset_expr(split)}",
            "",
        ]
    else:
        for i, c in enumerate(split_chunks, 1):
            out += [
                f"/-- The split primes below the Minkowski floor, chunk `{i}`. -/",
                f"def {w}_split_chunk_{i} : Finset ℕ := {finset_expr(c)}",
                "",
            ]
        union = f"{w}_split_chunk_{len(split_chunks)}"
        for i in reversed(range(1, len(split_chunks))):
            union = f"{w}_split_chunk_{i} ∪ ({union})"
        out += [
            "/-- The split primes below the Minkowski floor. -/",
            f"def {w}_split_primes : Finset ℕ := {union}",
            "",
        ]
    out += [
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
    out += completeness(p, split) + [""]
    out += dispatcher(f"{w}_nonsplit_certificate", f"{w}_nonsplit_primes", nonsplit) + [""]
    if len(split_chunks) == 1:
        out += dispatcher(f"{w}_split_certificate", f"{w}_split_primes", split) + [""]
    else:
        for i, c in enumerate(split_chunks, 1):
            out += dispatcher(f"{w}_split_chunk_certificate_{i}", f"{w}_split_chunk_{i}", c) + [""]
        out += [
            f"/-- For every split prime, some prime of `𝓞 K` over it is principal. -/",
            f"theorem {w}_split_certificate {stmt(w + '_split_primes')} := by",
            f"  simp only [{w}_split_primes, Finset.mem_union] at hq",
            "  rcases hq with " + " | ".join(["h"] * len(split_chunks)),
        ]
        for i in range(1, len(split_chunks) + 1):
            out.append(f"  · exact {w}_split_chunk_certificate_{i} K h")
        out.append("")
    out += [
        "/-- For every prime below the Minkowski floor, some prime of `𝓞 K` over it is",
        "principal. -/",
        f"theorem {w}_certificate {stmt(w + '_exceptional')} := by",
        f"  simp only [{w}_exceptional, Finset.mem_union] at hq",
        "  rcases hq with h | h",
        f"  · exact {w}_nonsplit_certificate K h",
        f"  · exact {w}_split_certificate K h",
        "",
        "end Marcus.Aux.ch1",
        "",
    ]
    return "\n".join(out)


def chunks(qs, chunk=100):
    """`qs` cut into consecutive chunks of at most `chunk` elements: a longer insert-chain
    exceeds the default recursion depth when elaborated, and a longer `rcases` pattern fails
    the same way."""
    return [qs[i:i + chunk] for i in range(0, len(qs), chunk)]


def finset_expr(qs):
    return "(∅ : Finset ℕ)" if not qs else "{" + ", ".join(str(q) for q in qs) + "}"


def rcases_pattern(qs):
    """The `rcases` pattern for a membership hypothesis in an insert-chain: one `rfl` per
    element."""
    return " | ".join(["rfl"] * len(qs)) if qs else "-"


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
