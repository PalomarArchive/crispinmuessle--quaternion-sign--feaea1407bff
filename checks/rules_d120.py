"""The three second-form rules for d = -120, tested on every prime p = x^2 + 30 y^2 below a bound.

sign(p) is computed from its definition: the Legendre symbol of u = -(1 + a)(a + b) mod p,
where a^2 = 2 and b^2 = 5 mod p (the choice of a, b does not matter).

    p = S^2 + 15 T^2            sign = +1  iff  S + T  = 1 or 7  (mod 8)
    p = A^2 + 6 B^2             sign = +1  iff  A + 2B = 1 or 4  (mod 5)
    p = U^2 - 10 V^2, U > 0     sign = +1  iff  U + V  = 1       (mod 3)

It also confirms that no congruence on (x, y) modulo 2, 4, 8, 16, 32, 3, 5, 7, 15, 24, 40 separates the signs.

usage: python3 rules_d120.py [BOUND]        (default 1000000; needs cypari2)
"""
import sys
from collections import defaultdict
import cypari2

pari = cypari2.Pari(); pari.allocatemem(2 * 10**9, silent=True)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 10**6

pari("sgn(p) = my(a = lift(sqrt(Mod(2,p))), b = lift(sqrt(Mod(5,p)))); kronecker(lift(Mod(-(1+a)*(a+b), p)), p)")
pari("rep(D, p) = my(v = qfbsolve(Qfb(1,0,D), p)); if(#v == 0, [0,0], abs(v))")
pari("B10 = bnfinit(y^2 - 10, 1); 1")
pari("rep10(p) = my(v = bnfisintnorm(B10, p), a, U, V); if(#v == 0, return([0,0])); a = lift(v[1]); U = polcoeff(a, 0); V = polcoeff(a, 1); if(U < 0, U = -U; V = -V); [U, V]")

rows = []
for p in pari.primes(int(pari.primepi(N))):
    p = int(p)
    if p < 31: continue
    x, y = (int(t) for t in pari(f"rep(30,{p})"))
    if x == 0 and y == 0: continue
    s = int(pari(f"sgn({p})"))
    S, T = (int(t) for t in pari(f"rep(15,{p})"))
    A, B = (int(t) for t in pari(f"rep(6,{p})"))
    U, V = (int(t) for t in pari(f"rep10({p})"))
    assert S * S + 15 * T * T == p and A * A + 6 * B * B == p and U * U - 10 * V * V == p and U > 0, p
    rows.append((p, x, y, s, S, T, A, B, U, V))

n = len(rows)
print(f"primes p = x^2 + 30y^2 below {N}: {n}   with sign +1: {sum(r[3] == 1 for r in rows)}")
r1 = sum(((r[4] + r[5]) % 8 in (1, 7)) == (r[3] == 1) for r in rows)
r2 = sum(((r[6] + 2 * r[7]) % 5 in (1, 4)) == (r[3] == 1) for r in rows)
r3 = sum(((r[8] + r[9]) % 3 == 1) == (r[3] == 1) for r in rows)
print(f"rule S^2 + 15T^2 (S + T mod 8):   correct for {r1} of {n}")
print(f"rule A^2 + 6B^2 (A + 2B mod 5):   correct for {r2} of {n}")
print(f"rule U^2 - 10V^2 (U + V mod 3):   correct for {r3} of {n}")

def sym(v, M):
    v %= M
    return min(v, M - v)

for M in (2, 4, 8, 16, 32, 3, 5, 7, 15, 24, 40):
    cells = defaultdict(set)
    for r in rows: cells[(sym(r[1], M), sym(r[2], M))].add(r[3])
    mixed = sum(1 for c in cells.values() if len(c) == 2)
    print(f"(x, y) mod {M:2d}: {len(cells):3d} residue classes occur, {mixed:3d} of them contain both signs")
