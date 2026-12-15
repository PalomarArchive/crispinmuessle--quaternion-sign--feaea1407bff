"""Check Example 4 of the note: d = -255 = (-3)*5*17, F = Q(sqrt(-15)), p = x^2 + x y + 4 y^2,
sign(p) = Legendre symbol ((x + 6y) / 17)  (and the same with 12 in place of 6).

The sign is computed independently: k1 = Q(sqrt(-3), sqrt(85)) is an unramified quadratic extension of
k = Q(sqrt(-255)) whose 2-class group is cyclic of order 4, and p splits completely in L = k^2 exactly
when the primes of k1 above p have classes of odd order.

Usage: python3 example_d255.py [number of primes]   (default 2000)
"""
import cypari2, math, sys
pari = cypari2.Pari(); pari.allocatemem(10**9, silent=True)
NPR = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
pari("clorder(cyc, e) = my(o = 1); for(i = 1, #cyc, o = lcm(o, cyc[i] / gcd(cyc[i], e[i]))); o")
pari("sgnK(K1, p) = my(P = idealprimedec(K1, p)[1], e = bnfisprincipal(K1, P, 0), o = clorder(K1.cyc, e)); if(o % 2, 1, if(o % 4 == 2, -1, 0))")
pari("K1 = bnfinit(polcompositum(y^2 + 3, y^2 - 85)[1], 1); 1")
print("class group of k1:", pari("K1.cyc"))

def rep(p):                      # p = x^2 + x y + 4 y^2 with y >= 0
    for y in range(0, math.isqrt(4 * p // 15) + 2):
        disc = y * y - 4 * (4 * y * y - p)
        if disc < 0: continue
        s = math.isqrt(disc)
        if s * s == disc and (s - y) % 2 == 0: return (s - y) // 2, y
    return None

n = bad = plus = 0; p = 2
while n < NPR:
    p = int(pari(f"nextprime({p}+1)"))
    if 255 % p == 0 or any(int(pari(f"kronecker({x},{p})")) != 1 for x in (-3, 5, 17)): continue
    r = rep(p)
    if r is None: bad += 1; print("no representation:", p); continue
    x, y = r; s = int(pari(f"sgnK(K1, {p})"))
    v1 = int(pari(f"kronecker({(x + 6 * y) % 17}, 17)")); v2 = int(pari(f"kronecker({(x + 12 * y) % 17}, 17)"))
    if not (v1 == v2 == s): bad += 1; print("exception:", p, x, y, s, v1, v2)
    plus += (s == 1); n += 1
print(f"primes tested: {n} (largest {p}); sign +1: {plus}; sign -1: {n - plus}; exceptions: {bad}")
