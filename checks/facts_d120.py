"""Verify the facts about d = -120 used in Corollary 3 of the note."""
import cypari2
pari = cypari2.Pari(); pari.allocatemem(2 * 10**9, silent=True)
# octic polynomial of sqrt(u), u = -(1+sqrt2)(sqrt2+sqrt5)
pari("P = 1; forstep(e = 1, -1, -2, forstep(f = 1, -1, -2, P = P * (x^2 + (1 + e*a)*(e*a + f*b))))")
pari("P = substpol(substpol(P, a^2, 2), b^2, 5)")
print("octic polynomial of sqrt(u):", pari("P"))
pari("L = polcompositum(P, x^2 + 3)[1]")
print("degree of L:", pari("poldegree(L)"), " irreducible:", pari("polisirreducible(L)"))
print("disc(L) == 120^8:", pari("nfdisc(L) == 120^8"), "  (unramified over k = Q(sqrt-30) iff disc(L) = disc(k)^8)")
pari("G = galoisinit(L)")
print("Gal(L/Q):", pari("galoisidentify(G)"), " (expected [16, 13], the central product of D4 and C4)")
pari("S = galoissubgroups(G)")
out = pari("v = List(); for(i = 1, #S, my(f = galoisfixedfield(G, S[i], 1)); if(poldegree(f) == 2, listput(v, [nfdisc(f), galoisidentify(S[i])]))); Vec(v)")
print("quadratic subfields [disc, id of Gal(L/field)]:")
for t in out: print("   ", t)
print("subgroups of order 2:", pari("sum(i = 1, #S, prod(j = 1, #S[i][2], S[i][2][j]) == 2)"), " of which normal in Gal(L/Q):", pari("sum(i = 1, #S, prod(j = 1, #S[i][2], S[i][2][j]) == 2 && galoisisnormal(G, S[i]) > 0)"))
print("narrow class numbers: Q(sqrt-15)", pari("bnfnarrow(bnfinit(y^2+15)).no"), " Q(sqrt-6)", pari("bnfnarrow(bnfinit(y^2+6)).no"),
      " Q(sqrt10)", pari("bnfnarrow(bnfinit(y^2-10)).no"), "  Cl(Q(sqrt-30)) =", pari("bnfinit(y^2+30).cyc"))
print("six symbols (d_a/p_b):", pari("[kronecker(-3,5), kronecker(-3,2), kronecker(5,3), kronecker(5,2), kronecker(8,3), kronecker(8,5)]"))

# Corollary 3 on all primes p = x^2 + 30 y^2 below N
import math, sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 10**6
def rep(p, n):          # p = s^2 + n t^2 with s, t >= 0, or None
    t = 0
    while n * t * t <= p:
        s2 = p - n * t * t; s = math.isqrt(s2)
        if s * s == s2: return s, t
        t += 1
    return None
def rep10(p):           # p = U^2 - 10 V^2 with U > 0
    V = 0
    while True:
        U2 = p + 10 * V * V; U = math.isqrt(U2)
        if U * U == U2: return U, V
        V += 1
cnt = 0; bad = 0; plus = 0
p = 30
while True:
    p = int(pari(f"nextprime({p}+1)"))
    if p > N: break
    if rep(p, 30) is None: continue
    cnt += 1
    S, T = rep(p, 15); A, B = rep(p, 6); U, V = rep10(p)
    a = int(pari(f"lift(sqrt(Mod(2,{p})))")); b = int(pari(f"lift(sqrt(Mod(5,{p})))"))
    c4 = int(pari(f"kronecker(-(1+{a})*({a}+{b}), {p})")) == 1
    res = []
    for sT in (T, -T):
        for sB in (B, -B):
            for sV in (V, -V):
                c1 = (S + sT) % 8 in (1, 7); c2 = (A + 2 * sB) % 5 in (1, 4); c3 = (U + sV) % 3 == 1
                res.append(c1 == c2 == c3 == c4)
    if not all(res): bad += 1
    plus += c4
print(f"primes p = x^2+30y^2 below {N}: {cnt}; sign +1: {plus}; sign -1: {cnt - plus}; exceptions to (i)<=>(ii)<=>(iii)<=>(iv) (all sign choices): {bad}")
