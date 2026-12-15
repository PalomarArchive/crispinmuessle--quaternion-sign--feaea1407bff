"""Numerical check of Theorem 1 and Proposition 2 of the note (note/compositum_genus.pdf), exactly as stated.

Fields: every imaginary quadratic field with |d| < 40000, Cl_2 = (2,2) and Gal(k^2/k) quaternion of order 8
        (towers_40000.json), d = d1 d2 d3 with prime discriminants d1, d2, d3.
For each field this script checks
  (H)  exactly one d_a is negative and the Kronecker symbols (d_a / p_b) are -1 for all a != b,
  (P)  for i = 1, 2, 3 and F = Q(sqrt(d_j d_l)): the narrow class number of F is twice an odd number,
  (T)  for the first NPR primes p that split completely in K = Q(sqrt d1, sqrt d2, sqrt d3), for i = 1, 2, 3:
       a prime P of F above p has P^h = (alpha) with h odd and alpha totally positive (if F is real), and
       the Kronecker symbol (d_i / alpha mod q^m) is the same for both primes q of F above p_i and equals the sign of p.
The sign of p is computed without any reference to F: k1 = Q(sqrt d1, sqrt(d2 d3)) is an unramified quadratic
extension of k with cyclic 2-class group of order 4, so L = k^2 is its Hilbert 2-class field, and p splits completely
in L exactly when the primes of k1 above p have classes of odd order.

Usage: python3 theorem_Q8.py [NPR]      (default 40)
"""
import cypari2, json, sys, os, time
pari = cypari2.Pari(); pari.allocatemem(3 * 10**9, silent=True)
NPR = int(sys.argv[1]) if len(sys.argv) > 1 else 40
here = os.path.dirname(os.path.abspath(__file__))
path = os.path.join(here, 'towers_40000.json')
if not os.path.exists(path): path = os.path.join(here, '..', 'checks', 'towers_40000.json')
data = json.load(open(path))
Q8 = sorted(((int(d), v['pd']) for d, v in data.items() if v['G'] == 'Q' and v['order'] == 8), key=lambda t: -t[0])
print("fields:", len(Q8), " primes per field:", NPR, flush=True)
for line in [
  "primeof(di) = if(di % 2 == 0, 2, abs(di))",
  "oddpart(n) = n >> valuation(n, 2)",
  "clorder(cyc, e) = my(o = 1); for(i = 1, #cyc, o = lcm(o, cyc[i] / gcd(cyc[i], e[i]))); o",
  "sgnK(K1, p) = my(P = idealprimedec(K1, p)[1], e = bnfisprincipal(K1, P, 0), o = clorder(K1.cyc, e)); if(o % 2, 1, if(o % 4 == 2, -1, 0))",
  # totally positive generator of P^h, h = odd part of the class number of F; 0 if P^h is not principal,
  # -1 if it is principal but has no totally positive generator
  "tpgen(F, D, p) = my(P = idealprimedec(F, p)[1], h = oddpart(F.no), v = bnfisprincipal(F, idealpow(F, P, h), 3), al, a0, a1, ep); if(v[1] != 0 * v[1], return(0)); al = lift(nfbasistoalg(F, v[2])); if(D > 0, a0 = polcoeff(al, 0); a1 = polcoeff(al, 1); if(a0^2 - D * a1^2 < 0, ep = lift(F.fu[1]); if(polcoeff(ep, 0)^2 - D * polcoeff(ep, 1)^2 != -1, return(-1)); al = lift(Mod(al * ep, y^2 - D))); if(polcoeff(al, 0) < 0, al = -al)); al",
  # Kronecker symbols (d_i / alpha mod q^m) at the two primes q of F above p_i
  "symq(al, D, di) = my(q = primeof(di), r, res = List(), x, bb); if(q == 2, r = sqrt(D + O(2^24)); forstep(s = 1, -1, -2, x = subst(al, y, s * r); if(valuation(x, 2) != 0, error(\"not a unit\")); bb = truncate(x) % 8; listput(res, kronecker(di, bb))), r = lift(sqrt(Mod(D, q))); forstep(s = 1, -1, -2, bb = lift(subst(al, y, Mod(s * r, q))); if(bb == 0, error(\"not a unit\")); listput(res, kronecker(di, bb)))); Vec(res)",
  "normal(al, D) = polcoeff(al, 0)^2 - D * polcoeff(al, 1)^2",
]: pari(line)

t0 = time.time(); bad = []; tests = 0; primes = 0; plus = 0; minus = 0
for n, (d, pd) in enumerate(Q8):
    # (H)
    if sum(1 for x in pd if x < 0) != 1: bad.append((d, pd, "signs"))
    for a in range(3):
        for b in range(3):
            if a != b:
                pb = 2 if pd[b] % 2 == 0 else abs(pd[b])
                if int(pari(f"kronecker({pd[a]},{pb})")) != -1: bad.append((d, pd, "symbol", a, b))
    d1, d2, d3 = pd
    pari(f"K1 = bnfinit(polcompositum(y^2 - ({d1}), y^2 - ({d2*d3}))[1], 1); 1")
    cyc2 = sorted(int(c) & -int(c) for c in pari("K1.cyc") if int(c) % 2 == 0)
    if cyc2 != [4]: bad.append((d, pd, "Cl_2(k1)", cyc2))
    Ds = []
    for i in range(3):
        j, l = [t for t in range(3) if t != i]
        D = pd[j] * pd[l]; Ds.append(D)
        pari(f"F{i} = bnfinit(y^2 - ({D}), 1); 1")
        # (P)
        hn = int(pari(f"bnfnarrow(F{i}).no"))
        if hn % 4 != 2: bad.append((d, pd, "narrow class number", i, hn))
        if (D > 0) != (pd[i] < 0): bad.append((d, pd, "real/imaginary", i))
    ps = []; p = 2
    while len(ps) < NPR:
        p = int(pari(f"nextprime({p}+1)"))
        if d % p and all(int(pari(f"kronecker({x},{p})")) == 1 for x in pd): ps.append(p)
    for p in ps:
        s = int(pari(f"sgnK(K1, {p})"))
        if s == 0: bad.append((d, p, "sign undefined")); continue
        primes += 1; plus += (s == 1); minus += (s == -1)
        for i in range(3):
            pari(f"al = tpgen(F{i}, {Ds[i]}, {p}); 1")
            if int(pari("type(al) == \"t_INT\" && (al == 0 || al == -1)")):
                bad.append((d, pd, i, p, "no odd power with a totally positive generator")); continue
            nm = pari(f"normal(al, {Ds[i]})")
            if int(pari(f"valuation({nm}, {p}) % 2 == 0 || {nm} != {p}^valuation({nm}, {p})")): bad.append((d, pd, i, p, "norm", str(nm)))
            v = [int(t) for t in pari(f"symq(al, {Ds[i]}, {pd[i]})")]
            tests += 1
            if not (v[0] == v[1] == s): bad.append((d, pd, i, p, v, s))
    if n % 60 == 0: print(n, d, pd, "exceptions so far:", len(bad), round(time.time() - t0), "s", flush=True)
print("SUMMARY: fields", len(Q8), "primes", primes, "(sign +1:", plus, ", sign -1:", minus, ") tests of the theorem", tests)
print("exceptions:", len(bad)); print(bad[:20])
