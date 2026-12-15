"""Dihedral-type fields: test Astra's replacement rule (narrow classes / sign of the norm).
For D-type k, the cyclic index i has d_i < 0, F = Q(sqrt(dj dk)) is real with fundamental unit of norm +1.
Claim: for p splitting completely in the genus field, with q a prime of F above p:
  Frobenius central  <=>  q^odd principal;  and then Frobenius = 1 iff the generator can be taken totally positive
  (norm > 0), = z iff every generator has negative norm."""
import cypari2, json, sys, time
pari = cypari2.Pari(); pari.allocatemem(3 * 10**9, silent=True)
NPR = int(sys.argv[1]) if len(sys.argv) > 1 else 60
import os
data = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'towers_40000.json')))
FL = sorted(((int(d), v) for d, v in data.items() if v['G'] == 'D'), key=lambda t: -t[0])
print("D fields:", len(FL), flush=True)
for line in [
  "oddpart(n) = n >> valuation(n, 2)",
  "clorder(cyc, e) = my(o = 1); for(i = 1, #cyc, o = lcm(o, cyc[i] / gcd(cyc[i], e[i]))); o",
  "ord2(K1, p) = my(P = idealprimedec(K1, p)[1], e = bnfisprincipal(K1, P, 0), o = clorder(K1.cyc, e)); 2^valuation(o, 2)",
  "nrm(F, p) = my(P = idealprimedec(F, p)[1], m = oddpart(F.no), v = bnfisprincipal(F, idealpow(F, P, m), 3)); if(v[1] != 0 * v[1], 0, sign(nfeltnorm(F, v[2])))",
]: pari(line)
tot = {"fields": 0, "primes": 0, "central": 0, "a_fail": 0, "b_fail": 0}; bad = []; shapes = {}
for n, (d, v) in enumerate(FL):
    pd = v['pd']; order = v['order']
    cyc_idx = [i for i in range(3) if v['fields'][i]['cyc2'] == [order // 2]]
    shapes[(order, len(cyc_idx))] = shapes.get((order, len(cyc_idx)), 0) + 1
    # choose the cyclic index with d_i < 0 (F real)
    cand = [i for i in cyc_idx if pd[i] < 0]
    if not cand: bad.append((d, pd, order, "no negative cyclic index", cyc_idx)); continue
    i = cand[0]; j, k = [t for t in range(3) if t != i]
    D = pd[j] * pd[k]
    pari(f"K1 = bnfinit(polcompositum(y^2 - ({pd[i]}), y^2 - ({D}))[1], 1); F = bnfinit(y^2 - ({D}), 1); 1")
    un = int(pari("sign(nfeltnorm(F, F.fu[1]))"))
    ps = []; p = 2
    while len(ps) < NPR:
        p = int(pari(f"nextprime({p}+1)"))
        if d % p and all(int(pari(f"kronecker({x},{p})")) == 1 for x in pd): ps.append(p)
    for p in ps:
        o2 = int(pari(f"ord2(K1, {p})")); s = int(pari(f"nrm(F, {p})"))
        tot["primes"] += 1
        if (s != 0) != (o2 <= 2): tot["a_fail"] += 1; bad.append((d, pd, p, "a", o2, s)); continue
        if s == 0: continue
        tot["central"] += 1
        if (s == 1) != (o2 == 1): tot["b_fail"] += 1; bad.append((d, pd, p, "b", o2, s, "unit norm", un))
    tot["fields"] += 1
print("TOTAL", tot); print("(order, number of cyclic indices):", shapes)
print("exceptions:", len(bad)); print(bad[:10])
