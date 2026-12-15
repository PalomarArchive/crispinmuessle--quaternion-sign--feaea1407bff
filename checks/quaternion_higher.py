"""Deepest-sign rule for ALL quaternion-type fields (Q8, Q16, Q32, ...), |d| < 40000, Cl_2 = (2,2).

i   = index of the 'cyclic' field k(sqrt d_i)  (its 2-class group is cyclic of order |G|/2)
F   = Q(sqrt(d_j d_k)).  Claim: for a prime p that splits completely in the genus field,
      (a) the Frobenius of p in Gal(k^2/k) lies in the centre {1, z}  <=>  (prime of F above p)^odd is principal;
      (b) in that case it is 1 or z according to the Kronecker symbol (d_i / alpha mod P_i), alpha a generator
          (times the sign of alpha at the paired real place when F is real).
Frobenius is read off independently from the class of a prime above p in k(sqrt d_i).
"""
import cypari2, json, sys, time
pari = cypari2.Pari(); pari.allocatemem(3 * 10**9, silent=True)
NPR = int(sys.argv[1]) if len(sys.argv) > 1 else 40
MINORD = int(sys.argv[2]) if len(sys.argv) > 2 else 16
import os
data = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'towers_40000.json')))
FL = sorted(((int(d), v) for d, v in data.items() if v['G'] == 'Q' and v['order'] >= MINORD), key=lambda t: -t[0])
print("fields:", len(FL), flush=True)
for line in [
  "primeof(di) = if(di % 2 == 0, 2, abs(di))",
  "oddpart(n) = n >> valuation(n, 2)",
  "esign(s0, t0, D) = if(s0 >= 0 && t0 >= 0, 1, if(s0 <= 0 && t0 <= 0, -1, if(s0^2 > D * t0^2, sign(s0), sign(t0))))",
  "clorder(cyc, e) = my(o = 1); for(i = 1, #cyc, o = lcm(o, cyc[i] / gcd(cyc[i], e[i]))); o",
  "ord2(K1, p) = my(P = idealprimedec(K1, p)[1], e = bnfisprincipal(K1, P, 0), o = clorder(K1.cyc, e)); 2^valuation(o, 2)",
  "sym(F, D, p, di) = my(P = idealprimedec(F, p)[1], m = oddpart(F.no), v = bnfisprincipal(F, idealpow(F, P, m), 3), al, q = primeof(di), res = List(), r, x, aa, ch, sg); if(v[1] != 0 * v[1], return([0])); al = lift(nfbasistoalg(F, v[2])); if(q == 2, r = sqrt(D + O(2^14)), r = lift(sqrt(Mod(D, q)))); forstep(s = 1, -1, -2, if(q == 2, x = subst(al, y, s * r); aa = truncate(x) % 8; ch = kronecker(di, aa), x = subst(al, y, Mod(s * r, q)); aa = lift(x); ch = kronecker(aa, q)); if(D < 0, listput(res, ch), forstep(t = 1, -1, -2, sg = esign(polcoeff(al, 0), t * polcoeff(al, 1), D); listput(res, ch * sg)))); Vec(res)",
]: pari(line)
t0 = time.time(); bad = []; tot = {"fields": 0, "primes": 0, "central": 0, "noncentral": 0, "a_fail": 0, "b_ok_fields": 0}
byorder = {}
for n, (d, v) in enumerate(FL):
    pd = v['pd']; order = v['order']
    cyc_idx = [i for i in range(3) if v['fields'][i]['cyc2'] == [order // 2]]
    assert len(cyc_idx) == 1, (d, v)
    i = cyc_idx[0]; j, k = [t for t in range(3) if t != i]
    D = pd[j] * pd[k]
    pari(f"K1 = bnfinit(polcompositum(y^2 - ({pd[i]}), y^2 - ({D}))[1], 1); F = bnfinit(y^2 - ({D}), 1); 1")
    ps = []; p = 2
    while len(ps) < NPR:
        p = int(pari(f"nextprime({p}+1)"))
        if d % p and all(int(pari(f"kronecker({x},{p})")) == 1 for x in pd): ps.append(p)
    stats = None; ncen = 0
    for p in ps:
        o2 = int(pari(f"ord2(K1, {p})"))
        sv = [int(t) for t in pari(f"sym(F, {D}, {p}, {pd[i]})")]
        principal = sv != [0]
        if principal != (o2 <= 2): tot["a_fail"] += 1; bad.append((d, pd, p, "a", o2, sv)); continue
        if not principal: tot["noncentral"] += 1; continue
        ncen += 1; tot["central"] += 1
        s = 1 if o2 == 1 else -1
        if stats is None: stats = [0] * len(sv)
        for c, t in enumerate(sv): stats[c] += (t == s)
    tot["fields"] += 1; tot["primes"] += len(ps)
    if stats is None:
        tot["no_central_prime_tested"] = tot.get("no_central_prime_tested", 0) + 1; ok = True
    else:
        ok = (len(stats) == 2 and stats == [ncen] * 2) or (len(stats) == 4 and sum(1 for c in stats if c == ncen) >= 2)
        if ok: tot["b_ok_fields"] += 1
        else: bad.append((d, pd, order, "b", ncen, stats))
    key = (order, 'real F' if D > 0 else 'imag F'); byorder.setdefault(key, [0, 0]); byorder[key][0] += 1; byorder[key][1] += (stats is not None and ok)
    if n % 100 == 0: print(n, d, pd, "order", order, "F disc", D, "central primes", ncen, stats, round(time.time() - t0), "s", flush=True)
print("TOTAL", tot); print("by order / type of F: [fields, fields with at least one central prime tested and rule (b) correct on all of them]", byorder)
print("exceptions:", len(bad)); print(bad[:12])
