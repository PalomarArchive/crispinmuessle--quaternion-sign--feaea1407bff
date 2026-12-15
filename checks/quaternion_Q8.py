"""Test the second-form rule on every imaginary quadratic field with Cl_2 = (2,2) and Gal(k^2/k) = Q8, |d| < 40000.

sign(p)   : read off the class of a prime above p in k1 = Q(sqrt d1, sqrt(d2 d3))  (Cl_2(k1) is cyclic of order 4;
            +1 iff the class has odd order).  No reference to any quadratic form.
symbol_i  : F = Q(sqrt(dj dk)), (alpha) = (prime above p)^odd, reduce alpha modulo a prime of F above p_i,
            take the Kronecker symbol (d_i / alpha); for real F multiply by the sign of alpha in a real embedding.
"""
import cypari2, json, sys, time
pari = cypari2.Pari(); pari.allocatemem(3 * 10**9, silent=True)
NPR = int(sys.argv[1]) if len(sys.argv) > 1 else 40
import os
data = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'towers_40000.json')))
Q8 = sorted(((int(d), v['pd']) for d, v in data.items() if v['G'] == 'Q' and v['order'] == 8), key=lambda t: -t[0])
print("Q8 fields:", len(Q8), flush=True)
for line in [
  "primeof(di) = if(di % 2 == 0, 2, abs(di))",
  "oddpart(n) = n >> valuation(n, 2)",
  "esign(s0, t0, D) = if(s0 >= 0 && t0 >= 0, 1, if(s0 <= 0 && t0 <= 0, -1, if(s0^2 > D * t0^2, sign(s0), sign(t0))))",
  "clorder(cyc, e) = my(o = 1); for(i = 1, #cyc, o = lcm(o, cyc[i] / gcd(cyc[i], e[i]))); o",
  "sgnK(K1, p) = my(P = idealprimedec(K1, p)[1], e = bnfisprincipal(K1, P, 0), o = clorder(K1.cyc, e)); if(o % 2, 1, if(o % 4 == 2, -1, 0))",
  "sym(F, D, p, di) = my(P = idealprimedec(F, p)[1], m = oddpart(F.no), v = bnfisprincipal(F, idealpow(F, P, m), 3), al, q = primeof(di), res = List(), r, x, aa, ch, sg); if(v[1] != 0 * v[1], return([0])); al = lift(nfbasistoalg(F, v[2])); if(q == 2, r = sqrt(D + O(2^14)), r = lift(sqrt(Mod(D, q)))); forstep(s = 1, -1, -2, if(q == 2, x = subst(al, y, s * r); aa = truncate(x) % 8; ch = kronecker(di, aa), x = subst(al, y, Mod(s * r, q)); aa = lift(x); ch = kronecker(aa, q)); if(D < 0, listput(res, ch), forstep(t = 1, -1, -2, sg = esign(polcoeff(al, 0), t * polcoeff(al, 1), D); listput(res, ch * sg)))); Vec(res)",
]: pari(line)

t0 = time.time(); bad = []; summary = {"fields": 0, "primes": 0, "imag_ok": 0, "imag_tot": 0, "real_ok": 0, "real_tot": 0}
pairing = {}
for n, (d, pd) in enumerate(Q8):
    d1, d2, d3 = pd
    pari(f"K1 = bnfinit(polcompositum(y^2 - ({d1}), y^2 - ({d2*d3}))[1], 1); 1")
    cyc2 = [int(c) for c in pari("K1.cyc") if int(c) % 2 == 0]
    assert len(cyc2) == 1 and (cyc2[0] // (cyc2[0] & -cyc2[0])) * 4 == cyc2[0] or cyc2[0] % 8 == 4, (d, cyc2)
    Fs = []
    for i in range(3):
        j, k = [t for t in range(3) if t != i]
        D = pd[j] * pd[k]
        pari(f"F{i} = bnfinit(y^2 - ({D}), 1); 1")
        Fs.append(D)
    # primes splitting completely in the genus field
    ps = []; p = 2
    while len(ps) < NPR:
        p = int(pari(f"nextprime({p}+1)"))
        if d % p and all(int(pari(f"kronecker({x},{p})")) == 1 for x in pd): ps.append(p)
    stats = [None] * 3
    for p in ps:
        s = int(pari(f"sgnK(K1, {p})")); assert s != 0, (d, p)
        for i in range(3):
            v = [int(t) for t in pari(f"sym(F{i}, {Fs[i]}, {p}, {pd[i]})")]
            if v == [0]: bad.append((d, i, p, "even class")); continue
            if stats[i] is None: stats[i] = [0] * len(v)
            for c, t in enumerate(v): stats[i][c] += (t == s)
    summary["fields"] += 1; summary["primes"] += len(ps)
    for i in range(3):
        st = stats[i]
        if len(st) == 2:
            summary["imag_tot"] += 1
            if st == [len(ps)] * 2: summary["imag_ok"] += 1
            else: bad.append((d, pd, i, st))
        else:
            summary["real_tot"] += 1
            good = tuple(c for c in range(4) if st[c] == len(ps))
            # the rule: a prime above p_i paired with the right real place gives the sign; (0,3) or (1,2)
            if set(good) >= {0, 3} or set(good) >= {1, 2}:
                summary["real_ok"] += 1
                if len(good) == 2: pairing[good] = pairing.get(good, 0) + 1
            else: bad.append((d, pd, i, st))
    if n % 60 == 0: print(n, d, pd, stats, round(time.time() - t0), "s", flush=True)
print("SUMMARY", summary)
print("real second fields: which pairing (prime above p_i, real place) carries the sign, among candidates [(+r,+emb),(+r,-emb),(-r,+emb),(-r,-emb)]:", pairing)
print("exceptions:", len(bad)); print(bad[:20])
