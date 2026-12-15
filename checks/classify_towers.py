"""Classify the 2-class field tower group G = Gal(k^2/k) of imaginary quadratic fields k with
Cl_2(k) = (2,2) WITHOUT building the top field, by Kisilevsky's capitulation method:

  for each of the three unramified quadratic extensions F_i = k(sqrt(d_i)) record
    - how many of the 4 classes of Cl_2(k) become principal in F_i  (2 or 4)
    - if 2: whether the capitulating class is a norm from F_i (type A) or not (type B)
    - the 2-class group of F_i

  transfer-kernel table (verified separately by brute force on the abstract groups):
    (2,2) abelian : 4,4,4
    Q8            : 2A,2A,2A
    D_{2^n}       : 4 at the cyclic one, 2B,2B
    Q_{2^n}, n>=4 : 2A at the cyclic one, 2B,2B
    SD_{2^n}      : 2B,2B,2B
  order of G = 2 * max h_2(F_i)   (4 in the abelian case)

usage: python3 classify_towers.py BOUND [certify]      (writes towers_BOUND.json)
"""
import sys, json, time
import cypari2

pari = cypari2.Pari()
pari.allocatemem(3 * 10**9, silent=True)

GP = r"""
primediscs(d) = my(n = abs(d), odd = n >> valuation(n,2), fa = factor(odd)[,1], v = List(), pr = 1);
  for(i=1,#fa, my(p = fa[i], ps = if(p%4==1, p, -p)); listput(v, ps); pr *= ps);
  if(n%2==0, listput(v, d/pr)); Vec(v);

twotors(k) = my(cyc = k.cyc, gens = k.gen, t = List());
  for(i=1,#cyc, if(cyc[i]%2==0, listput(t, idealpow(k, gens[i], cyc[i]/2)))); Vec(t);

primein(k, d, c) = my(ec = bnfisprincipal(k, c, 0));
  forprime(l = 3, 10^7, if(kronecker(d, l) == 1, my(P = idealprimedec(k, l)[1]); if(bnfisprincipal(k, P, 0) == ec, return(l)))); 0;

twopart(v) = vector(#v, i, 2^valuation(v[i], 2));

capit(d, cert) = my(k = bnfinit(y^2 - d, 1), t = twotors(k), A = t[1], B = t[2], cls = [A, B, idealmul(k, A, B)],
    pd = primediscs(d), ls = vector(3, j, primein(k, d, cls[j])), res = vector(3));
  if(cert, bnfcertify(k));
  for(i = 1, 3,
    my(di = pd[i], rnf = rnfinit(k, x^2 - di), F = bnfinit(rnf.polabs, 1), cap = vector(3));
    if(cert, bnfcertify(F));
    for(j = 1, 3,
      my(tw = idealtwoelt(k, cls[j]), al = rnfeltup(rnf, nfbasistoalg(k, tw[2])), IF = idealhnf(F, tw[1], al));
      cap[j] = (bnfisprincipal(F, IF, 0) == 0));
    res[i] = [di, cap, vector(3, j, kronecker(di, ls[j])), twopart(F.cyc)]);
  [pd, ls, res];

is22(d) = my(c = quadclassunit(d).cyc, t = select(x -> x%2==0, c)); #t == 2 && t[1]%4 != 0 && t[2]%4 != 0;
"""
for stmt in GP.split(";\n\n"):
    s = " ".join(stmt.split())
    if s:
        pari(s.rstrip(";"))


def classify(rec):
    """rec = [pd, ls, res] -> dict with type/order and per-field data."""
    pd = [int(v) for v in rec[0]]
    fields = []
    for r in rec[2]:
        di = int(r[0]); cap = [int(v) for v in r[1]]; sym = [int(v) for v in r[2]]
        cyc2 = sorted([int(v) for v in r[3] if int(v) > 1], reverse=True)
        h2 = 1
        for c in cyc2: h2 *= c
        ker = 1 + sum(cap)
        typ = ""
        if ker == 2:
            j0 = cap.index(1)
            typ = "A" if sym[j0] == 1 else "B"
        fields.append(dict(di=di, ker=ker, typ=typ, cyc2=cyc2, h2=h2))
    kers = sorted(f["ker"] for f in fields)
    n4 = kers.count(4)
    hmax = max(f["h2"] for f in fields)
    if n4 == 3:
        G, order = "V4", 4
    else:
        order = 2 * hmax
        if n4 == 1:
            G = "D"
        elif n4 == 0:
            types = sorted(f["typ"] for f in fields)
            if types == ["A", "A", "A"]:
                G = "Q"
            elif types == ["A", "B", "B"]:
                G = "Q"
            elif types == ["B", "B", "B"]:
                G = "SD"
            else:
                G = "?" + "".join(types)
        else:
            G = "?n4=%d" % n4
    return dict(pd=pd, fields=fields, G=G, order=order)


if __name__ == "__main__":
    bound = int(sys.argv[1]); cert = 1 if len(sys.argv) > 2 else 0
    out = {}; t0 = time.time(); n = 0
    for m in range(3, bound):
        d = -m
        if not int(pari(f"isfundamental({d})")): continue
        if int(pari(f"omega({d})")) != 3: continue
        if not int(pari(f"is22({d})")): continue
        rec = pari(f"capit({d},{cert})")
        c = classify(rec); out[d] = c; n += 1
        if n % 50 == 0:
            print(f"... {n} fields, d={d}, {time.time()-t0:.0f}s", file=sys.stderr, flush=True)
    json.dump(out, open(f"towers_{bound}.json", "w"))
    from collections import Counter
    print("fields:", n, " time: %.0fs" % (time.time() - t0))
    print(Counter((c["G"], c["order"]) for c in out.values()))
