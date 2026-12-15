import cypari2, json
pari = cypari2.Pari(); pari.allocatemem(3 * 10**9, silent=True)
pari("P16 = x^16 - 4*x^15 + 10*x^14 - 4*x^13 - 24*x^12 + 80*x^11 - 78*x^10 - 10*x^9 + 181*x^8 - 220*x^7 + 132*x^6 + 10*x^5 - 19*x^4 - 26*x^3 + 25*x^2 - 6*x + 1; 1")
print("== which quadratic subfields F make L/F abelian, and with what conductor ==")
for m in (-3, 5, 2, -15, -6, 10, -30):
    pari(f"bnf = bnfinit(y^2 - ({m}), 1); 1")
    cert = int(pari("bnfcertify(bnf)"))
    pari("fa = nffactor(bnf, P16); rel = fa[1,1]; 1")
    ab = int(pari("rnfisabelian(bnf, rel)"))
    line = f"F = Q(sqrt {m}): h = {pari('bnf.no')} (certified {cert}); L/F abelian: {bool(ab)}"
    if ab:
        pari("rc = rnfconductor(bnf, rel); f0 = rc[1][1]; 1")
        line += f"; conductor norm {pari('idealnorm(bnf, f0)')}, infinite part {pari('rc[1][2]')}; Gal(L/F) = {pari('rc[2].cyc')} / subgroup -> {pari('matsnf(rc[3],4)')}"
        fac = pari("idealfactor(bnf, f0)")
        nfac = int(pari("#idealfactor(bnf, f0)~"))
        parts = [f"prime above {pari(f'idealfactor(bnf, f0)[{i+1},1].p')} ^ {pari(f'idealfactor(bnf, f0)[{i+1},2]')}" for i in range(nfac)]
        line += "; conductor = " + " * ".join(parts)
    print(line)
