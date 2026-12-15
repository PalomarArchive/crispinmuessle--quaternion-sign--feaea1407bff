import cypari2, json
pari = cypari2.Pari(); pari.allocatemem(3 * 10**9, silent=True)
# H = Q(sqrt -3, sqrt 5, sqrt 2), variable y; polynomials to solve are in x
pari("Hp = subst(polcompositum(polcompositum(x^2+3, x^2-5)[1], x^2-2)[1], x, y); H = nfinit(Hp); 1")
pari("c = nfroots(H, x^2+3)[1]; b = nfroots(H, x^2-5)[1]; a = nfroots(H, x^2-2)[1]; 1")
pari("u = -(1+a)*(a+b); 1")
pari("B8 = [1, a, b, c, a*b, a*c, b*c, a*b*c]; MB = matconcat(vector(8, i, nfalgtobasis(H, B8[i])));1")
pari("coords(z) = matsolve(MB, nfalgtobasis(H, z))~")
pari("sq(z) = my(r = nfroots(H, x^2 - z)); if(#r, coords(r[1]), 0)")
names = "[1, a, b, c, ab, ac, bc, abc]   (a = sqrt 2, b = sqrt 5, c = sqrt -3)"
print("basis order:", names)
cands = {
 "nu3 = c*eps5*(3 + c*b)/2      [in Q(sqrt-3,sqrt5), for F = Q(sqrt-15)]": "c*(1+b)/2*(3+c*b)/2",
 "nu3' = c*eps5*(3 - c*b)/2": "c*(1+b)/2*(3-c*b)/2",
 "nu2 = (2+a)*(2 + c*a)         [in Q(sqrt-3,sqrt2), for F = Q(sqrt-6)]": "(2+a)*(2+c*a)",
 "nu2' = (2+a)*(2 - c*a)": "(2+a)*(2-c*a)",
}
for name, expr in cands.items():
    for s in ("", "-"):
        r = pari(f"sq({s}u*({expr}))")
        if r != 0:
            print(f"SQUARE:  {s if s else '+'}u * [{name}]  = (", r, ")^2")
        else:
            print(f"not a square: {s if s else '+'}u * [{name}]")
