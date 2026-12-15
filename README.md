# The quaternion sign of a prime p = x² + 30y²

Machine-checked proofs (Lean 4 with Mathlib) about one concrete piece of class field theory: the
unramified quaternion extension of ℚ(√−30), and a rule that reads its "sign" off a second way of
writing the prime.

**Author:** Crispin Muessle. Found and formalized with AI assistance; see
[How this was made](#how-this-was-made). Nothing here is claimed to be new; see
[Is this new?](#is-this-new)

## The sign

The field k = ℚ(√−30) has class group (2,2). Its Hilbert class field is H = ℚ(√−3, √2, √5), and
above H sits one more unramified extension L, of degree 2 over H, with Gal(L/k) the quaternion
group of order 8 (Kisilevsky 1976; Lemmermeyer 1997 gives explicit generators). A prime
p = x² + 30y² splits completely in H, and its Frobenius in Gal(L/H) = {±1} is what this repository
calls the **sign** of p.

Concretely: choose a and b with a² ≡ 2 and b² ≡ 5 (mod p). The sign of p is +1 exactly when

    u = −(1 + a)(a + b)

is a square mod p. This does not depend on the choice of a and b (result 1 below).

## The rule

| Write p as | The sign is +1 exactly when | Status |
|---|---|---|
| S² + 15T² | S + T ≡ ±1 (mod 8) | proved in Lean (result 5) |
| A² + 6B² | A + 2B ≡ ±1 (mod 5) | checked for all 9,735 primes p = x² + 30y² below 10⁶ |
| U² − 10V² with U > 0 | U + V ≡ 1 (mod 3) | checked for the same 9,735 primes |

Every prime x² + 30y² can be written in all three ways. Two examples:

| p | sign | S² + 15T² | A² + 6B² | U² − 10V² |
|---|---|---|---|---|
| 79 = 7² + 30·1² | +1 | 8² + 15·1², and 8 + 1 = 9 | 5² + 6·3², and 5 + 6 = 11 | 13² − 10·3², and 13 + 3 = 16 |
| 31 = 1² + 30·1² | −1 | 4² + 15·1², and 4 + 1 = 5 | 5² + 6·1², and 5 + 2 = 7 | 11² − 10·3², and 11 + 3 = 14 |

No congruence condition on x and y can give the sign, because L is not abelian over ℚ(√−30).
The rules exist because L is abelian over ℚ(√−15), ℚ(√−6) and ℚ(√10): Gal(L/ℚ) is the central
product of D₄ and C₄, of order 16 (Lemmermeyer 1997), and it has three abelian subgroups of
index 2. The conductors of L over these three fields are (8), (5) and (3) times both real places.

## What the Lean file proves

`QuaternionSign.lean` contains, for a prime p = x² + 30y²:

1. `sign_well_defined`: 2 and 5 are squares mod p, and whether u is a square mod p does not
   depend on which square roots a, b are used.
2. `frobenius_on_explicit_ring`, `frobenius_at_prime_ideal`, `exists_prime_ideal_above`: in the
   explicit ring ℤ[√2, √5, √u] there are prime ideals Q containing p, and modulo every such Q the
   p-th power map is the identity if the sign is +1 and the conjugation √u ↦ −√u if it is −1.
3. `frobenius_fixes_sqrt_iff_sign`, `isArithFrobAt_fixes_sqrt_iff_sign`: the same in an abstract
   setting, including Mathlib's own notion of arithmetic Frobenius.
4. `four_mul_u_mul_mu`: the link to the literature. For the generator μ = (2√2 + √5)(2 + √5)
   printed in Lemmermeyer's Table 2, 4uμ = (√−3 (4 + 3√2 + 2√5 + √2√5))².
5. `sign_eq_of_fifteen`, `sign_eq_of_two_forms`: the first row of the table. For any prime
   p ≡ ±1 (mod 8) written as S² + 15T² with natural numbers S and T, u is a square mod p exactly
   when S + T ≡ ±1 (mod 8). The proof is elementary: one explicit square identity
   (`four_mul_u_mul_eq_sq`), fifth roots of unity (`isSquare_neg_two_mul_five_add_iff`) and
   quadratic reciprocity for Jacobi symbols. It uses no class field theory.

Not proved in Lean:

- that ℚ(√−3, √2, √5, √u) is the unramified quaternion extension of ℚ(√−30) (known from the
  papers below, and checked numerically);
- that every prime x² + 30y² is of the form S² + 15T² (classical: 15 is one of Euler's convenient
  numbers);
- the second and third rows of the table, and the general statement below.

## Checking it

Paste `QuaternionSign.lean` into <https://live.lean-lang.org> (choose "Latest Mathlib"). It was
checked on 2026-12-15 with Lean 4 v4.37.0-rc2: no errors, no warnings, no `sorry`. The
`#print axioms` lines at the end report only `propext`, `Classical.choice` and `Quot.sound`.

The scripts for the numerical statements are in [`checks/`](checks/).

## The general statement (tested, not proved here)

Let k = ℚ(√d) be an imaginary quadratic field whose 2-class group is (2,2), so that d = d₁d₂d₃ is
a product of three prime discriminants, and let k² be its second Hilbert 2-class field. Suppose
Gal(k²/k) is a quaternion or generalized quaternion group, of order 2ⁿ. Let dᵢ be a prime
discriminant for which k(√dᵢ) has cyclic 2-class group (any of the three if n = 3, and exactly one
of them otherwise), let pᵢ be the prime dividing dᵢ, and let F = ℚ(√(dⱼdₖ)) be the quadratic field
of the other two. Then k² is abelian over F and pᵢ splits in F. Let p be a prime that splits
completely in the genus field ℚ(√d₁, √d₂, √d₃), and let 𝔮 be a prime of F above p.

1. The Frobenius of p in Gal(k²/k) lies in the centre {1, z} exactly when an odd power of 𝔮 is
   principal.
2. If 𝔮ᵐ = (α) with m odd, the Frobenius is 1 or z according to whether the Kronecker symbol
   (dᵢ / α mod 𝔓) is +1 or −1. Here 𝔓 is a prime of F above pᵢ, and α mod 𝔓 is read as an integer
   modulo pᵢ (modulo 4 or 8 if pᵢ = 2). If dᵢ < 0 the field F is real, and the symbol has to be
   multiplied by the sign of α at one of the two real places of F, the one for which the product
   is trivial on units.

For d = −120 = (−3)·5·8 this gives the three rows of the table above. Tested, with no exceptions:

- type Q8: all 362 such fields with |d| < 40,000, each of the three choices of F, both primes
  above pᵢ, 40 primes p per field (14,480 primes);
- types Q16 to Q256: all 653 such fields with |d| < 40,000, 40 primes per field, and 300 primes
  per field for the 85 fields of order 64 and more.

For the dihedral types statement 2 is false as it stands. There F is real with fundamental unit
of norm +1, and the Frobenius is 1 exactly when α can be chosen with positive norm. Tested on all
189 fields of dihedral type with |d| < 40,000, 60 primes per field, no exceptions.

Why this should be true, in brief: A = Gal(k²/F) is abelian because the three involutions of
Gal(k(√dᵢ)/ℚ) act on the cyclic group C = Gal(k²/k(√dᵢ)) by −1 (the one fixing k), −1 (the one
fixing ℚ(√dᵢ), whose 2-class group is trivial) and hence +1 (the one fixing F). The inertia groups
of the two primes of F above pᵢ are two different subgroups of order 2 of A, neither inside C.
The fixed field of one of them is cyclic over F, ramified at only one prime above pᵢ (and at one
real place if dᵢ < 0), and the central involution z acts nontrivially on it. Artin reciprocity for
that cyclic extension gives statements 1 and 2. This sketch has not been written out in full or
formalized.

## Is this new?

Results 1 to 4 are classical. Result 5 and the general statement are corollaries of class field
theory, and rules of this kind have a history: H. Cohn's "compositum genus" for quaternion fields
over ℚ (1979), and Kaplan, Williams and Halter-Koch for dihedral fields (1980 to 1985). This
particular rule was not found in print, including in Lemmermeyer's paper, but the search was not
exhaustive and no claim of novelty is made. If you know a reference, please open an issue.

## How this was made

The mathematics in this repository was found and formalized with AI systems, in sessions directed
by the author.

- Claude (Anthropic) found the rule in result 5 and the general statement, wrote the Lean proofs,
  and ran the numerical checks.
- GPT-6.3 Astra (OpenAI) checked the results independently, found the identity in result 4, found
  the first case of the rule beyond Q8 (d = −195), and found the correction for the dihedral
  types.
- Computations were done with PARI/GP.

## License and credit

Apache License 2.0; see [LICENSE](LICENSE). You may use, change and share this freely. If you
redistribute it, or anything built from it, the license requires you to keep the attribution in
[NOTICE](NOTICE), which names the author, Crispin Muessle.

If you use the results, please cite: Crispin Muessle, *The quaternion sign of a prime
p = x² + 30y²* (2026), <https://github.com/crispinmuessle/quaternion-sign>. GitHub's "Cite this
repository" button gives the same reference in BibTeX.

## References

- H. Kisilevsky, Number fields with class number congruent to 4 mod 8 and Hilbert's theorem 94,
  J. Number Theory 8 (1976), 271–279.
- F. Lemmermeyer, Unramified quaternion extensions of quadratic number fields, J. Théor. Nombres
  Bordeaux 9 (1997), 51–68; arXiv:1310.6606.
- D. C. Mayer, The second p-class group of a number field, arXiv:1403.3899.
- H. Cohn, Quaternionic compositum genus, J. Number Theory 11 (1979), 399–411.
- P. Kaplan and K. S. Williams, An Artin character and representations of primes by binary
  quadratic forms, Manuscripta Math. 33 (1980), 339–356.
- F. Halter-Koch, P. Kaplan and K. S. Williams, An Artin character and representations of primes
  by binary quadratic forms II, Manuscripta Math. 37 (1982), 357–381.
