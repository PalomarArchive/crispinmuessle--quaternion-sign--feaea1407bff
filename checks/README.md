# Numerical checks

Scripts behind the numerical statements in the main README. They need Python 3 with
[cypari2](https://github.com/sagemath/cypari2) (PARI/GP). Class groups are computed with PARI's
`bnfinit`; the table `towers_40000.json` was produced with `bnfcertify` switched on.

| File | What it does |
|---|---|
| `rules_d120.py` | Tests the three rules for d = -120 on every prime p = x² + 30y² below 10⁶, and shows that no congruence on (x, y) works. |
| `conductors_d120.py` | Shows over which quadratic subfields the degree-16 field is abelian, and with what conductor. |
| `certificates_d120.py` | Finds the explicit square roots that link u to generators in ℚ(√-3, √5) and ℚ(√-3, √2). |
| `classify_towers.py` | Classifies Gal(k²/k) for all imaginary quadratic k with 2-class group (2,2) by capitulation (Kisilevsky's method). `python3 classify_towers.py 40000 certify` writes `towers_40000.json`. |
| `towers_40000.json` | The resulting table: 1,925 fields with \|d\| < 40,000. |
| `theorem_Q8.py` | Tests the theorem of the note exactly as stated (odd power, totally positive generator, both primes above pᵢ) on the 362 fields of type Q8, and checks the hypotheses of its Proposition 2. `python3 theorem_Q8.py 100` uses 100 primes per field. |
| `facts_d120.py` | Verifies the facts about d = -120 used in the note: the degree-16 field is unramified over ℚ(√-30) with quaternion group, its Galois group over ℚ, and Corollary 3 for every prime p = x² + 30y² below 10⁶. |
| `example_d255.py` | Checks Example 4 of the note (d = -255). |
| `quaternion_Q8.py` | Tests the general rule on the 362 fields of type Q8, all three choices of the second field. |
| `quaternion_higher.py` | Tests the rule for the deepest sign on the 653 fields of type Q16 to Q256. `python3 quaternion_higher.py 300 64` uses 300 primes per field for the groups of order 64 and more. |
| `dihedral.py` | Tests the replacement rule (sign of a norm) on the 189 fields of dihedral type. |

In every script the Frobenius of p is read off independently of the rule being tested: from the
definition of u for d = -120, and from the ideal class of a prime above p in the biquadratic field
k(√dᵢ) for the general statements.
