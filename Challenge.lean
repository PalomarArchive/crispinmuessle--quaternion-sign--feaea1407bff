module

public import Mathlib

/-!
# The quaternion sign of a prime p = x² + 30y² — statements

This file states the results that are proved in `Solution.lean`.  It contains the definitions
of the explicit rings and the statements of the theorems.  The nine results listed below are
stated with `sorry`; the short helper `root_sq`, which the definition of `conj` uses, keeps its
proof.  Comparator checks that `Solution.lean` proves exactly these statements, `root_sq`
included.

## Background

The field k = ℚ(√-30) has class group (2,2) and Hilbert class field H = ℚ(√-3, √2, √5).  Above H
there is an unramified extension L of k with Gal(L/k) the quaternion group of order 8
(Kisilevsky 1976; Lemmermeyer 1997 gives explicit generators).  A prime p = x² + 30y² splits
completely in H, and its Frobenius in Gal(L/H) = {±1} is called here the *sign* of p.

Concretely: for a prime p = x² + 30y², choose a, b in ℤ/pℤ with a² = 2 and b² = 5.  The sign of p
is +1 when u = -(1 + a)(a + b) is a square mod p and -1 otherwise.

## What is stated

1. `sign_well_defined`: for a prime p = x² + 30y², square roots of 2 and 5 exist mod p, and
   whether u is a square mod p does not depend on which square roots are used.
2. `frobenius_on_explicit_ring`, `frobenius_at_prime_ideal`, `exists_prime_ideal_above`: in the
   explicit ring ℤ[√2, √5, √u] (`Zsqrt25u`, built by adjoining roots of X² - 2, X² - 5 and
   X² - u), there are prime ideals containing p, and modulo any such prime ideal Q, or in any
   integral domain of characteristic p receiving the ring, the p-th power map agrees with the
   identity when the sign is +1 and with the conjugation √u ↦ -√u (`conj`) when it is -1.
3. `frobenius_fixes_sqrt_iff_sign`, `isArithFrobAt_fixes_sqrt_iff_sign`: the same statement in an
   abstract setting: in any integral domain S over a ring R containing square roots of 2 and 5,
   a Frobenius at a prime above p (in the second version, Mathlib's `AlgHom.IsArithFrobAt`)
   fixes a square root z of u that is not in the prime exactly when the sign is +1.
4. `four_mul_u_mul_mu`: a polynomial identity.  In any commutative ring with a² = 2, b² = 5 and
   c² = -3, 4·u·μ = (c(4 + 3a + 2b + ab))², where μ = (2a + b)(2 + b) is the generator listed for
   discriminant -120 in Table 2 of Lemmermeyer (1997).  So u and Lemmermeyer's generator differ
   by a square once √-3 is adjoined.
5. `sign_eq_of_fifteen`: for any prime p ≡ ±1 (mod 8) written p = S² + 15T² with natural numbers
   S, T, u is a square mod p exactly when S + T ≡ ±1 (mod 8).  `sign_eq_of_two_forms` combines
   this with p = x² + 30y² (every such prime is ±1 mod 8).

## What is not stated

* That ℚ(√-3, √2, √5, √u) is the unramified quaternion extension L of ℚ(√-30).  This is known
  from the literature (result 4 connects u to Lemmermeyer's generator) and was checked
  numerically for all 9,735 primes p = x² + 30y² below 10⁶; it is not formalized.  So the Lean
  statements show that the square class of u is a well-defined Frobenius sign in the explicit
  ring, and give a rule for it; the identification of that ring with L is outside the
  formalization.
* That every prime x² + 30y² can be written as S² + 15T² (classical; 15 is one of Euler's
  convenient numbers).  `sign_eq_of_two_forms` takes both representations as hypotheses.
* The general theorem for unramified quaternion extensions of imaginary quadratic fields, of
  which result 5 is one case.  It is proved on paper in `note/compositum_genus.pdf` and is not
  formalized.

Results 1 to 4 are classical.  Result 5 follows from class field theory; the Lean proof of it is
elementary (an explicit square identity, fifth roots of unity, and quadratic reciprocity for
Jacobi symbols).  Rules of this kind go back to H. Cohn (1979) and Kaplan and Williams (1980);
this particular rule was not found in print, and no claim of novelty is made.

Author: Crispin Muessle.  The proofs were written by Claude (Anthropic), with independent
checks by GPT-6.3 Astra (OpenAI); see `formalization.yaml` and the README.
-/

@[expose] public section

namespace QuaternionSign

/-- **Result 1.**  For a prime p = x² + 30y²: square roots of 2 and 5 exist mod p, and the square
class of u = -(1 + a)(a + b) is the same for every choice of square roots a of 2 and b of 5. -/
theorem sign_well_defined {p : ℕ} [hp : Fact p.Prime] {x y : ℤ}
    (h : (p : ℤ) = x ^ 2 + 30 * y ^ 2) :
    (∃ a b : ZMod p, a ^ 2 = 2 ∧ b ^ 2 = 5) ∧
    ∀ a b a' b' : ZMod p, a ^ 2 = 2 → b ^ 2 = 5 → a' ^ 2 = 2 → b' ^ 2 = 5 →
      (IsSquare (-(1 + a) * (a + b)) ↔ IsSquare (-(1 + a') * (a' + b'))) := by
  sorry

/-- **Result 3.**  Let S be an integral domain that is an algebra over a ring R, P a prime ideal
of S, and φ an R-algebra endomorphism of S with φ s ≡ s ^ p (mod P) for all s, where
p = x² + 30y² is prime.  Let ρ : R → ZMod p be a ring homomorphism whose kernel is P ∩ R, and let
r2, r5 ∈ R be square roots of 2 and 5.  If z ∈ S, z ∉ P, squares to u = -(1 + r2)(r2 + r5), then
φ fixes z exactly when -(1 + a)(a + b) is a square mod p, for any square roots a of 2 and b of 5
mod p. -/
theorem frobenius_fixes_sqrt_iff_sign {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    [Algebra R S] {p : ℕ} [Fact p.Prime] {x y : ℤ} (h : (p : ℤ) = x ^ 2 + 30 * y ^ 2)
    (P : Ideal S) [P.IsPrime] (φ : S →ₐ[R] S) (hφ : ∀ s : S, φ s - s ^ p ∈ P)
    (ρ : R →+* ZMod p) (hρ : ∀ r : R, ρ r = 0 ↔ algebraMap R S r ∈ P)
    {r2 r5 : R} (hr2 : r2 ^ 2 = 2) (hr5 : r5 ^ 2 = 5)
    {z : S} (hz : z ^ 2 = algebraMap R S (-(1 + r2) * (r2 + r5))) (hzP : z ∉ P)
    {a b : ZMod p} (ha : a ^ 2 = 2) (hb : b ^ 2 = 5) :
    φ z = z ↔ IsSquare (-(1 + a) * (a + b)) := by
  sorry

/-- **Result 3, with Mathlib's arithmetic Frobenius.**  The same as
`frobenius_fixes_sqrt_iff_sign`, for φ an arithmetic Frobenius at P in the sense of
`AlgHom.IsArithFrobAt`, when the residue field of P ∩ R has p elements. -/
theorem isArithFrobAt_fixes_sqrt_iff_sign {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    [Algebra R S] {p : ℕ} [Fact p.Prime] {x y : ℤ} (h : (p : ℤ) = x ^ 2 + 30 * y ^ 2)
    (P : Ideal S) [P.IsPrime] (φ : S →ₐ[R] S) (hφ : φ.IsArithFrobAt P)
    (hcard : Nat.card (R ⧸ P.under R) = p)
    (ρ : R →+* ZMod p) (hρ : ∀ r : R, ρ r = 0 ↔ algebraMap R S r ∈ P)
    {r2 r5 : R} (hr2 : r2 ^ 2 = 2) (hr5 : r5 ^ 2 = 5)
    {z : S} (hz : z ^ 2 = algebraMap R S (-(1 + r2) * (r2 + r5))) (hzP : z ∉ P)
    {a b : ZMod p} (ha : a ^ 2 = 2) (hb : b ^ 2 = 5) :
    φ z = z ↔ IsSquare (-(1 + a) * (a + b)) := by
  sorry

section explicit

open Polynomial

/-- In the ring obtained by adjoining a root of X² - c, the root squares to c. -/
theorem root_sq {R : Type*} [CommRing R] (c : R) :
    (AdjoinRoot.root (X ^ 2 - C c : R[X])) ^ 2 = AdjoinRoot.of _ c := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - C c : R[X])
  simpa [sub_eq_zero] using h

/-- The ring ℤ[√2]. -/
abbrev Zsqrt2 : Type := AdjoinRoot (X ^ 2 - C 2 : ℤ[X])

/-- The ring ℤ[√2, √5]. -/
abbrev Zsqrt25 : Type := AdjoinRoot (X ^ 2 - C 5 : Zsqrt2[X])

/-- √2 in ℤ[√2, √5]. -/
noncomputable def sqrtTwo : Zsqrt25 := AdjoinRoot.of _ (AdjoinRoot.root _)

/-- √5 in ℤ[√2, √5]. -/
noncomputable def sqrtFive : Zsqrt25 := AdjoinRoot.root _

/-- u = -(1 + √2)(√2 + √5) in ℤ[√2, √5]. -/
noncomputable def uElt : Zsqrt25 := -(1 + sqrtTwo) * (sqrtTwo + sqrtFive)

/-- The ring ℤ[√2, √5, √u]. -/
abbrev Zsqrt25u : Type := AdjoinRoot (X ^ 2 - C uElt : Zsqrt25[X])

/-- √u in ℤ[√2, √5, √u]. -/
noncomputable def rtU : Zsqrt25u := AdjoinRoot.root _

/-- The conjugation √u ↦ -√u, a ring homomorphism that fixes ℤ[√2, √5]. -/
noncomputable def conj : Zsqrt25u →+* Zsqrt25u :=
  AdjoinRoot.lift (AdjoinRoot.of _) (-rtU) (by
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, neg_sq]
    exact sub_eq_zero.mpr (root_sq uElt))

/-- **Result 2, in a domain of characteristic p.**  Let p = x² + 30y² be prime and ψ a ring
homomorphism from ℤ[√2, √5, √u] to an integral domain of characteristic p.  Then ψ(s)ᵖ = ψ(s) for
all s exactly when the sign of p is +1, and ψ(s)ᵖ = ψ(conj s) for all s exactly when the sign of
p is -1. -/
theorem frobenius_on_explicit_ring {p : ℕ} [Fact p.Prime] {x y : ℤ}
    (h : (p : ℤ) = x ^ 2 + 30 * y ^ 2)
    {k : Type*} [CommRing k] [IsDomain k] [CharP k p] (ψ : Zsqrt25u →+* k)
    {a b : ZMod p} (ha : a ^ 2 = 2) (hb : b ^ 2 = 5) :
    ((∀ s : Zsqrt25u, ψ s ^ p = ψ s) ↔ IsSquare (-(1 + a) * (a + b))) ∧
    ((∀ s : Zsqrt25u, ψ s ^ p = ψ (conj s)) ↔ ¬ IsSquare (-(1 + a) * (a + b))) := by
  sorry

/-- **Result 2, at a prime ideal.**  For a prime p = x² + 30y² and any prime ideal Q of
ℤ[√2, √5, √u] containing p: s ↦ sᵖ is the identity modulo Q exactly when the sign of p is +1,
and it is the conjugation √u ↦ -√u modulo Q exactly when the sign is -1. -/
theorem frobenius_at_prime_ideal {p : ℕ} [Fact p.Prime] {x y : ℤ}
    (h : (p : ℤ) = x ^ 2 + 30 * y ^ 2)
    (Q : Ideal Zsqrt25u) [Q.IsPrime] (hpQ : (p : Zsqrt25u) ∈ Q)
    {a b : ZMod p} (ha : a ^ 2 = 2) (hb : b ^ 2 = 5) :
    ((∀ s : Zsqrt25u, s ^ p - s ∈ Q) ↔ IsSquare (-(1 + a) * (a + b))) ∧
    ((∀ s : Zsqrt25u, s ^ p - conj s ∈ Q) ↔ ¬ IsSquare (-(1 + a) * (a + b))) := by
  sorry

/-- **Result 2, existence.**  For a prime p = x² + 30y², the ring ℤ[√2, √5, √u] has a prime
ideal containing p, so `frobenius_at_prime_ideal` is not vacuous. -/
theorem exists_prime_ideal_above {p : ℕ} [Fact p.Prime] {x y : ℤ}
    (h : (p : ℤ) = x ^ 2 + 30 * y ^ 2) :
    ∃ Q : Ideal Zsqrt25u, Q.IsPrime ∧ (p : Zsqrt25u) ∈ Q := by
  sorry

end explicit

/-- **Result 4.**  If a² = 2, b² = 5 and c² = -3 in a commutative ring, then
4·u·μ = (c(4 + 3a + 2b + ab))², where u = -(1 + a)(a + b) and μ = (2a + b)(2 + b) is the
generator listed for discriminant -120 in Table 2 of Lemmermeyer (1997). -/
theorem four_mul_u_mul_mu {R : Type*} [CommRing R] {a b c : R}
    (ha : a ^ 2 = 2) (hb : b ^ 2 = 5) (hc : c ^ 2 = -3) :
    4 * (-(1 + a) * (a + b) * ((2 * a + b) * (2 + b))) =
      (c * (4 + 3 * a + 2 * b + a * b)) ^ 2 := by
  sorry

/-- **Result 5, the second-form rule.**  Let p be a prime with p ≡ ±1 (mod 8), written
p = S² + 15T² with natural numbers S and T.  Then for any square roots a of 2 and b of 5 mod p,
u = -(1 + a)(a + b) is a square mod p exactly when S + T ≡ ±1 (mod 8). -/
theorem sign_eq_of_fifteen {p : ℕ} [hp : Fact p.Prime] {S T : ℕ}
    (h : p = S ^ 2 + 15 * T ^ 2) (h8 : p % 8 = 1 ∨ p % 8 = 7)
    {a b : ZMod p} (ha : a ^ 2 = 2) (hb : b ^ 2 = 5) :
    IsSquare (-(1 + a) * (a + b)) ↔ ((S + T) % 8 = 1 ∨ (S + T) % 8 = 7) := by
  sorry

/-- **Result 5 for p = x² + 30y².**  For a prime p = x² + 30y² that is also written as
S² + 15T², the sign of p is +1 exactly when S + T ≡ ±1 (mod 8). -/
theorem sign_eq_of_two_forms {p : ℕ} [Fact p.Prime] {x y : ℤ} {S T : ℕ}
    (h30 : (p : ℤ) = x ^ 2 + 30 * y ^ 2) (h15 : p = S ^ 2 + 15 * T ^ 2)
    {a b : ZMod p} (ha : a ^ 2 = 2) (hb : b ^ 2 = 5) :
    IsSquare (-(1 + a) * (a + b)) ↔ ((S + T) % 8 = 1 ∨ (S + T) % 8 = 7) := by
  sorry

end QuaternionSign
