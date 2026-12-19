module

public import Mathlib.Topology.Instances.Rat
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import ArithmeticDerivative.Partial.Rational.Spectrum

/-!
# Multiplicities of simultaneous arithmetic partial derivatives

Fix distinct primes p and q. Scale a nonzero target pair (a,b) by the
same rational c ≠ 0 in both coordinates. The sign of a*b determines
exactly which fiber sizes occur. Each occurs densely in the parameter c.
The underlying integer equations allow even noncoprime weights.
-/

@[expose] public section
namespace PartialMultiplicities

/-- The p-partial derivative x v_p(x) / p, including the value zero at zero. -/
def D (p : ℕ) (x : ℚ) : ℚ :=
  x * ((x.num.natAbs.factorization p : ℚ) - x.den.factorization p) / p

def fiber (p q : ℕ) (a b : ℚ) : Set ℚ :=
  {x | D p x = a ∧ D q x = b}

/-- Every fiber off the origin is finite, and opposite signs give a uniform bound. -/
theorem finiteFibers (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (a b : ℚ) (h : a ≠ 0 ∨ b ≠ 0) :
    (fiber p q a b).Finite ∧ (a*b < 0 → (fiber p q a b).ncard ≤ 2) := by
  exact ⟨ArithmeticDerivative.PartialQ.fiber_finite hp hq h,
    fun hs => ArithmeticDerivative.PartialQ.opposite_two hp hq hs⟩

/-- Existence, occurrence in every open interval and the sign test are equivalent.
In particular k = 0 counts omitted values, since every fiber here is finite. -/
theorem lineSpectrum (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (a b : ℚ) (h : a ≠ 0 ∨ b ≠ 0) (k : ℕ) :
    ((∃ c : ℚ, c ≠ 0 ∧ (fiber p q (c*a) (c*b)).ncard = k) ↔ 0 ≤ a*b ∨ k ≤ 2) ∧
    (Dense {c : ℚ | c ≠ 0 ∧ (fiber p q (c*a) (c*b)).ncard = k} ↔ 0 ≤ a*b ∨ k ≤ 2) := by
  exact ⟨ArithmeticDerivative.PartialQ.spectrum hp hq hpq h k,
    ArithmeticDerivative.PartialQ.spectrum_dense hp hq hpq h k⟩

/-- With positive first weight there is no coprimality condition on A and B.
The two integer right sides may be chosen independently. -/
theorem signLaw (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (A B : ℤ) (hA : 0 < A) (k : ℕ) :
    (∃ T U : ℤ, {t : ℤ | t ≠ 0 ∧ A*t + (padicValInt p t : ℤ) = T ∧
      B*t + (padicValInt q t : ℤ) = U}.encard = k) ↔ 0 ≤ B ∨ k ≤ 2 := by
  exact NumberTheory.ValuationEquations.sign_law hp hq hpq hA B k

/-- All partials at primes of N, in the direction determined by its exponents. -/
def simultaneous (N : ℕ) (c : ℚ) : Set ℚ :=
  {x | ∀ p ∈ N.primeFactors, D p x = N.factorization p * c / p}

/-- For any number of primes, if the positive exponents have gcd one,
every finite multiplicity occurs densely. The Bézout identity expresses this gcd. -/
theorem manyPrimes (N : ℕ) (hn : 1 < N)
    (h : ∃ u : ℕ → ℤ, ∑ p ∈ N.primeFactors, u p * (N.factorization p : ℤ) = 1)
    (k : ℕ) :
    (∀ c : ℚ, c ≠ 0 → (simultaneous N c).Finite) ∧
    Dense {c : ℚ | c ≠ 0 ∧ (simultaneous N c).ncard = k} := by
  refine ⟨?_, ArithmeticDerivative.PartialQ.family_dense h hn k⟩
  intro c hc
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hn)
  have hpN := Nat.mem_primeFactors.mpr ⟨hp, hd, (Nat.zero_lt_of_lt hn).ne'⟩
  have hval : (N.factorization p : ℚ) * c / p ≠ 0 :=
    div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr
      (hp.factorization_pos_of_dvd (Nat.zero_lt_of_lt hn).ne' hd).ne') hc)
      (Nat.cast_ne_zero.mpr hp.ne_zero)
  exact (finiteFibers p p hp hp _ (N.factorization p * c / p) (Or.inl hval)).1.subset
    (fun x hx => ⟨hx p hpN, hx p hpN⟩)

end PartialMultiplicities
