module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Sharp multiplicity thresholds for affine arithmetic partial differential equations

Choque's Theorem 4.5 predicts two rational solutions when both coefficients
are p-adic units. The first example gives three. The second result finds the
first natural A for which Dₚ(x) = 1 - Ax has at least k+2 rational solutions.
The rational-function bound in Theorem 4.6 fails in every degree n ≥ 2.
-/

@[expose] public section
namespace ArithmeticDerivative.PartialQ

/-- The arithmetic partial derivative at one prime. -/
def dp (p : ℕ) (x : ℚ) :=
  x * ((x.num.natAbs.factorization p : ℚ) - x.den.factorization p) / p

/-- Coefficients indexed by the number of solutions beyond the first two. -/
def affineRecord (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => affineRecord p k + p^(p * affineRecord p k)

/-- The solution 1/4 has valuation -2 and is missed by checking only 0 and 1. -/
theorem threeSolutions : {x : ℚ | dp 2 x = 1 - 5*x} = {1/5, 2/11, 1/4} := by
  sorry

/-- Both coefficients are units at the first A giving at least k+2 solutions.
This A attains exactly k+2, and minimality ranges over all natural A. -/
theorem leastCoefficient (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (∀ A : ℕ, Set.Finite {x : ℚ | dp p x = 1 - A*x}) ∧
    ¬p ∣ affineRecord p k ∧
    Set.ncard {x : ℚ | dp p x = 1 - affineRecord p k*x} = k+2 ∧
    IsLeast {A : ℕ | k+2 ≤ Set.ncard {x : ℚ | dp p x = 1 - A*x}} (affineRecord p k) := by
  sorry

/-- Choque's Theorem 4.6 gives a bound of two for degrees (2,1).
All three witnesses avoid the pole, independently of division at zero. -/
theorem rationalCounterexample :
    ∀ x ∈ ({1, 2, 5} : Set ℚ), 2*x + 2 ≠ 0 ∧
      dp 5 x = ((x-1)*(x-2)) / (2*x+2) := by
  sorry

noncomputable section
open Polynomial

def rising : ℕ → ℕ[X]
  | 0 => 1
  | n+1 => rising n * (X + C (n+1))

/-- In every degree n ≥ 2 one can choose a prime and a linear denominator
with no common root with the numerator. Every coefficient is a p-adic unit.
The n distinct negative inputs and the positive input p all solve the equation. -/
theorem rationalFamily (n : ℕ) (hn : 2 ≤ n) :
    ∃ p b : ℕ, p.Prime ∧ n < p ∧ n < b ∧ ¬p ∣ b ∧
      (rising n).natDegree = n ∧
      (∀ i ≤ n, ¬p ∣ (rising n).coeff i) ∧
      (∀ x : ℚ, (rising n).eval₂ (Nat.castRingHom ℚ) x = 0 → x + b ≠ 0) ∧
      ∀ x : ℚ, (x = p ∨ ∃ i : ℕ, 0 < i ∧ i ≤ n ∧ x = -↑i) →
        x + b ≠ 0 ∧ dp p x = (rising n).eval₂ (Nat.castRingHom ℚ) x / (x + b) := by
  sorry

end

end ArithmeticDerivative.PartialQ
