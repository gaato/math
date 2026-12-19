module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Card

/-!
# Sharp multiplicity thresholds for affine arithmetic partial differential equations

Choque's Theorem 4.5 predicts two rational solutions when both coefficients
are p-adic units. The first example gives three. The second result finds the
first natural A for which Dₚ(x) = 1 - Ax has at least k+2 rational solutions.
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

end ArithmeticDerivative.PartialQ
