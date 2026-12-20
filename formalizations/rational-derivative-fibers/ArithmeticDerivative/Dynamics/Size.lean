module

public import ArithmeticDerivative.Dynamics.Reciprocal

/-!
# Necessary sizes of a two-cycle

Julian Rosen's reciprocal-sum argument bounds the total number of primes.
A product comparison then bounds each member of the cycle separately.
-/

public section
namespace ArithmeticDerivative
open Finset

theorem TwoCycle.card_bound {m n : ℕ} (h : TwoCycle m n) :
    59 ≤ m.primeFactors.card + n.primeFactors.card := by
  rw [← card_union_of_disjoint h.reciprocalPair.disjoint]
  exact h.reciprocalPair.card_bound

theorem TwoCycle.product_bound {m n : ℕ} (h : TwoCycle m n) :
    8 * 10 ^ 112 < m * n := by
  simpa only [Nat.prod_primeFactors_of_squarefree h.squarefree,
    Nat.prod_primeFactors_of_squarefree h.symm.squarefree] using h.reciprocalPair.product_bound

/-- Apply this also to the reversed pair to bound both entries. -/
theorem TwoCycle.entry_bound {m n : ℕ} (h : TwoCycle m n) : 2 * 10 ^ 56 < m := by
  simpa only [Nat.prod_primeFactors_of_squarefree h.squarefree] using h.reciprocalPair.entry_bound

end ArithmeticDerivative
