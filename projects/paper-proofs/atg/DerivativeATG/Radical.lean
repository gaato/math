module

public import NumberTheory.RadicalBound
public import OAI.NumberTheory.ABC.Effective.Statement
import OAI.NumberTheory.ABC.Effective.Rational.Deduction
import OAI.NumberTheory.ABC.Effective.OneTarget
import OAI.NumberTheory.ABC.Effective.Line.Nonvanishing

/-!
# The optional effective height input

The rational reduction from the line and one-target theorems uses
the product of the distinct primes. Express it with Mathlib's radical.
-/

public section
namespace ArithmeticDerivative.ATG

open OAI.NumberTheory.ABC.Effective Real UniqueFactorizationMonoid

theorem log_radical {η : ℝ} (hη : 0 < η) (hη' : η < 1/2)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hh : (heightThreshold η : ℝ) ≤ log ↑(a+b : ℕ)) :
    (1-η)*log ↑(a+b : ℕ) < log (radical (a*b*(a+b)) : ℕ) := by
  have bound : LogRadicalBound :=
    Rational.log_radical_bound_of_nonvanishing Line.nonvanishing one_target
  rw [Nat.radical_eq_prod_primeFactors]
  exact bound _ hη hη' a b _ ha hb rfl hab hh

/-- The same threshold in the real-valued form used by the core. -/
noncomputable abbrev radicalThreshold (η : ℝ) : ℝ := heightThreshold η

theorem radical_bound : NumberTheory.RadicalBound radicalThreshold := by
  intro η hη hη' a b ha hb hab hh
  exact (log_radical hη hη' ha hb hab hh).le

end ArithmeticDerivative.ATG
