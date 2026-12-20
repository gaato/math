module

public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Set.Defs

/-!
# The two integer derivative conjectures

Ufnarovski and Åhlander, *How to Differentiate a Number* (2003), §11,
Conjectures 15 and 16. A collision on positive inputs rules out a bijection.
-/

@[expose] public section
namespace ArithmeticDerivative

/-- A generalized integer derivative obeys the Leibniz law with no
normalization at the primes. -/
def IntegerLeibniz (f : ℤ → ℤ) : Prop := ∀ x y, f (x * y) = f x * y + x * f y

/-- Conjecture 15. The input set is the strictly positive integers. -/
def NoBijectiveDerivative : Prop :=
  ∀ f : ℤ → ℤ, IntegerLeibniz f → ¬ Set.BijOn f (Set.Ioi 0) (Set.Ici 0)

/-- Conjecture 16. -/
def PositiveCollision : Prop :=
  ∀ f : ℤ → ℤ, IntegerLeibniz f → ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ f a = f b

theorem PositiveCollision.noBijectiveDerivative (h : PositiveCollision) : NoBijectiveDerivative := by
  intro f hf hb
  obtain ⟨a, b, ha, hb', hne, he⟩ := h f hf
  exact hne (hb.injOn ha hb' he)

end ArithmeticDerivative
