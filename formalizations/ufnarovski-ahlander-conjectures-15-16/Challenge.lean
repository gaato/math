module

public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Set.Defs

/-!
# Elementary proofs of Conjectures 15 and 16 of Ufnarovski and Åhlander

In §11 of *How to Differentiate a Number* (2003), take the product
rule on the integers with integer values. No condition at primes is
imposed. Both arguments use the identity

    f(cn) = f(c(n+1))  ↔  f(c)/c = f(n) − f(n+1)

for positive c and n. For positive x put L(x) = f(x)/x. The product
rule gives L(xy) = L(x) + L(y) and L(x^x) = f(x).

## Why the first three outputs suffice

Suppose an injective restriction to the positive integers attains
1, 2 and 3. Pick p with f(p) = 1. Every positive drop k would give
a collision by taking c = (p^p)^k. Thus f is nondecreasing. Since
f(1) = 0 and f(4) = 4 f(2) ≥ 4, only inputs 2 and 3 remain for
those three outputs.

## How to obtain a collision without assuming surjectivity

If f(2) = 0 use 1 and 2. Otherwise change sign if necessary and put
A = f(2) > 0. Find 1 < u < v with L(u) > max(0,L(v)). Comparing
a multiple of u^k with a nearby multiple of a power of v gives
arbitrarily large drops. One residue class modulo A has unbounded
drops. A drop at x in that class gives a seed

    w = x^x ((x+1)^(x+1))^(A−1).

Its slope is congruent to the drop modulo A. Multiplying w by powers
of 4 increases its slope in steps of A, reaching a larger drop in
the same class. The identity above then gives the required pair.
-/

public section
namespace ElementaryCollisions

/-- Conjecture 15. The input set is the positive integers and the
output set is the nonnegative integers. -/
theorem conjecture15 (f : ℤ → ℤ) (hf : ∀ x y, f (x * y) = f x * y + x * f y) :
    ¬ Set.BijOn f (Set.Ioi 0) (Set.Ici 0) := by
  sorry

/-- Conjecture 16. Every such map has a collision on positive inputs. -/
theorem conjecture16 (f : ℤ → ℤ) (hf : ∀ x y, f (x * y) = f x * y + x * f y) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ f a = f b := by
  sorry

end ElementaryCollisions
