module

public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Set.Defs

/-!
# Elementary proofs of Conjectures 15 and 16 of Ufnarovski and Åhlander

In §11 of *How to Differentiate a Number* (2003), take the product
rule on the integers with integer values. No condition at primes is
imposed. For the two refinements we assume the rule only on positive
inputs. All the arguments use the identity

    f(cn) = f(c(n+1))  ↔  f(c)/c = f(n) − f(n+1)

for positive c and n. For positive x put L(x) = f(x)/x. The product
rule gives L(xy) = L(x) + L(y) and L(x^x) = f(x).

## Why the first three outputs suffice

Suppose an injective restriction to the positive integers attains
1, 2 and 3. Pick p with f(p) = 1. Every positive drop k would give
a collision by taking c = (p^p)^k. Thus f is nondecreasing. Since
f(1) = 0 and f(4) = 4 f(2) ≥ 4, only inputs 2 and 3 remain for
those three outputs.

## Why the output 1 alone suffices

Suppose an injective restriction attains 1. The drop argument again
forces strict increase. Since f(1) = 0, we must have f(2) = 1. Comparing
12 = f(8) < f(9) = 6 f(3) gives f(3) ≥ 3. But then
81 ≤ f(27) = 27 f(3) < f(32) = 80. This proof uses no general
collision theorem.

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

namespace PositiveRule

/-- For a rule on positive inputs, the colliding pair can be chosen as
two consecutive multiples of the same positive integer. The value at zero
is arbitrary. -/
theorem collision (d : ℕ → ℤ)
    (h : ∀ x y : ℕ, 0 < x → 0 < y → d (x * y) = d x * y + x * d y) :
    ∃ c n : ℕ, 0 < c ∧ 0 < n ∧ d (c * n) = d (c * (n + 1)) := by
  sorry

/-- A direct proof of Conjecture 15 using just one output. If the rule
is injective on positive inputs, it cannot take the value 1 there. -/
theorem misses_one (d : ℕ → ℤ)
    (h : ∀ x y : ℕ, 0 < x → 0 < y → d (x * y) = d x * y + x * d y)
    (hi : Set.InjOn d (Set.Ioi 0)) : 1 ∉ d '' Set.Ioi 0 := by
  sorry

end PositiveRule
end ElementaryCollisions
