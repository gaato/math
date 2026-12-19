module

public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Set.Defs
import Proof.Collisions.Direct
import Proof.Collisions.Existence

/-!
# Two elementary arguments

Direct.lean proves that injectivity excludes attaining all of 1, 2 and 3.
Existence.lean constructs a collision using fixed_seed and integral_gap
from Steps.lean. Both arguments use the product rule identities in Slopes.lean.
-/

public section
namespace ElementaryCollisions

/-- Conjecture 15. The input set is the positive integers and the
output set is the nonnegative integers. -/
theorem conjecture15 (f : ℤ → ℤ) (hf : ∀ x y, f (x * y) = f x * y + x * f y) :
    ¬ Set.BijOn f (Set.Ioi 0) (Set.Ici 0) := by
  exact ArithmeticDerivative.Collision.noBijectiveDerivativeDirect f hf

/-- Conjecture 16. Every such map has a collision on positive inputs. -/
theorem conjecture16 (f : ℤ → ℤ) (hf : ∀ x y, f (x * y) = f x * y + x * f y) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ f a = f b := by
  exact ArithmeticDerivative.Collision.positiveCollision f hf

end ElementaryCollisions
