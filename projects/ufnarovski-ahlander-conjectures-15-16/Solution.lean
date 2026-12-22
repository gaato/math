module

public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Set.Defs
import Proof.Collisions.Direct
import Proof.Collisions.Existence

/-!
# Elementary proofs and their positive-input refinements

Direct.lean gives two proofs using respectively three outputs and one output.
Existence.lean constructs a collision using fixed_seed and integral_gap
from Steps.lean. All arguments use the product rule identities in Slopes.lean.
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

namespace PositiveRule

-- The natural-number slope lemmas use a product rule at zero as well.
-- Assigning zero there leaves all the inputs in both conclusions unchanged.
private theorem extend_zero (d : ℕ → ℤ)
    (h : ∀ x y : ℕ, 0 < x → 0 < y → d (x * y) = d x * y + x * d y) :
    ∃ f : ℕ → ℤ, ArithmeticDerivative.Collision.LeibnizZ f ∧ ∀ n, 0 < n → f n = d n := by
  refine ⟨fun n => if n = 0 then 0 else d n, ?_, fun n hn => ite_eq_right hn.ne'⟩
  intro x y
  rcases x.eq_zero_or_pos with rfl | hx
  · simp
  rcases y.eq_zero_or_pos with rfl | hy
  · simp
  simp [hx.ne', hy.ne', (Nat.mul_pos hx hy).ne', h x y hx hy]

/-- For a rule on positive inputs, the colliding pair can be chosen as
two consecutive multiples of the same positive integer. The value at zero
is arbitrary. -/
theorem collision (d : ℕ → ℤ)
    (h : ∀ x y : ℕ, 0 < x → 0 < y → d (x * y) = d x * y + x * d y) :
    ∃ c n : ℕ, 0 < c ∧ 0 < n ∧ d (c * n) = d (c * (n + 1)) := by
  obtain ⟨f, hf, eq⟩ := extend_zero d h
  obtain ⟨c, n, hc, hn, he⟩ := hf.adjacent
  rw [eq _ (Nat.mul_pos hc hn), eq _ (Nat.mul_pos hc n.succ_pos)] at he
  exact ⟨c, n, hc, hn, he⟩

/-- A direct proof of Conjecture 15 using just one output. If the rule
is injective on positive inputs, it cannot take the value 1 there. -/
theorem misses_one (d : ℕ → ℤ)
    (h : ∀ x y : ℕ, 0 < x → 0 < y → d (x * y) = d x * y + x * d y)
    (hi : Set.InjOn d (Set.Ioi 0)) : 1 ∉ d '' Set.Ioi 0 := by
  obtain ⟨f, hf, eq⟩ := extend_zero d h
  have inj : Set.InjOn f (Set.Ioi 0) := by
    intro x hx y hy he
    exact hi hx hy ((eq x hx).symm.trans (he.trans (eq y hy)))
  rintro ⟨p, hp, hp1⟩
  exact hf.misses_one inj ⟨p, hp, (eq p hp).trans hp1⟩

end PositiveRule
end ElementaryCollisions
