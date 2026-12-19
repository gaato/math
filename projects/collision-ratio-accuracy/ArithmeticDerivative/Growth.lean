module

public import ArithmeticDerivative.Conjectures.CollisionRates

/-!
# From the collision spectrum to pointwise growth

The same pointwise envelope bounds the active primes in a sieve
and the upward jumps on an escaping orbit.
-/

public section
namespace ArithmeticDerivative
open Collision Real

variable {n : ℕ}

theorem derivative_upper (hn : 1 < n) : (D n:ℝ) ≤ n * log n := by
  have he := ordinary_rule.rate_mem hn
  have hp (p : ℕ) (h : p.Prime) : (D p : ℤ) = 1 := by rw [D_prime h]; rfl
  rw [ordinary_spectrum hp] at he
  have h2 := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have hr : rate (fun n => (D n : ℤ)) n ≤ 1 :=
    he.2.trans (div_le_self zero_le_one (by linarith))
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  rw [rate, Int.cast_natCast, div_le_iff₀ (log_pos hn'), one_mul,
    div_le_iff₀ (by positivity), mul_comm] at hr
  exact hr

theorem D_le_sq (n : ℕ) : D n ≤ n^2 := by
  rcases le_or_gt n 1 with h | h
  · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp
  have hpos : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt h
  have hl : log n ≤ (n:ℝ) := (log_le_sub_one_of_pos hpos).trans (sub_le_self _ zero_le_one)
  have he := (derivative_upper h).trans (mul_le_mul_of_nonneg_left hl hpos.le)
  rw [← sq] at he
  exact_mod_cast he

end ArithmeticDerivative
