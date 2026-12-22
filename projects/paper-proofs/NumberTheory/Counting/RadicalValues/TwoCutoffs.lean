module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Balancing two independent real cutoffs -/

public section
namespace NumberTheory.Counting.RadicalValues
open Real

private theorem balance {x y σ : ℝ} {k : ℕ} (hk : k ≤ 10)
    {a : ℝ} (ha : k / (10:ℝ) = a) (hx : 1 ≤ x) (hy : 1 ≤ y) (hyx : y ≤ x^2)
    (hσ : 0 < σ) :
    (max (x^k) (y^5))^(1/10+σ/10) ≤ x^σ * max (x^a) (√y) := by
  have he : max (x^k) (y^5) ≤ x^10 := by
    refine max_le (pow_le_pow_right₀ hx hk) ?_
    exact (pow_le_pow_left₀ (by positivity) hyx 5).trans_eq (pow_mul x 2 5).symm
  rw [rpow_add (by positivity),mul_comm]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · refine (rpow_le_rpow (by positivity) he (by positivity : 0 ≤ σ/10)).trans_eq ?_
    rw [← rpow_natCast_mul (by positivity)]
    congr 1
    push_cast
    ring
  rcases le_total (y^5) (x^k) with h|h
  · rw [max_eq_left h,← rpow_natCast_mul (by positivity)]
    refine le_trans ?_ (le_max_left ..)
    exact le_of_eq (congrArg (x ^ ·) (by rw [← ha]; ring : (k:ℝ)*(1/10) = a))
  · rw [max_eq_right h,← rpow_natCast_mul (by positivity),sqrt_eq_rpow]
    refine le_trans ?_ (le_max_right ..)
    norm_num

/-- For a count bounded by X the loss on a large Y can be absorbed into X^σ.
The cases k = 4 and k = 2 correspond to quadratics and neighbours respectively. -/
theorem balance_count {N X Y A σ a : ℝ} {k : ℕ} (hk : k ≤ 10) (ha : k / (10:ℝ) = a)
    (hx : 1 ≤ X) (hy : 1 ≤ Y) (hA : 0 < A) (hσ : 0 < σ)
    (h₀ : N ≤ X) (h : N ≤ A * (max (X^k) (Y^5))^(1/10+σ/10)) :
    N ≤ max A 1 * X^σ * max (X^a) (√Y) := by
  rcases le_total Y (X^2) with he|he
  · rw [mul_assoc]
    exact h.trans (mul_le_mul (le_max_left ..) (balance hk ha hx hy he hσ)
      (by positivity) (by positivity))
  have hs : X ≤ √Y := (Real.le_sqrt (by positivity) (by positivity)).mpr he
  exact (h₀.trans (hs.trans (le_max_right ..))).trans
    (le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (le_max_right ..) (one_le_rpow hx hσ.le)))

end NumberTheory.Counting.RadicalValues
