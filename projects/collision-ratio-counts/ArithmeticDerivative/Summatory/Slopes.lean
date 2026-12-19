module

public import ArithmeticDerivative.Summatory.Digits
import Mathlib.Tactic.LinearCombination

/-!
# Summing the logarithmic derivative

The error is an exact sum of weighted base-p digit sums. Its absolute
value is controlled by the same series used for the natural boundary.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Summatory

open NumberTheory NumberTheory.Distribution NumberTheory.PrimeSeries
open Finset Filter Topology Real Generalized

def cost (d : ℕ → ℝ) (i : ℕ) := |d (p i)| / ((p i:ℝ) * lp i)
def Regular (d : ℕ → ℝ) : Prop := Summable (cost d)
def budget (d : ℕ → ℝ) := ∑' i, cost d i
def coeff (d : ℕ → ℝ) (i : ℕ) := d (p i) / ((p i:ℝ) * (p i-1:ℝ))
def K (d : ℕ → ℝ) := ∑' i, coeff d i

def digitLoss (d : ℕ → ℝ) (N i : ℕ) : ℝ :=
  ((Nat.digits (p i) N).sum:ℝ) * coeff d i

variable {d : ℕ → ℝ} {B : ℝ}

theorem budget_nonneg (d : ℕ → ℝ) : 0 ≤ budget d := by
  apply tsum_nonneg
  intro i
  exact div_nonneg (abs_nonneg _) (mul_pos (p_pos _) (lp_pos _)).le

theorem regular_of_bounded (h : ∀ q : ℕ, Nat.Prime q → |d q| ≤ B) : Regular d := by
  apply Summable.of_norm_bounded (prime_majorant.mul_left B)
  intro i
  rw [cost,Real.norm_eq_abs, abs_of_nonneg
    (div_nonneg (abs_nonneg _) (mul_pos (p_pos _) (lp_pos _)).le),mul_one_div]
  exact div_le_div_of_nonneg_right (h _ (PrimeSeries.prime _)) (mul_pos (p_pos _) (lp_pos _)).le

theorem Regular.coeff_sum (h : Regular d) : Summable (coeff d) := by
  apply Summable.of_norm_bounded (show Summable _ from h)
  intro i
  have hp := p_pos i
  have hl := lp_pos i
  have hq := sub_pos.mpr (p_gt i)
  rw [coeff,cost,Real.norm_eq_abs, abs_div,abs_of_pos (mul_pos hp hq)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hp hl)
    (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hp.le)

theorem log_nat_nonneg (n : ℕ) : 0 ≤ log n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  exact log_nonneg (by exact_mod_cast hn)

theorem digitLoss_le (d : ℕ → ℝ) (N i : ℕ) :
    ‖digitLoss d N i‖ ≤ 2 * (1+log N) * cost d i := by
  have hp := p_pos i
  have hl := lp_pos i
  have hq := sub_pos.mpr (p_gt i)
  have ht := digit_weight (PrimeSeries.prime i) N
  rw [digitLoss,coeff,cost,Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos (mul_pos hp hq),
    abs_of_nonneg (Nat.cast_nonneg _)]
  field_simp
  unfold lp
  nlinarith only [mul_le_mul_of_nonneg_right ht (abs_nonneg (d (p i)))]

theorem Regular.digit_sum (h : Regular d) (N : ℕ) : Summable (digitLoss d N) :=
  Summable.of_norm_bounded ((show Summable _ from h).mul_left _) (digitLoss_le d N)

theorem slope_defect (hd : Generalized.Leibniz d) (h : Regular d) (N : ℕ) :
    N * K d - total (fun n => d n/n) N = ∑' i, digitLoss d N i := by
  rw [slopes_factorial hd]
  have hs := (h.coeff_sum.hasSum.mul_left (N:ℝ)).sub (slope_sum hd N.factorial)
  refine Eq.trans hs.tsum_eq.symm ?_
  apply tsum_congr
  intro i
  have hp := p_pos i
  have hq := sub_pos.mpr (p_gt i)
  have he := digit_identity (PrimeSeries.prime i) N
  rw [digitLoss,coeff]
  field_simp
  linear_combination -d (p i) * he

theorem slope_error (hd : Generalized.Leibniz d) (h : Regular d) (N : ℕ) :
    |N * K d - total (fun n => d n/n) N| ≤ 2 * (1+log N) * budget d := by
  rw [slope_defect hd h,← Real.norm_eq_abs,budget,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm (h.digit_sum N).norm).trans
    ((h.digit_sum N).norm.tsum_le_tsum (digitLoss_le d N)
      ((show Summable _ from h).mul_left _))

end ArithmeticDerivative.Summatory
