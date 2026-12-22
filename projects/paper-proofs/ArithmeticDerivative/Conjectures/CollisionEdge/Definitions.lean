module

public import ArithmeticDerivative.Conjectures.CollisionGaps.Boundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-order limits near the largest collision rate

The additive deficit is the difference between the largest possible
logarithmic derivative and the observed one. At a collision its natural
second-order scale is log log of the input.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open Real Filter Topology

def deficit (n : ℕ) : ℝ := topRate * log n - slope rule n

def secondRate (n : ℕ) : ℝ := deficit n / log (log n)

/-- Keep the conditions of the rate theorem, with separate limits for the
two normalized deficits at the top rate. -/
def EdgeLimit (m : ℕ → ℕ) (x y : ℝ) : Prop :=
  ∃ a b, RateSequence rule m topRate a b ∧
    Tendsto (fun i => secondRate (a i)) atTop (𝓝 x) ∧
    Tendsto (fun i => secondRate (b i)) atTop (𝓝 y)

/-- The proposed region is a segment translated by the nonnegative diagonal. -/
def EdgeRegion (x y : ℝ) : Prop :=
  x ≤ y ∧ y - x ≤ topRate ∧ log 27 * topRate ≤ log 4 * x + log 27 * y

namespace Edge

variable {a b : ℕ}

theorem pos4 : 0 < log 4 := log_pos (by norm_num)
theorem lt27 : log 4 < log 27 := log_lt_log (by norm_num) (by norm_num)
theorem pos27 : 0 < log 27 := pos4.trans lt27

theorem log_sum : log 4 + log 27 = log 108 := by
  rw [← log_mul (by norm_num) (by norm_num)]
  norm_num

theorem top_four : log 4 * topRate = 1 := (mul_comm ..).trans topRate_log

theorem one_lt_cost : 1 < log 27 * topRate := by
  rw [← top_four]
  exact mul_lt_mul_of_pos_right lt27 topRate_pos

theorem corner : (log 4 + log 27) * (topRate - coprimeBound) = log 27 * topRate := by
  have h : (log 4 + log 27) * coprimeBound = 1 := by
    rw [log_sum,coprimeBound,mul_one_div,div_self (log_pos (by norm_num : (1:ℝ) < 108)).ne']
  linarith only [h,top_four]

theorem nonneg (ha : 0 < a) : 0 ≤ deficit a := sub_nonneg.mpr (slope_le_log ha)

theorem additive (ha : 0 < a) (hb : 0 < b) :
    deficit (a*b) = deficit a + deficit b := by
  rw [deficit,deficit,deficit,ordinary_rule.slope_mul ha hb,Nat.cast_mul,
    log_mul (by positivity) (by positivity)]
  ring

theorem second_eq (ha : 1 < a) :
    secondRate a = (topRate - rate rule a) * log a / log (log a) := by
  rw [secondRate,deficit,sub_mul,rate_mul_log rule ha]

theorem order (ha : 0 < a) (hab : a < b) (he : D a = D b) :
    deficit a ≤ deficit b := by
  apply sub_le_sub
  · exact mul_le_mul_of_nonneg_left
      (log_le_log (by positivity) (by exact_mod_cast hab.le)) topRate_pos.le
  · simp only [slope,rule,Int.cast_natCast,he]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hab.le)

end Edge
end ArithmeticDerivative.Collision.Ordinary
