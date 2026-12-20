module

public import ArithmeticDerivative.Concentration.Phase.ScoreLaw
public import ArithmeticDerivative.Concentration.Phase.Tangents
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuous derivative for a single valuation layer

Each clipped length has a corner at the exponential of its score.
The fraction of corners between two nearby positive arguments tends
uniformly to zero as the interval shrinks and the cutoff grows.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Phase

open Finset Real Filter Topology NumberTheory.Distribution

variable {a x y z η : ℝ}

/-- Use the right slope at each corner. -/
def modelSlope (a : ℝ) (R : ℕ) (t : ℝ) :=
  average (period R) (fun r => bit (t < exp (residueScore a R r)))

theorem model_supports (a : ℝ) (R : ℕ) : Supports (model a R) (modelSlope a R) where
  nonneg _ := div_nonneg (sum_nonneg fun _ _ => bit_nonneg _) (by positivity)
  bound {x} hx := by
    unfold model modelSlope average
    rw [div_mul_eq_mul_div,sum_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro r _
    by_cases h : x < exp (residueScore a R r)
    · rw [bit_yes h,one_mul,clip,min_eq_left h.le]
    rw [bit_no h,zero_mul]
    exact le_min hx.le (exp_pos _).le
  line {x y} _ _ := by
    unfold model modelSlope average
    rw [← sub_div,div_mul_eq_mul_div,sum_mul,← sum_sub_distrib]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro r _
    by_cases h : x < exp (residueScore a R r)
    · rw [bit_yes h,one_mul,clip,clip,min_eq_left h.le]
      exact sub_le_sub (min_le_left _ _) le_rfl
    rw [bit_no h,zero_mul,clip,clip,min_eq_right (le_of_not_gt h)]
    exact sub_nonpos.mpr (min_le_right _ _)

private theorem change_at_corner (hx : 0 < x) (hy : 0 < y) (h : |log y-log x| < η) (z : ℝ) :
    |bit (y < exp z) - bit (x < exp z)| ≤ bit (|z-log x| < η) := by
  rw [← log_lt_iff_lt_exp hy,← log_lt_iff_lt_exp hx]
  have hv := bit_nonneg (|z-log x| < η)
  rw [abs_lt] at h
  by_cases h₁ : log y < z
  · rw [bit_yes h₁]
    by_cases h₂ : log x < z
    · rwa [bit_yes h₂,sub_self,abs_zero]
    rw [bit_no h₂,bit_yes (show |z-log x| < η from abs_lt.mpr (by constructor <;> linarith))]
    norm_num
  rw [bit_no h₁]
  by_cases h₂ : log x < z
  · rw [bit_yes h₂,bit_yes (show |z-log x| < η from abs_lt.mpr (by constructor <;> linarith))]
    norm_num
  rwa [bit_no h₂,sub_self,abs_zero]

theorem model_variation (ha : topRate < a) : smallVariation (modelSlope a) := by
  intro x hx ε he
  obtain ⟨η,hη,h⟩ := residue_diffuse ha he
  filter_upwards [lt_mem_nhds hx,(Metric.continuousAt_iff'.mp
    (continuousAt_log hx.ne')) η hη] with y hy hxy
  rw [Real.dist_eq] at hxy
  filter_upwards [h] with R hR
  refine le_trans ?_ (hR (log x))
  unfold modelSlope average
  rw [← sub_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ 2*(period R:ℝ)),← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => change_at_corner hx hy hxy _)

theorem profile_supports (ha : topRate < a) :
    Supports (profile a) (deriv (profile a)) ∧
      ∀ x : ℝ, 0 < x → ContinuousAt (deriv (profile a)) x :=
  supports_limit (model_supports a) (fun _ hx => model_limit ha hx) (model_variation ha)

theorem profile_derivative (ha : topRate < a) (hx : 0 < x) :
    HasDerivAt (profile a) (deriv (profile a) x) x :=
  (profile_supports ha).1.hasDerivAt hx ((profile_supports ha).2 x hx)

end ArithmeticDerivative.Collision.Ordinary.Phase
