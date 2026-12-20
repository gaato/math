module

public import ArithmeticDerivative.Concentration.Inverse.Counting
public import ArithmeticDerivative.Concentration.Phase.Residues
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Following a single two-adic valuation

Set γ = a/H > 1. At n = 2^k u, the odd cofactor u is tested against
a threshold of size 2^((γ-1)k) times a fixed modulus correction.
The remaining error tends uniformly to zero on this layer.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Phase

open Finset Real Filter Topology NumberTheory.Distribution

variable {n u k m K : ℕ} {a t : ℝ}

def gamma (a : ℝ) := a / topRate
def step (a : ℝ) := exp ((gamma a - 1)*log 2)
def base (a : ℝ) := 2 * step a
def unitScale (m : ℕ) := exp (-logPenalty m)
def scale (m : ℕ) (a : ℝ) (k : ℕ) := unitScale m * step a ^ k
def cut (m : ℕ) (a : ℝ) (k : ℕ) (t : ℝ) := ⌊t * scale m a k⌋₊

def score (a x y : ℝ) := log 4 * (gamma a * x - (gamma a - 1) * y)

def error (m : ℕ) (a : ℝ) (n : ℕ) :=
  gamma a * (log ↑(n+1) + logPenalty m - log 4 * slope rule (n+1)) / n -
    (log ↑(n+1) - log n)

def success (m K : ℕ) (a : ℝ) (n : ℕ) := Covers m K (a/n) n

/-- Contribution of the integers with exact two-adic valuation k. -/
def layer (m K : ℕ) (a : ℝ) (k : ℕ) (t : ℝ) :=
  (∑ u ∈ Ioc 0 (cut m a k t), bit (¬2 ∣ u ∧ success m K a (2^k*u))) / scale m a k

theorem gamma_gt (ha : topRate < a) : 1 < gamma a := (one_lt_div topRate_pos).mpr ha

theorem step_gt (ha : topRate < a) : 1 < step a :=
  one_lt_exp_iff.mpr (mul_pos (sub_pos.mpr (gamma_gt ha)) (log_pos (by norm_num)))

theorem step_pos (a : ℝ) : 0 < step a := exp_pos _
theorem base_pos (a : ℝ) : 0 < base a := mul_pos (by norm_num) (step_pos a)
theorem unit_pos (m : ℕ) : 0 < unitScale m := exp_pos _
theorem scale_pos (m : ℕ) (a : ℝ) (k : ℕ) : 0 < scale m a k :=
  mul_pos (unit_pos m) (pow_pos (step_pos a) _)

theorem scale_top (m : ℕ) (ha : topRate < a) : Tendsto (scale m a) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (step_gt ha)).const_mul_atTop (unit_pos m)

theorem scale_succ (m : ℕ) (a : ℝ) (k : ℕ) :
    scale m a (k+1) = step a * scale m a k := by
  simp only [scale,pow_succ]
  ring

theorem log_scale (m : ℕ) (a : ℝ) (k : ℕ) :
    log (scale m a k) = -logPenalty m + k*((gamma a - 1)*log 2) := by
  rw [scale,log_mul (unit_pos m).ne' (pow_pos (step_pos a) _).ne',log_pow,
    unitScale,step,log_exp,log_exp]

theorem log_step_zero : Tendsto (fun n : ℕ => log ↑(n+1) - log n) atTop (𝓝 0) := by
  have h₀ := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₀ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn using sub_nonneg.mpr (log_pair hn)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := log_le_sub_one_of_pos (by positivity : (0:ℝ) < ↑(n+1)/n)
  rw [log_div (by positivity) (by positivity)] at h
  refine h.trans_eq ?_
  rw [Nat.cast_succ]
  field_simp
  ring

theorem error_zero (m : ℕ) (a : ℝ) : Tendsto (error m a) atTop (𝓝 0) := by
  have hu := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₁ := log_step_zero
  have h₂ : Tendsto (fun n : ℕ => log ↑(n+1) / (n:ℝ)) atTop (𝓝 0) := by
    have ht := log_over_index.add ((tendsto_const_nhds (x := log 2)).div_atTop hu)
    rw [zero_add] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · exact .of_forall fun n => div_nonneg (log_natCast_nonneg _) (by positivity)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← add_div]
    exact div_le_div_of_nonneg_right (log_successor_le hn) (by positivity)
  have h₃ : Tendsto (fun n : ℕ => log 4 * slope rule (n+1) / (n:ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂ ?_ ?_
    · exact .of_forall fun n => div_nonneg (mul_nonneg log_four_pos.le (slope_nonneg _)) (by positivity)
    exact .of_forall fun n => div_le_div_of_nonneg_right (by
      linarith only [mul_le_mul_of_nonneg_left (slope_le_log (Nat.succ_pos n)) log_four_pos.le,
        congrArg (fun z => z * log ↑(n+1)) topRate_log]) (by positivity)
  have ht := (((h₂.add ((tendsto_const_nhds (x := logPenalty m)).div_atTop hu)).sub h₃).const_mul
    (gamma a)).sub h₁
  unfold error
  simpa only [zero_add,sub_zero,mul_zero,← add_div,← sub_div,← mul_div_assoc] using ht

theorem passes_layer (ha : topRate < a) (hu : 0 < u) (m k : ℕ) :
    passes (topRate/a) (logPenalty m) (2^k*u) ↔
      log u - log (scale m a k) <
        score a (L u) (L (2^k*u+1)) + error m a (2^k*u) := by
  let n := 2^k*u
  have hn : 0 < n := by unfold n; positivity
  have he : log ↑n = k*log 2 + log u := by
    unfold n
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have hs : slope rule n = topRate * (k*log 2) + (L u:ℝ) := by
    unfold n
    rw [ordinary_rule.slope_mul (by positivity) hu,two_power_slope,Nat.cast_pow,Nat.cast_ofNat,
      log_pow,slope_eq hu]
  have ht := topRate_pos
  have hg := zero_lt_one.trans (gamma_gt ha)
  have hA : log 4 = topRate⁻¹ := by field_simp; linarith only [topRate_log]
  change passes _ _ n ↔ _ < score a (L u) (L (n+1)) + error m a n
  rw [passes,score,error,he,hs,log_scale,← slope_eq (Nat.succ_pos n),hA,
    show topRate/a = (gamma a)⁻¹ by rw [gamma,inv_div]]
  field_simp
  constructor <;> intro h <;> linarith only [h]

end ArithmeticDerivative.Collision.Ordinary.Phase
