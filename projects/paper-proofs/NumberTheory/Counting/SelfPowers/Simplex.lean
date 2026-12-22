module

public import NumberTheory.Counting.SelfPowers.Partitions
public import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The leading term for a sorted simplex

An additive shift in the sum bound has no effect on the leading term.
Sorting supplies a second factor of k! in the denominator.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Counting.SelfPowers

open Filter Topology Asymptotics

private theorem simplex_limit (k b : ℕ) :
    Tendsto (fun n : ℕ => ((n+b).choose k:ℝ) / (n:ℝ)^k) atTop (𝓝 (1/(k.factorial:ℝ))) := by
  have hn : ∀ᶠ n : ℕ in atTop, (n:ℝ)^k/(k.factorial:ℝ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n h
    positivity
  have h := ((isEquivalent_iff_tendsto_one hn).mp (isEquivalent_choose k)).comp
    (tendsto_add_atTop_nat b)
  have hb := (tendsto_natCast_div_add_atTop (b:ℝ)).inv₀ one_ne_zero
  have hg := (h.mul (hb.pow k)).div_const (k.factorial:ℝ)
  simp only [inv_one,one_pow,mul_one] at hg
  apply hg.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn'
  simp only [Function.comp_apply,Pi.div_apply,Nat.cast_add,inv_div,div_pow]
  field_simp

theorem parts_limit (k : ℕ) :
    Tendsto (fun n : ℕ => ((parts k n).card:ℝ) / (n:ℝ)^k) atTop
      (𝓝 (1/(k.factorial:ℝ)^2)) := by
  have h : Tendsto (fun n : ℕ => (k.factorial:ℝ) * (parts k n).card / (n:ℝ)^k)
      atTop (𝓝 (1/(k.factorial:ℝ))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (simplex_limit k k) (simplex_limit k (k^2+k))
    · intro n
      exact div_le_div_of_nonneg_right (by exact_mod_cast parts_lower k n) (by positivity)
    intro n
    simp only [← Nat.add_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast parts_upper k n) (by positivity)
  convert h.div_const (k.factorial:ℝ) using 1
  · ext n
    have := Nat.factorial_pos k
    field_simp
  rw [div_div,sq]

theorem parts_dilate {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => ((parts k ⌊x*s n⌋₊).card:ℝ) / (s n)^k) atTop
      (𝓝 (x^k/(k.factorial:ℝ)^2)) := by
  have hb := tendsto_nat_floor_atTop.comp (hs.const_mul_atTop hx)
  have h := ((parts_limit k).comp hb).mul (((tendsto_nat_floor_mul_div_atTop hx.le).comp hs).pow k)
  rw [one_div,inv_mul_eq_div] at h
  apply h.congr'
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply] at hn ⊢
  rw [div_pow,div_mul_div_cancel₀ (by positivity : (⌊x*s n⌋₊:ℝ)^k ≠ 0)]

end NumberTheory.Counting.SelfPowers
