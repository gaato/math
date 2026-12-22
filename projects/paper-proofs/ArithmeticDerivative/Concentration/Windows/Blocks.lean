module

public import ArithmeticDerivative.Concentration.Phase.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower bounds in every dyadic block

A supporting line between t and Bt gives a uniform gain from t to 2t.
This controls the difference of two counts even though the leading
coefficient of each oscillates.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Windows

open Real Filter Topology Finset Phase NumberTheory.Distribution
open Classical

variable {m K X i : ℕ} {a t : ℝ}

def block (m K : ℕ) (a : ℝ) (X : ℕ) : Finset ℕ :=
  (Ioc X (2*X)).filter fun n => Covers m K (a/n) n

theorem mem_block : i ∈ block m K a X ↔ (X < i ∧ i ≤ 2*X) ∧ Covers m K (a/i) i := by
  rw [block,mem_filter,mem_Ioc]

theorem block_card (m K : ℕ) (a : ℝ) (X : ℕ) :
    ((block m K a X).card:ℝ) = inverseCount m K a (2*X) - inverseCount m K a X := by
  have he (n : ℕ) : bit (Covers m K (a/n) n) = if Covers m K (a/n) n then 1 else 0 := by
    by_cases h : Covers m K (a/n) n <;> simp [h]
  rw [inverseCount,inverseCount,total,total,
    ← sum_Ioc_consecutive _ (Nat.zero_le X) (by omega : X ≤ 2*X),add_sub_cancel_left]
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul,mul_one,block]

theorem profile_increasing (ha : topRate < a) (ht : 0 < t) :
    0 < deriv (countingProfile a) t := by
  have h := (counting_supports ha).1.line ht (mul_pos (base_pos a) ht)
  rw [scaling ha ht] at h
  have hp := (div_pos_iff_of_pos_right (rpow_pos_of_pos ht (beta a))).mp (wave_pos ha ht)
  have hh := sub_pos.mpr (lt_mul_of_one_lt_left hp (step_gt ha))
  exact pos_of_mul_pos_left (hh.trans_le h)
    (sub_nonneg.mpr (le_mul_of_one_le_left ht.le (base_gt ha).le))

private theorem double_gain (ha : topRate < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t →
      (1+c)*wave a t ≤ 2^beta a * wave a (2*t) := by
  have hb := base_gt ha
  have hs := step_gt ha
  have hd : 0 < base a-1 := sub_pos.mpr hb
  refine ⟨(step a-1)/(base a-1),div_pos (sub_pos.mpr hs) hd,fun t ht => ?_⟩
  have h := (counting_supports ha).1
  have h₁ := h.line (by positivity : (0:ℝ)<2*t) ht
  have h₂ := h.line (by positivity : (0:ℝ)<2*t) (mul_pos (base_pos a) ht)
  rw [scaling ha ht] at h₂
  have hp : 0 ≤ base a-2 := by unfold base; linarith
  rw [wave,wave,mul_rpow (by norm_num : (0:ℝ)≤2) ht.le]
  field_simp
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hp]

/-- In each dyadic block there are at least c X^β successful indices. -/
theorem block_lower (hm : 0 < m) (K : ℕ) (ha : topRate < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      c*(X:ℝ)^beta a ≤ ((block m K a X).card:ℝ) := by
  obtain ⟨c,hc,h⟩ := double_gain ha
  obtain ⟨b,hb,h'⟩ := inverse_lower hm K ha
  have hx : Tendsto (fun X : ℕ => 2*X) atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have he := inverse_asymptotic hm K ha
  have hu := ((he.comp hx).const_mul ((2:ℝ)^beta a)).sub (he.const_mul (1+c))
  rw [mul_zero,mul_zero,sub_zero] at hu
  refine ⟨c*b/2,by positivity,?_⟩
  filter_upwards [hu.eventually (lt_mem_nhds (by linarith [mul_pos hc hb] :
    -(c*b/2) < 0)),h',eventually_gt_atTop 0] with X he' hx' hX
  have hp := unit_pos m
  have hw := mul_le_mul_of_nonneg_left (h (X/unitScale m) (by positivity))
    (rpow_pos_of_pos hp (topRate/a)).le
  have hl : b ≤ ratio m K a X :=
    (le_div_iff₀ (rpow_pos_of_pos (by positivity) _)).mpr hx'
  have h₁ : c*b/2 ≤ 2^beta a * ratio m K a (2*X) - ratio m K a X := by
    simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] at he'
    linarith only [hw,he',mul_le_mul_of_nonneg_left hl hc.le]
  rw [block_card,← le_div_iff₀ (rpow_pos_of_pos (by positivity) _)]
  refine h₁.trans_eq ?_
  rw [ratio,ratio,Nat.cast_mul,Nat.cast_ofNat,mul_rpow (by norm_num) (by positivity)]
  field_simp

end ArithmeticDerivative.Collision.Ordinary.Windows
