module

public import ArithmeticDerivative.Concentration.Phase.Steep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The leading periodic factor cannot be constant
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Phase

open Finset Real Filter Topology NumberTheory.Distribution

variable {m K : ℕ} {a : ℝ}

theorem steep_at_one (ha : topRate < a) : steepGap (countingProfile a) 1 := by
  apply steep_of_lower (q := 2) one_pos (by norm_num : (0:ℝ) < 1/2)
    (mul_pos (by norm_num : (0:ℝ) < 2) (cost_pos ha))
  intro Y h hy hh h₁
  rw [show h*(1/2)*fraction Y = h*fraction Y/2 by ring]
  exact gap_lower ha hh h₁ hy

/-- At t = 1 the ratio of the midpoint gap to the squared width
is unbounded, even when arbitrarily small widths are required. -/
theorem gap_unbounded (ha : topRate < a) (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℝ, 0 < h ∧ h < 1 ∧ h < δ ∧
      M*h^2 < midpointGap (countingProfile a) 1 h := by
  obtain ⟨c,hc,hs⟩ := steep_at_one ha
  have he := log_sq_zero.const_mul M
  rw [mul_zero] at he
  suffices ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ h < 1 ∧ h < δ ∧
      M*h^2 < midpointGap (countingProfile a) 1 h from this.exists
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),hs,he.eventually (gt_mem_nhds hc)]
    with h hh h₁ h₂ h₃ h₄
  refine ⟨hh,h₁,h₂,lt_of_mul_lt_mul_left ?_ (sq_nonneg (log h))⟩
  linarith only [h₃,mul_lt_mul_of_pos_right h₄ (show 0 < h from hh)]

private theorem power_gap (ha : topRate < a) {h : ℝ} (hh : 0 < h) (h₁ : h < 1) :
    2*(1-h^2) ≤ (1-h)^beta a + (1+h)^beta a := by
  have hp : 0 < 1-h^2 := by nlinarith
  have hx := sub_pos.mpr h₁
  have hy := add_pos one_pos hh
  have hi := rpow_le_rpow_of_exponent_ge hp
    (show 1-h^2 ≤ 1 by linarith only [sq_nonneg h])
    (show beta a ≤ 2 by linarith only [beta_lt ha])
  rw [rpow_two] at hi
  have he : (1-h)^beta a * (1+h)^beta a = (1-h^2)^beta a := by
    rw [← mul_rpow hx.le hy.le]
    congr 1
    ring
  have hm := rpow_pos_of_pos hx (beta a)
  have hn := rpow_pos_of_pos hy (beta a)
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [hi,he,sq_nonneg ((1-h)^beta a - (1+h)^beta a)]

theorem wave_varies (ha : topRate < a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ |t-1| < δ ∧ wave a t ≠ wave a 1 := by
  have hp := wave_pos ha one_pos
  rw [wave,one_rpow,div_one] at hp
  obtain ⟨h,hh,h₁,hd,hg⟩ := gap_unbounded ha (2 * countingProfile a 1) hδ
  by_contra! hsame
  have hm := hsame (1-h) (by linarith)
    (by rw [abs_lt]; constructor <;> linarith)
  have hn := hsame (1+h) (by linarith)
    (by rw [abs_lt]; constructor <;> linarith)
  rw [wave,wave,one_rpow,div_one,div_eq_iff (rpow_pos_of_pos (sub_pos.mpr h₁) _).ne'] at hm
  rw [wave,wave,one_rpow,div_one,div_eq_iff (rpow_pos_of_pos (add_pos one_pos hh) _).ne'] at hn
  rw [midpointGap,hm,hn] at hg
  linarith only [hg,mul_le_mul_of_nonneg_left (power_gap ha hh h₁) hp.le]

/-- For every fixed admissible modulus and height, two geometric
subsequences have different normalized limits. -/
theorem ratio_diverges (hm : 0 < m) (K : ℕ) (ha : topRate < a) (c : ℝ) :
    ¬Tendsto (ratio m K a) atTop (𝓝 c) := by
  obtain ⟨t,ht,_,hne⟩ := wave_varies ha one_pos
  intro h
  have hi (u : ℝ) (hu : 0 < u) : unitScale m ^ (topRate/a) * wave a u = c :=
    tendsto_nhds_unique (ratio_limit hm K ha hu) (h.comp (limitX_top m ha hu))
  exact hne (mul_left_cancel₀ (rpow_pos_of_pos (unit_pos m) _).ne'
    ((hi t ht).trans (hi 1 one_pos).symm))

end ArithmeticDerivative.Collision.Ordinary.Phase
