module

public import ArithmeticDerivative.Concentration.Phase.Midpoint
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A logarithmic lower bound for midpoint gaps

At width h we sieve up to the integer part of h⁻². The remaining
error is of order h² and the main contribution is at least a
positive constant times h / log² h.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Phase

open Real Filter Topology

variable {f : ℝ → ℝ} {t α w D : ℝ} {q : ℕ}

theorem log_sq_power_zero (hα : 0 < α) :
    Tendsto (fun h : ℝ => log h ^ 2 * h^α) (𝓝[>] 0) (𝓝 0) := by
  have ht := (tendsto_log_mul_rpow_nhdsGT_zero (half_pos hα)).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [mul_pow,sq (h^(α/2)),← rpow_add (show 0 < h from hh),add_halves]

theorem log_sq_zero :
    Tendsto (fun h : ℝ => log h ^ 2 * h) (𝓝[>] 0) (𝓝 0) := by
  simpa only [rpow_one] using log_sq_power_zero one_pos

/-- A drop in the two adjacent secant slopes of at least c / log² h
for all sufficiently small widths h. -/
def steepGap (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), c*h ≤ log h ^ 2 * midpointGap f t h

theorem sieve_cutoff (q : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ Y : ℕ, q < Y ∧
      1 ≤ 1944 * log h ^ 2 * fraction Y ∧ 1/(Y:ℝ) ≤ 2*h^2 := by
  have ht : Tendsto (fun h : ℝ => ⌊h⁻¹^2⌋₊) (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
      tendsto_inv_nhdsGT_zero)
  filter_upwards [self_mem_nhdsWithin,tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (-1)),
    ht.eventually (eventually_gt_atTop (max q 1))] with h hh hl hy
  let Y := ⌊h⁻¹^2⌋₊
  obtain ⟨hq,hy⟩ := max_lt_iff.mp hy
  change 0 < h at hh
  change 1 < Y at hy
  have hY : (1:ℝ) < Y := by exact_mod_cast hy
  have hp := zero_lt_one.trans hY
  refine ⟨Y,hq,?_,?_⟩
  · have hm := log_le_log hp (Nat.floor_le (sq_nonneg h⁻¹))
    rw [log_pow,log_inv,Nat.cast_ofNat] at hm
    have hu := NumberTheory.Counting.pair_product_lower hy
    have hn : 0 ≤ fraction Y := by
      apply nonneg_of_mul_nonneg_right (zero_le_one.trans hu)
      exact mul_pos (by norm_num) (sq_pos_of_pos (by linarith [log_pos hY]))
    refine hu.trans (mul_le_mul_of_nonneg_right ?_ hn)
    have hk := pow_le_pow_left₀ (by linarith [log_pos hY] : 0 ≤ 2+8*log Y)
      (show 2+8*log Y ≤ -18 * log h by linarith only [hm,hl]) 2
    linarith only [hk]
  have h₁ : h⁻¹^2 ≤ 2 * Y := by
    have hi : h⁻¹^2 < (Y:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hi,hY]
  rw [inv_pow,inv_le_iff_one_le_mul₀ (by positivity)] at h₁
  rw [div_le_iff₀ hp]
  linarith only [h₁]

theorem steep_of_lower (ht : 0 < t) (hw : 0 < w) (hd : 0 < D)
    (hl : ∀ {Y : ℕ} {h : ℝ}, q < Y → 0 < h → h < t →
      h*w*fraction Y - D/Y ≤ midpointGap f t h) : steepGap f t := by
  have he := log_sq_zero.const_mul (2*D)
  rw [mul_zero] at he
  refine ⟨w/3888,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht),sieve_cutoff q,
    he.eventually (gt_mem_nhds (show 0 < w/3888 by positivity))] with h hh ht' hy hs
  obtain ⟨Y,hY,hf,hu⟩ := hy
  change 0 < h at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left (hl hY hh ht') (sq_nonneg (log h)))
  have hd' : D/Y ≤ 2*D*h^2 := by
    have h₁ := mul_le_mul_of_nonneg_left hu hd.le
    rw [← mul_div_assoc,mul_one] at h₁
    linarith only [h₁]
  linarith only [mul_le_mul_of_nonneg_left hd' (sq_nonneg (log h)),
    mul_le_mul_of_nonneg_left hf (mul_pos hh hw).le,mul_le_mul_of_nonneg_right hs.le hh.le]

end ArithmeticDerivative.Collision.Ordinary.Phase
