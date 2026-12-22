module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A compact partition of unity on the logarithmic scale
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicMixture

open Real Filter Topology MeasureTheory
open scoped Classical


/-- Adjacent translates add up to one. The overlap removes the need
to choose a representative at the boundary of a dyadic band. -/
def band (s : ℝ) := (max 0 (1-|s|))^2 * (1+2*|s|)

theorem band_continuous : Continuous band := by unfold band; fun_prop

theorem band_nonneg (s : ℝ) : 0 ≤ band s := by unfold band; positivity

theorem band_pos {s : ℝ} (hs : |s| < 1) : 0 < band s :=
  mul_pos (pow_pos (lt_max_of_lt_right (sub_pos.mpr hs)) _) (by positivity)

theorem band_zero {s : ℝ} (hs : 1 ≤ |s|) : band s = 0 := by
  simp [band,max_eq_left (sub_nonpos.mpr hs)]

theorem band_partition {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    band (s-1) + band s = 1 := by
  rw [band,band,abs_of_nonpos (sub_nonpos.mpr hs.2),abs_of_nonneg hs.1,
    max_eq_right (by linarith [hs.1]),max_eq_right (sub_nonneg.mpr hs.2)]
  ring

theorem band_le (s : ℝ) : band s ≤ 1 := by
  by_cases h : |s| ≤ 1
  · have he := band_partition ⟨abs_nonneg s,h⟩
    have h₁ := band_nonneg (|s|-1)
    rw [show band |s| = band s by simp [band]] at he
    linarith
  rw [band_zero (le_of_not_ge h)]
  exact zero_le_one

theorem integrate_period {F : ℝ → ℝ} (hf : Function.Periodic F 1)
    (hi : IntervalIntegrable (fun s => band s * F s) volume (-1) 1) :
    (∫ s in (-1:ℝ)..1, band s * F s) = ∫ s in (0:ℝ)..1, F s := by
  have h₁ := hi.mono_set (show Set.uIcc (-1:ℝ) 0 ⊆ Set.uIcc (-1:ℝ) 1 by
    rw [Set.uIcc_of_le (by norm_num),Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc le_rfl zero_le_one)
  have h₂ := hi.mono_set (show Set.uIcc (0:ℝ) 1 ⊆ Set.uIcc (-1:ℝ) 1 by
    rw [Set.uIcc_of_le (by norm_num),Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc (by norm_num) le_rfl)
  have he := intervalIntegral.integral_comp_add_right (fun s => band s * F s)
    (a := 0) (b := 1) (-1)
  rw [zero_add,add_neg_cancel] at he
  have hx : IntervalIntegrable (fun s => band (s + -1) * F (s + -1)) volume 0 1 := by
    simpa only [sub_self,zero_sub,neg_neg] using h₁.comp_add_right (-1)
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,← he,
    ← intervalIntegral.integral_add hx h₂]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  rw [← sub_eq_add_neg,hf.sub_eq,← add_mul,band_partition hs,one_mul]

end NumberTheory.Distribution.DyadicMixture
