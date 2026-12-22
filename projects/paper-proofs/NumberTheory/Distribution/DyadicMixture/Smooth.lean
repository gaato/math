module

public import NumberTheory.Distribution.DyadicMixture.Density
public import NumberTheory.Distribution.DyadicMixture.BandSlope
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differentiating a dyadic mixture on the logarithmic scale
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicMixture

open Real Filter Topology MeasureTheory
open scoped Classical


/-- Uniform bounds on just two adjacent periods suffice since the
partition of unity and its derivative vanish outside them. -/
structure Slopes (p : ℝ → ℚ → ℝ) (q : ℚ → ℝ → ℝ) : Prop where
  derivative : ∀ d s, HasDerivAt (fun u => p u d) (q d s) s
  continuous : ∀ d, Continuous (q d)
  envelope : ∃ v : ℚ → ℝ, Summable v ∧ ∀ s ∈ Set.Icc (-1:ℝ) 1, ∀ d, |q d s| ≤ v d

variable {p : ℝ → ℚ → ℝ} {q : ℚ → ℝ → ℝ}

private def shift (d : ℚ) (y : ℝ) := log d / log 2 - y

private def part (p : ℝ → ℚ → ℝ) (d : ℚ) (y : ℝ) :=
  band (shift d y) * p (shift d y) d

private def change (p : ℝ → ℚ → ℝ) (q : ℚ → ℝ → ℝ) (d : ℚ) (y : ℝ) :=
  -(bandSlope (shift d y) * p (shift d y) d + band (shift d y) * q d (shift d y))

private theorem smooth_sum (hp : Weights p) (hq : Slopes p q) :
    ContDiff ℝ 1 (fun y => ∑' d, part p d y) := by
  obtain ⟨v,hv,he⟩ := hp.envelope
  obtain ⟨w,hw,he'⟩ := hq.envelope
  have hs : Summable fun d => part p d 0 :=
    hv.of_nonneg_of_le (fun _ => mul_nonneg (band_nonneg _) (hp.nonneg _ _))
      fun d => hp.band_le_weight _ d he
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1:ℝ) 1) bandSlope_continuous.continuousOn
  have h₁ (d : ℚ) (y : ℝ) : HasDerivAt (part p d) (change p q d y) y := by
    have h : HasDerivAt (shift d) (-1) y := (hasDerivAt_id' y).const_sub _
    have h' := ((band_deriv (shift d y)).fun_mul (hq.derivative d (shift d y))).comp y h
    rw [mul_neg_one] at h'
    exact h'
  have h₂ (d : ℚ) : Continuous (change p q d) := by
    have h : Continuous (shift d) := continuous_const.sub continuous_id
    exact (((bandSlope_continuous.comp h).mul ((hp.continuous d).comp h)).add
      ((band_continuous.comp h).mul ((hq.continuous d).comp h))).neg
  have h₃ (d : ℚ) (y : ℝ) : ‖change p q d y‖ ≤ C*v d + w d := by
    have hz : (0:ℝ) ∈ Set.Icc (-1:ℝ) 1 := by norm_num
    have hC' := (norm_nonneg _).trans (hC 0 hz)
    rw [Real.norm_eq_abs,change,abs_neg]
    by_cases h : |shift d y| ≤ 1
    · have hy := abs_le.mp h
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (hp.nonneg _ _),abs_of_nonneg (band_nonneg _)]
      exact add_le_add (mul_le_mul (by simpa only [Real.norm_eq_abs] using hC _ hy)
        (he _ hy d) (hp.nonneg _ _) hC')
        ((mul_le_of_le_one_left (abs_nonneg _) (band_le _)).trans (he' _ hy d))
    rw [band_zero (le_of_not_ge h),bandSlope_zero (le_of_not_ge h),zero_mul,zero_mul,
      zero_add,abs_zero]
    exact add_nonneg (mul_nonneg hC' ((hp.nonneg _ _).trans (he 0 hz d)))
      ((abs_nonneg _).trans (he' 0 hz d))
  have hu := (hv.mul_left C).add hw
  have h := hasDerivAt_tsum hu h₁ h₃ hs
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y => (h y).differentiableAt,?_⟩
  rw [show deriv (fun y => ∑' d, part p d y) = fun y => ∑' d, change p q d y from
    funext fun y => (h y).deriv]
  exact continuous_tsum h₂ hu h₃

theorem Weights.density_smooth (hp : Weights p) (hq : Slopes p q) :
    ContDiffOn ℝ 1 (density p) (Set.Ioi 0) := by
  have hl : ContDiffOn ℝ 1 (fun x => log x / log 2) (Set.Ioi 0) :=
    (Real.contDiffOn_log.mono (fun x hx => (show 0 < x from hx).ne')).div_const _
  have hd : ContDiffOn ℝ 1 (fun x : ℝ => log 2 * x) (Set.Ioi 0) :=
    contDiffOn_const.mul contDiffOn_id
  apply (((smooth_sum hp hq).comp_contDiffOn hl).div hd
    (fun x hx => (mul_pos log_two_pos hx).ne')).congr
  intro x hx
  simp only [density,ite_eq_left (show 0 < x from hx),Function.comp_apply,Pi.div_apply,
    numerator,part,coordinate,shift,sub_div]

end NumberTheory.Distribution.DyadicMixture
