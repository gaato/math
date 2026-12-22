module

public import ArithmeticDerivative.Concentration.Windows.Variations
public import ArithmeticDerivative.Concentration.Windows.Envelopes
public import NumberTheory.Distribution.DyadicMixture.Smooth
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reweighting the differentiated counts by the sample size
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Windows
open Real Filter Topology Finset Phase NumberTheory.Distribution
open NumberTheory.Distribution.DyadicGaps
open scoped Classical


variable {m K : ℕ} {a x : ℝ} {p : ℝ → ℚ → ℝ}

private def gainSlope (a x : ℝ) :=
  deriv (countingProfile a) (2*x) * 2 - deriv (countingProfile a) x

private theorem gain_deriv (ha : topRate < a) (hx : 0 < x) :
    HasDerivAt (gain a) (gainSlope a x) x := by
  have h : HasDerivAt (fun u : ℝ => 2*u) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul 2
  exact ((counting_derivative ha (show 0 < 2*x by positivity)).comp x h).sub
    (counting_derivative ha hx)

private theorem phase_deriv (m : ℕ) (a y : ℝ) :
    HasDerivAt (phaseSize m a) (log (base a)*phaseSize m a y) y := by
  have h := ((hasDerivAt_id' y).const_rpow (base_pos a)).div_const (unitScale m)
  rw [mul_one,mul_div_assoc] at h
  exact h

private def factor (m : ℕ) (a y : ℝ) :=
  log (base a)*phaseSize m a y / gain a (phaseSize m a y)

private theorem factor_continuous (m : ℕ) (ha : topRate < a) : Continuous (factor m a) := by
  rw [continuous_iff_continuousAt]
  intro y
  have h := (phase_deriv m a y).continuousAt
  have h₁ := phaseSize_pos m a y
  exact (h.const_mul _).div ((gain_deriv ha h₁).continuousAt.comp h) (profile_gain ha h₁).ne'

private theorem gain_continuous (m : ℕ) (ha : topRate < a) :
    Continuous fun y => gainSlope a (phaseSize m a y) := by
  rw [continuous_iff_continuousAt]
  intro y
  have h := (phase_deriv m a y).continuousAt
  have hc := (counting_supports ha).2
  have hx := phaseSize_pos m a y
  have h' : ContinuousAt (fun t => deriv (countingProfile a) (2*t)) (phaseSize m a y) :=
    (hc _ (mul_pos zero_lt_two hx)).comp (continuousAt_id.const_mul _)
  exact ((h'.comp h).mul_const 2).sub ((hc _ hx).comp h)

private def rateSlope (m : ℕ) (a : ℝ) (p : ℝ → ℚ → ℝ) (d : ℚ) (y : ℝ) :=
  factor m a y * (deriv (gapProfile m a p d) (phaseSize m a y) -
    p y d * gainSlope a (phaseSize m a y))

private theorem rate_deriv (hp : PhaseWeights m K a p) (hm : 0 < m)
    (ha : topRate < a) (d : ℚ) (y : ℝ) :
    HasDerivAt (fun u => p u d) (rateSlope m a p d y) y := by
  have h (u : ℝ) : gapProfile m a p d (phaseSize m a u) = p u d * gain a (phaseSize m a u) := by
    rw [gapProfile,phaseAt_size m ha u]
  have hg (u : ℝ) : 0 < gain a (phaseSize m a u) := profile_gain ha (phaseSize_pos m a u)
  have h₁ := (hp.gap_derivative hm ha d (phaseSize_pos m a y)).1
  have h₂ := gain_deriv ha (phaseSize_pos m a y)
  have h₃ := ((h₁.comp y (phase_deriv m a y)).div (h₂.comp y (phase_deriv m a y)) (hg y).ne')
  have he : ((gapProfile m a p d ∘ phaseSize m a) / (gain a ∘ phaseSize m a)) =
      fun u => p u d := by
    ext u
    rw [Pi.div_apply,Function.comp_apply,Function.comp_apply,h,mul_div_cancel_right₀ _ (hg u).ne']
  rw [he,Function.comp_apply,Function.comp_apply,h] at h₃
  convert h₃ using 1
  unfold rateSlope factor
  have hh := hg y
  field_simp

theorem PhaseWeights.slopes (hp : PhaseWeights m K a p) (hm : 0 < m)
    (ha : topRate < a) : ∃ q, DyadicMixture.Slopes p q := by
  refine ⟨rateSlope m a p,rate_deriv hp hm ha,?_,?_⟩
  · intro d
    rw [continuous_iff_continuousAt]
    intro y
    have h := (hp.gap_derivative hm ha d (phaseSize_pos m a y)).2.comp
      (phase_deriv m a y).continuousAt
    exact (factor_continuous m ha).continuousAt.mul
      (h.sub ((hp.continuous hm ha d).continuousAt.mul (gain_continuous m ha).continuousAt))
  have hmono : Monotone (phaseSize m a) := fun _ _ h => div_le_div_of_nonneg_right
    (rpow_le_rpow_of_exponent_le (base_gt ha).le h) (unit_pos m).le
  let I := Set.Icc (-1:ℝ) 1
  obtain ⟨v,hv,h₁⟩ := hp.gap_envelope hm ha (phaseSize_pos m a (-1))
    (hmono (by norm_num : (-1:ℝ) ≤ 1))
  obtain ⟨w,hw,h₂⟩ := hp.envelope hm ha
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := I)
    (factor_continuous m ha).continuousOn
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := I)
    (gain_continuous m ha).continuousOn
  have hz : (0:ℝ) ∈ I := by simp [I]
  have hA' := (norm_nonneg _).trans (hA 0 hz)
  refine ⟨_,(hv.add (hw.mul_right B)).mul_left A,?_⟩
  intro y hy d
  rw [rateSlope,abs_mul]
  have hu := h₁ _ ⟨hmono hy.1,hmono hy.2⟩ d
  apply mul_le_mul (by simpa only [Real.norm_eq_abs] using hA y hy) _ (abs_nonneg _) hA'
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg ((hp y).1.nonneg d)]
  exact add_le_add hu (mul_le_mul (h₂ y hy d) (by simpa only [Real.norm_eq_abs] using hB y hy)
    (abs_nonneg _) (((hp y).1.nonneg d).trans (h₂ y hy d)))

end ArithmeticDerivative.Collision.Ordinary.Windows
