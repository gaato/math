module

public import ArithmeticDerivative.Concentration.Windows.WeightSlopes
public import NumberTheory.Distribution.DyadicMixture.Mixture
public import NumberTheory.Distribution.Moving.GeometricMeans
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A positive continuously differentiable limiting density for logarithmically sampled gaps
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Windows
open Real Filter Topology Finset Phase NumberTheory.Distribution
open NumberTheory.Distribution.DyadicGaps
open scoped Classical


open MeasureTheory DyadicMixture

variable {m K : ℕ} {a : ℝ} {f : ℝ → ℝ} {p : ℝ → ℚ → ℝ}

private theorem loc (ha : topRate < a) (y : ℝ) (d : ℚ) :
    ((base a ^ y) ^ (topRate/a))⁻¹ * (d:ℝ) = position d y := by
  have hb := base_pos a
  rw [← rpow_mul hb.le,mul_comm y,rpow_mul hb.le,base_theta ha,
    rpow_def_of_pos (by norm_num),position,neg_mul,exp_neg,mul_comm]

private theorem average_bound (s : Finset ℕ) (u : ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    average s u f ∈ Set.Icc (0:ℝ) 1 := by
  rw [DyadicGaps.average]
  refine ⟨div_nonneg (sum_nonneg fun _ _ => (hf _).1) (by positivity),?_⟩
  have h := sum_le_card_nsmul (starts s) (fun i => f (gap s i / u)) 1 (fun _ _ => (hf _).2)
  rw [nsmul_eq_mul,mul_one] at h
  exact (div_le_div_of_nonneg_right h (by positivity)).trans (div_self_le_one _)

theorem PhaseWeights.weights (hp : PhaseWeights m K a p) (hm : 0 < m) (ha : topRate < a) :
    Weights p where
  nonneg := fun y => (hp y).1.nonneg
  total := fun y => (hp y).1.total
  atoms := fun y => (hp y).2
  continuous := hp.continuous hm ha
  envelope := hp.envelope hm ha

/-- For the logarithmic average, an integer window X has weight 1/X,
and every gap in that window has the same conditional weight. -/
theorem PhaseWeights.log_mean (hp : PhaseWeights m K a p) (hm : 0 < m) (ha : topRate < a)
    (hf : Continuous f) (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (logMean fun X => average (block m K a X) ((X:ℝ)^(topRate/a)) f)
      atTop (𝓝 (∫ x, density p x * f x)) := by
  rw [(hp.weights hm ha).integral hp.scale hf hb]
  apply Moving.LogScale.logMean_of_geometric (base_gt ha) (fun _ => average_bound _ _ hb)
  intro s
  have h := (hp s).1.weak f hf hb
  simp_rw [loc ha] at h
  exact h

/-- Sampling over all integer cutoffs with weights proportional to 1/X
produces a strictly positive C¹ probability density on (0,∞). -/
theorem logarithmic_gap_law (hm : 0 < m) (K : ℕ) (ha : topRate < a) :
    ∃ g : ℝ → ℝ, Integrable g volume ∧ (∫ x, g x) = 1 ∧
      (∀ x ≤ 0, g x = 0) ∧ ContDiffOn ℝ 1 g (Set.Ioi 0) ∧ (∀ x > 0, 0 < g x) ∧
      ∀ f : ℝ → ℝ, Continuous f → (∀ x, f x ∈ Set.Icc (0:ℝ) 1) →
        Tendsto (logMean fun X => average (block m K a X) ((X:ℝ)^(topRate/a)) f)
          atTop (𝓝 (∫ x, g x * f x)) := by
  obtain ⟨p,hp⟩ := weights_exist hm K ha
  have hw := hp.weights hm ha
  obtain ⟨hi,he⟩ := hw.probability hp.scale
  obtain ⟨q,hq⟩ := hp.slopes hm ha
  exact ⟨density p,hi,he,fun x hx => ite_eq_right (not_lt.mpr hx),hw.density_smooth hq,
    fun _ hx => hw.density_pos hx,fun _ hf hb => hp.log_mean hm ha hf hb⟩

end ArithmeticDerivative.Collision.Ordinary.Windows
