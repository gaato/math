module

public import NumberTheory.Distribution.Moving.LogScale
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic sampling as a mixture of geometric means
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.Moving.LogScale

open Real Filter Topology Finset MeasureTheory intervalIntegral

variable {f : ℕ → ℝ} {w B : ℝ}

/-- Average one observation per block, at a common log coordinate x. -/
def perPhase (w : ℝ) (f : ℕ → ℝ) (N : ℕ) (x : ℝ) :=
  cesaro (fun k => f (sample w (k+x))) N

theorem integral_perPhase (w : ℝ) (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1) (N : ℕ) :
    w * (∫ x in (0:ℝ)..1, perPhase w f N x) = primitive w f N / N := by
  have hi (i : ℕ) := sample_integrable w hf 0 1 i
  have he (k : ℕ) : (∫ x in (0:ℝ)..1, f (sample w (k+x))) =
      ∫ x in (k:ℝ)..↑(k+1:ℕ), f (sample w x) := by
    simpa only [add_zero,Nat.cast_add,Nat.cast_one] using
      integral_comp_add_left (a := 0) (b := 1) (fun x => f (sample w x)) k
  have hh := sum_integral_adjacent_intervals (a := (↑·)) (n := N)
    (fun _ _ => basic_integrable w hf _ _)
  rw [Nat.cast_zero] at hh
  unfold perPhase cesaro
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum (f := fun (k : ℕ) x => f (sample w (k+x)))
    (fun i _ => hi i)]
  simp_rw [he]
  rw [hh,primitive,mul_div_assoc]

theorem measurable_perPhase (w : ℝ) (f : ℕ → ℝ) (N : ℕ) :
    Measurable (perPhase w f N) := by
  refine Measurable.div_const (Finset.measurable_fun_sum _ fun i _ => ?_) _
  exact (measurable_of_countable f).comp ((measurable_sample w).comp
    (measurable_const.add measurable_id))

theorem perPhase_bound (w : ℝ) (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1) (N : ℕ) (x : ℝ) :
    ‖perPhase w f N x‖ ≤ 1 := by
  rw [perPhase,cesaro,norm_div,Real.norm_natCast]
  have hh := (norm_sum_le (range N) (fun k => f (sample w (k+x)))).trans
    (sum_le_card_nsmul _ _ 1 (fun _ _ => norm_bound hf _))
  rw [nsmul_eq_mul,mul_one,card_range] at hh
  exact (div_le_div_of_nonneg_right hh (by positivity)).trans (div_self_le_one _)

theorem logMean_of_phase (hw : 0 < w) (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1) (g : ℝ → ℝ)
    (hg : ∀ x, Tendsto (fun N => perPhase w f N x) atTop (𝓝 (g x))) :
    Tendsto (logMean f) atTop (𝓝 (∫ x in (0:ℝ)..1, g x)) := by
  apply logMean_limit hw hf
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := 0) (b := 1) (f := g) (F := perPhase w f) (l := atTop)
    (fun _ => (1:ℝ)) (.of_forall fun N => (measurable_perPhase w f N).aestronglyMeasurable)
    (.of_forall fun N => .of_forall fun x _ => perPhase_bound w hf N x) intervalIntegrable_const
    (.of_forall fun x _ => hg x)
  exact (h.const_mul w).congr (integral_perPhase w hf)

/-- Equal-weight averages along every fixed phase of a geometric
sequence determine the logarithmic mean over all positive integers.
No regularity in the phase variable is assumed. -/
theorem logMean_of_geometric (hB : 1 < B) (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1) (g : ℝ → ℝ)
    (hg : ∀ s : ℝ, Tendsto (cesaro fun k => f ⌊B^s*B^k⌋₊) atTop (𝓝 (g s))) :
    Tendsto (logMean f) atTop (𝓝 (∫ x in (0:ℝ)..1, g x)) := by
  have hb := zero_lt_one.trans hB
  apply logMean_of_phase (log_pos hB) hf
  intro x
  refine (hg x).congr fun N => ?_
  have hs (k : ℕ) : sample (log B) (k+x) = ⌊B^x*B^k⌋₊ := by
    rw [sample,add_comm,mul_add,exp_add,← rpow_def_of_pos hb,← rpow_def_of_pos hb,rpow_natCast]
  simp only [perPhase,hs]

end NumberTheory.Distribution.Moving.LogScale
