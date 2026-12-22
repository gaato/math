module

public import NumberTheory.Distribution.DyadicMixture.Band
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spreading the mass of a moving atom over a dyadic interval
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.DyadicMixture

open Real Filter Topology MeasureTheory
open scoped Classical


def position (d s : ℝ) := d * exp (-(log 2)*s)
def coordinate (d x : ℝ) := (log d - log x) / log 2

theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

variable {d x : ℝ} {g f : ℝ → ℝ}

theorem position_pos (hd : 0 < d) (s : ℝ) : 0 < position d s :=
  mul_pos hd (exp_pos _)

theorem coordinate_position (hd : 0 < d) (s : ℝ) : coordinate d (position d s) = s := by
  rw [coordinate,position,log_mul hd.ne' (exp_pos _).ne',log_exp]
  have hl := log_two_pos
  field_simp
  ring

theorem position_start (d : ℝ) : position d (-1) = d*2 := by
  rw [position,mul_neg_one,neg_neg,exp_log (by norm_num)]

theorem position_end (d : ℝ) : position d 1 = d/2 := by
  rw [position,mul_one,exp_neg,exp_log (by norm_num),div_eq_mul_inv]

theorem position_deriv (d s : ℝ) :
    HasDerivAt (position d) (-(log 2*position d s)) s := by
  convert (((hasDerivAt_id' s).const_mul (-log 2)).exp.const_mul d) using 1
  · rfl
  unfold position
  ring

/-- The density contribution of one atom d as its location
moves through [d/2, 2d] with the log coordinate. -/
def contribution (d : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  if 0 < x then band (coordinate d x) * g (coordinate d x) / (log 2*x) else 0

theorem continuous_contribution (d : ℝ) (hg : Continuous g) :
    ContinuousOn (contribution d g) (Set.Ioi 0) := by
  have hc : ContinuousOn (coordinate d) (Set.Ioi 0) :=
    (continuousOn_const.sub (continuousOn_id.log fun x hx => (ne_of_gt hx))).div_const _
  have hl := log_two_pos
  refine (((band_continuous.comp_continuousOn hc).mul (hg.comp_continuousOn hc)).div
    (continuousOn_const.mul continuousOn_id) (fun x hx => (mul_pos hl hx).ne')).congr ?_
  exact fun x hx => ite_eq_left hx

theorem contribution_off (hd : 0 < d) (g : ℝ → ℝ) (hx : x ∉ Set.Ioc (d/2) (d*2)) :
    contribution d g x = 0 := by
  unfold contribution
  split
  · rename_i hp
    suffices 1 ≤ |coordinate d x| by rw [band_zero this,zero_mul,zero_div]
    by_contra! hn
    rw [coordinate,abs_lt,lt_div_iff₀ log_two_pos,div_lt_iff₀ log_two_pos] at hn
    refine hx ⟨(log_lt_log_iff (by positivity) hp).mp ?_,
      (log_le_log_iff hp (by positivity)).mp ?_⟩
    · rw [log_div hd.ne' (by norm_num)]
      linarith
    rw [log_mul hd.ne' (by norm_num)]
    linarith
  rfl

theorem local_integral (hd : 0 < d) (hg : Continuous g) (hf : Continuous f) :
    Integrable (fun x => contribution d g x * f x) volume ∧
    (∫ x : ℝ, contribution d g x * f x) =
      ∫ s in (-1:ℝ)..1, band s * g s * f (position d s) := by
  let F x := contribution d g x * f x
  have he : F = (Set.Ioc (d/2) (d*2)).indicator F := by
    ext x
    by_cases hx : x ∈ Set.Ioc (d/2) (d*2)
    · exact (Set.indicator_of_mem hx F).symm
    rw [Set.indicator_of_notMem hx]
    simp [F,contribution_off hd g hx]
  have h₀ : d/2 ≤ d*2 := by linarith
  have hi : IntegrableOn F (Set.Ioc (d/2) (d*2)) volume :=
    ((continuous_contribution d hg).mul hf.continuousOn |>.mono
      (show Set.Icc (d/2) (d*2) ⊆ Set.Ioi 0 from fun _ hx => (half_pos hd).trans_le hx.1)
      |>.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  refine ⟨?_,?_⟩
  · change Integrable F volume
    rw [he]
    exact hi.integrable_indicator measurableSet_Ioc
  change (∫ x, F x) = _
  rw [he,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le h₀,
    ← position_start,← position_end,intervalIntegral.integral_symm]
  have hu := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := -1) (b := 1) (f := position d) (g := F) (f' := fun s => -(log 2 * position d s))
    (by unfold position; fun_prop) (fun x _ => position_deriv d x)
    (fun x _ => neg_nonpos.mpr (mul_pos log_two_pos (position_pos hd x)).le)
  rw [← hu,← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have hx := position_pos hd s
  have hl := log_two_pos
  simp only [Function.comp_apply,F,contribution,ite_eq_left hx,coordinate_position hd]
  field_simp

end NumberTheory.Distribution.DyadicMixture
