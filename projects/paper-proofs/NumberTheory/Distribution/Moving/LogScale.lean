module

public import NumberTheory.Distribution.Moving.Means
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import NumberTheory.Distribution.Means
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Replacing logarithmic weights by a step function on the log scale
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution.Moving.LogScale

open Real Filter Topology Finset MeasureTheory intervalIntegral

variable {w : ℝ} {f : ℕ → ℝ}

def sample (w : ℝ) (x : ℝ) := ⌊exp (w*x)⌋₊

def primitive (w : ℝ) (f : ℕ → ℝ) (t : ℝ) := w * ∫ x in (0:ℝ)..t, f (sample w x)

def edge (w : ℝ) (N : ℕ) := log ((N:ℝ)+1)/w

theorem measurable_sample (w : ℝ) : Measurable (sample w) :=
  Nat.floor_mono.measurable.comp (measurable_const.mul measurable_id).exp

theorem norm_bound (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1) (n : ℕ) : ‖f n‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (hf n).1]
  exact (hf n).2

theorem sample_integrable (w : ℝ) (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1) (a b t : ℝ) :
    IntervalIntegrable (fun x => f (sample w (t+x))) volume a b := by
  have h : Measurable (fun x => f (sample w (t+x))) := (measurable_of_countable f).comp ((measurable_sample w).comp
    (measurable_const.add measurable_id))
  apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun h.aestronglyMeasurable
  exact .of_forall fun _ => (norm_bound hf _).trans_eq norm_one.symm

private theorem cell (hw : 0 < w) (f : ℕ → ℝ) (N : ℕ) :
    w * (∫ x in edge w N..edge w (N+1), f (sample w x)) =
      (log ((N:ℝ)+1+1)-log ((N:ℝ)+1)) * f (N+1) := by
  let a := (N:ℝ)+1
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < a+1 := by positivity
  have he : edge w (N+1) = log (a+1)/w := by simp [edge,a]
  have hl : edge w N ≤ edge w (N+1) := by
    rw [he]
    exact div_le_div_of_nonneg_right (log_le_log ha (by linarith)) hw.le
  have hc : (∫ x in edge w N..edge w (N+1), f (sample w x)) =
      ∫ _ in edge w N..edge w (N+1), f (N+1) := by
    rw [integral_of_le hl,integral_of_le hl,← integral_Ico_eq_integral_Ioc,
      ← integral_Ico_eq_integral_Ioc (f := fun _ => f (N+1))]
    refine setIntegral_congr_fun measurableSet_Ico fun x hx => congrArg f ?_
    obtain ⟨h₀,h₁⟩ := hx
    rw [he] at h₁
    rw [sample,Nat.floor_eq_iff (exp_pos _).le,Nat.cast_add,Nat.cast_one]
    rw [edge,div_le_iff₀' hw] at h₀
    exact ⟨(log_le_iff_le_exp ha).mp h₀,(lt_log_iff_exp_lt hb).mp ((lt_div_iff₀' hw).mp h₁)⟩
  rw [hc,intervalIntegral.integral_const,smul_eq_mul,edge,edge,Nat.cast_add,Nat.cast_one]
  field_simp

private theorem log_step {a : ℝ} (ha : 0 < a) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ y/a - (log (a+1) - log a)*y ∧
    y/a - (log (a+1) - log a)*y ≤ 1/a - 1/(a+1) := by
  have hb : 0 < a+1 := by positivity
  have h₁ := log_le_sub_one_of_pos (div_pos hb ha)
  have h₂ := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div hb.ne' ha.ne',add_div,div_self ha.ne'] at h₁
  rw [log_div ha.ne' hb.ne',show a/(a+1) = 1-1/(a+1) by field_simp; ring] at h₂
  rw [div_eq_mul_one_div,mul_comm _ y,← mul_sub]
  have hp : 0 ≤ 1/a - (log (a+1) - log a) := by linarith
  exact ⟨mul_nonneg hy.1 hp,(mul_le_of_le_one_left hp hy.2).trans (by linarith)⟩


theorem basic_integrable (w : ℝ) (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1) (a b : ℝ) :
    IntervalIntegrable (fun x => f (sample w x)) volume a b := by
  simpa only [zero_add] using sample_integrable w hf a b 0

/-- Integrating up to log(N+1)/w charges the nth sample log(1+1/n).
The total discrepancy from weights 1/n is less than one. -/
theorem error_edge (hw : 0 < w) (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1) (N : ℕ) :
    0 ≤ weighted f N - primitive w f (edge w N) ∧
    weighted f N - primitive w f (edge w N) ≤ 1 - 1/((N:ℝ)+1) := by
  induction N with
  | zero => simp [weighted,primitive,edge]
  | succ n ih =>
    have hs : weighted f (n+1) = weighted f n + f (n+1)/((n:ℝ)+1) := by
      unfold weighted
      have he : Ioc 0 (n+1) = insert (n+1) (Ioc 0 n) := by ext; simp; omega
      rw [he,sum_insert (by simp),add_comm,Nat.cast_add,Nat.cast_one]
    have hi := integral_add_adjacent_intervals (basic_integrable w hf 0 (edge w n))
      (basic_integrable w hf _ (edge w (n+1)))
    have he := congrArg (w * ·) hi
    rw [mul_add,cell hw] at he
    have h := log_step (show 0 < (n:ℝ)+1 by positivity) (hf (n+1))
    unfold primitive at ih ⊢
    rw [hs,Nat.cast_add,Nat.cast_one,← he]
    constructor <;> linarith

def blocks (w : ℝ) (N : ℕ) := ⌊edge w N⌋₊

theorem blocks_top (hw : 0 < w) : Tendsto (blocks w) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_div_const hw)

theorem error_blocks (hw : 0 < w) (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1) (N : ℕ) :
    0 ≤ weighted f N - primitive w f (blocks w N) ∧
    weighted f N - primitive w f (blocks w N) ≤ 1+w := by
  have hp : 0 ≤ edge w N := div_nonneg (log_nonneg (by simp)) hw.le
  have h₁ : (blocks w N:ℝ) ≤ edge w N := Nat.floor_le hp
  have h₂ : edge w N < blocks w N+1 := Nat.lt_floor_add_one _
  have hi := basic_integrable w hf (blocks w N) (edge w N)
  have hu := integral_mono_on h₁ hi (intervalIntegrable_const (c := (1:ℝ)))
    (fun x _ => (hf _).2)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at hu
  have hl := integral_nonneg (μ := volume) h₁
    (f := fun x => f (sample w x)) (fun _ _ => (hf _).1)
  have he := integral_add_adjacent_intervals (basic_integrable w hf 0 _) hi
  have h := error_edge hw hf N
  unfold primitive at h ⊢
  rw [← he,mul_add] at h
  have h₃ := mul_le_of_le_one_right hw.le (hu.trans (by linarith : edge w N - blocks w N ≤ 1))
  constructor <;> linarith [mul_nonneg hw.le hl,show 0 < 1/((N:ℝ)+1) by positivity]


private theorem weighted_limit (hw : 0 < w) (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1)
    {c : ℝ} (hc : Tendsto (fun k : ℕ => primitive w f k / k) atTop (𝓝 c)) :
    Tendsto (fun n => weighted f n / blocks w n) atTop (𝓝 c) := by
  have hb := blocks_top hw
  have h := (tendsto_const_nhds (x := 1+w)).div_atTop (tendsto_natCast_atTop_atTop.comp hb)
  have h₀ : Tendsto (fun n => (weighted f n - primitive w f (blocks w n)) / blocks w n)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    · exact fun n => div_nonneg (error_blocks hw hf n).1 (by positivity)
    exact fun n => div_le_div_of_nonneg_right (error_blocks hw hf n).2 (by positivity)
  simpa only [Function.comp_def,sub_div,sub_add_cancel,zero_add] using h₀.add (hc.comp hb)

theorem logMean_limit (hw : 0 < w) (hf : ∀ n, f n ∈ Set.Icc (0:ℝ) 1)
    {c : ℝ} (hc : Tendsto (fun k : ℕ => primitive w f k / k) atTop (𝓝 (w*c))) :
    Tendsto (logMean f) atTop (𝓝 c) := by
  have h₁ : Tendsto (fun n => H n / blocks w n) atTop (𝓝 w) := by
    have h := weighted_limit hw (f := fun _ => 1)
      (fun _ => ⟨zero_le_one,le_rfl⟩) (c := w)
    simp only [weighted,one_div] at h
    apply h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [primitive,intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one,
      mul_div_cancel_right₀ _ (by positivity)]
  have h₂ := (weighted_limit hw hf hc).div h₁ hw.ne'
  rw [mul_div_cancel_left₀ _ hw.ne'] at h₂
  refine h₂.congr' ?_
  filter_upwards [(blocks_top hw).eventually (eventually_gt_atTop 0)] with n hn
  rw [Pi.div_apply,div_div_div_cancel_right₀ (by positivity)]
  rfl

end NumberTheory.Distribution.Moving.LogScale
