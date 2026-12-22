module

public import NumberTheory.Counting.Smooth

/-!
# The two scales in the repeated largest prime estimate

Write W = √(log N log log N) and A = log W. Working with 2√(A log N)
keeps the log log log N correction until all costs of size W/A are absorbed.
-/

@[expose] public section
namespace NumberTheory.Rankin
noncomputable section
open Real Filter Topology

def ivicScale (N : ℕ) := √(log N * log (log N))
def saving (N : ℕ) := 2 * √(log (ivicScale N) * log N)
def lossScale (N : ℕ) := ivicScale N / log (ivicScale N)

theorem ivicScale_eq (N : ℕ) : ivicScale N = rootLog N * √(log (log N)) :=
  sqrt_mul (log_natCast_nonneg _) _

theorem loglog_top : Tendsto (fun N : ℕ => log (log N)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem ivicScale_top : Tendsto ivicScale atTop atTop := by
  rw [funext ivicScale_eq]
  exact rootLog_top.atTop_mul_atTop₀ (tendsto_sqrt_atTop.comp loglog_top)

theorem scale_log {N : ℕ} (hn : 1 < N) (hy : 0 < log (log N)) :
    2 * log (ivicScale N) = log (log N) + log (log (log N)) := by
  have hL := log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  rw [ivicScale,log_sqrt (by positivity),log_mul hL.ne' hy.ne']
  ring

theorem scale_bounds {N : ℕ} (hn : 1 < N) (hy : 1 ≤ log (log N)) :
    log (log N) ≤ 2 * log (ivicScale N) ∧ log (ivicScale N) ≤ log (log N) := by
  have hy' : 0 < log (log N) := by linarith
  constructor <;> linarith only [scale_log hn hy',log_nonneg hy,log_le_sub_one_of_pos hy']

theorem lossScale_budget :
    ∀ᶠ N : ℕ in atTop, let a := log (ivicScale N)
      32*a*exp (a/2) ≤ lossScale N := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1/2) (by norm_num)
  have ht' := tendsto_log_atTop.comp ivicScale_top
  filter_upwards [ivicScale_top.eventually (eventually_gt_atTop 1),
    ht'.eventually (ht.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1/32)))] with N hn h
  let a := log (ivicScale N)
  have ha : 0 < a := log_pos hn
  change a ^ (2:ℝ) * exp (-(1/2) * a) ≤ 1/32 at h
  rw [rpow_two,show -(1/2)*a = -(a/2) by ring,exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (by positivity)] at h
  change 32*a*exp (a/2) ≤ ivicScale N / a
  rw [le_div_iff₀ ha]
  have he : exp (a/2) * exp (a/2) = ivicScale N := by
    rw [← exp_add,add_halves,exp_log (by linarith : 0 < ivicScale N)]
  linarith only [mul_le_mul_of_nonneg_right h (exp_pos (a/2)).le,he]

theorem lossScale_top : Tendsto lossScale atTop atTop := by
  have ht := tendsto_log_atTop.comp ivicScale_top
  refine tendsto_atTop_mono' _ ?_ ht
  filter_upwards [lossScale_budget,ht.eventually (eventually_ge_atTop 0)] with N h hn
  have ha : 0 ≤ log (ivicScale N) := hn
  exact le_trans (by nlinarith [one_le_exp_iff.mpr (div_nonneg ha (by norm_num : (0:ℝ) ≤ 2))] :
    log (ivicScale N) ≤ 32*log (ivicScale N)*exp (log (ivicScale N)/2)) h

/-- The second term in the saving dominates any fixed multiple of W/A. -/
theorem saving_slack {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, √2 * ivicScale N + c * lossScale N ≤ saving N := by
  filter_upwards [eventually_gt_atTop 1,loglog_top.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp ivicScale_top).eventually (eventually_ge_atTop c),
    (tendsto_log_atTop.comp loglog_top).eventually (eventually_ge_atTop (5*c))] with N hn hy ha hz
  let a := log (ivicScale N)
  let y := log (log N)
  change c ≤ a at ha
  have ha' := hc.trans_le ha
  have hy' : 0 < y := zero_lt_one.trans_le hy
  have hw : ivicScale N ^ 2 = log N * y :=
    sq_sqrt (mul_nonneg (log_natCast_nonneg _) hy'.le)
  have hs : saving N ^ 2 = 4*a*log N := by
    rw [saving,mul_pow,sq_sqrt (mul_nonneg ha'.le (log_natCast_nonneg _))]
    unfold a
    ring
  have h₁ : (√2 + c/a)^2 ≤ 2 + 5 * (c/a) := by
    have hca : c/a ≤ 1 := (div_le_one ha').mpr ha
    have hrt : √2 ≤ 2 := (sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),show 0 ≤ c/a by positivity]
  have h₂ : (2+5*(c/a))*y ≤ 4*a := by
    have hl : 2*a = y + log y := scale_log hn hy'
    have h : y ≤ 2*a := (scale_bounds hn hy).1
    change 5*c ≤ log y at hz
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ c/a by positivity)
    rw [show c/a * (2*a) = 2*c by field_simp] at h'
    linarith
  apply le_of_sq_le_sq _ (by unfold saving; positivity)
  rw [hs,show √2 * ivicScale N + c * lossScale N = (√2+c/a)*ivicScale N by
    unfold lossScale a; ring,mul_pow,hw,mul_left_comm,mul_comm (4*a)]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h₁ hy'.le).trans h₂)
    (log_natCast_nonneg _)

end
end NumberTheory.Rankin
