module

public import ArithmeticDerivative.Conjectures.CollisionEdge.Inequality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approaching the boundary and changing normalizations
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Edge

open Real Filter Topology

variable {a b : ℕ → ℕ} {y : ℝ}

theorem log_top (hb : Tendsto b atTop atTop) :
    Tendsto (fun i => log (b i)) atTop atTop :=
  tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hb)

theorem loglog_top (hb : Tendsto b atTop atTop) :
    Tendsto (fun i => log (log (b i))) atTop atTop :=
  tendsto_log_atTop.comp (log_top hb)

/-- Any finite second-order limit entails the maximal first-order rate. -/
theorem rate_of_second (hb : Tendsto b atTop atTop)
    (hy : Tendsto (fun i => secondRate (b i)) atTop (𝓝 y)) :
    Tendsto (fun i => rate rule (b i)) atTop (𝓝 topRate) := by
  have h := (hy.mul (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (log_top hb))).const_sub topRate
  rw [mul_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hb.eventually (eventually_gt_atTop 1),
    (loglog_top hb).eventually (eventually_gt_atTop 0)] with i hi ht
  have hl := log_pos (show (1:ℝ) < b i by exact_mod_cast hi)
  simp only [Function.comp_apply,id_eq,second_eq hi]
  field_simp
  ring

theorem relative_gap (hp : ∀ i, 0 < a i ∧ a i < b i ∧ D (a i) = D (b i))
    (hr : Tendsto (fun i => rate rule (b i)) atTop (𝓝 topRate)) :
    Tendsto (fun i => (↑(b i - a i : ℕ) : ℝ) / b i) atTop (𝓝 0) := by
  have h := (hr.const_sub topRate).div_const topRate
  rw [sub_self,zero_div] at h
  refine squeeze_zero (fun _ => by positivity) (fun i => ?_) h
  obtain ⟨ha,hab,he⟩ := hp i
  have hb : 1 < b i := by omega
  have hl := log_pos (show (1:ℝ) < b i by exact_mod_cast hb)
  have ht := topRate_pos
  have hz := gap_loss ha hab he
  rw [deficit,← rate_mul_log rule hb,← sub_mul] at hz
  rw [div_le_div_iff₀ (by positivity) ht]
  apply le_of_mul_le_mul_right _ hl
  linarith only [hz]

theorem gap_small (h : Tendsto (fun i => (↑(b i - a i : ℕ) : ℝ) / b i) atTop (𝓝 0))
    (hb : Tendsto b atTop atTop) (N : ℕ) :
    ∀ᶠ i in atTop, N * (b i - a i) ≤ b i := by
  have ht := h.const_mul (N:ℝ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const zero_lt_one,
    hb.eventually (eventually_gt_atTop 0)] with i hi hpos
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at hi
  exact_mod_cast hi.le

/-- Changing the denominator from log log a to log log b costs o(1)
for a sequence of finite normalized deficits. -/
theorem change_loglog (ha : Tendsto a atTop atTop)
    (hab : ∀ i, 1 < a i ∧ a i < b i)
    (hc : Tendsto (fun i => (b i:ℝ) / a i) atTop (𝓝 1))
    (hx : Tendsto (fun i => secondRate (a i)) atTop (𝓝 y)) :
    Tendsto (fun i => deficit (a i) / log (log (b i))) atTop (𝓝 y) := by
  have ht := ((log_ratio_of_close ha hab hc).log one_ne_zero).div_atTop (loglog_top ha)
  have h := hx.div (ht.const_add 1) (by norm_num)
  rw [add_zero,div_one] at h
  refine h.congr' ?_
  filter_upwards [(loglog_top ha).eventually (eventually_gt_atTop 0)] with i hi
  have hl := log_pos (show (1:ℝ) < a i by exact_mod_cast (hab i).1)
  have hl' := log_pos (show (1:ℝ) < b i by exact_mod_cast (hab i).1.trans (hab i).2)
  simp only [Pi.div_apply,secondRate,log_div hl'.ne' hl.ne']
  rw [add_comm,div_add_one hi.ne',sub_add_cancel,div_div_div_cancel_right₀ hi.ne']

end ArithmeticDerivative.Collision.Ordinary.Edge
