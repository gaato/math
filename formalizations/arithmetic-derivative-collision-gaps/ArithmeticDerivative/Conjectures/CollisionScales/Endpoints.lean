module

public import ArithmeticDerivative.Conjectures.CollisionScales.Multiplier
public import ArithmeticDerivative.Conjectures.CollisionEdge.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rates and gaps when log c is of order n log n
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Scale

open Real Filter Topology Edge

variable {n c u : ℕ → ℕ} {r τ α : ℝ}

/-- Either reduced input contributes negligibly to the leading order. -/
theorem endpoint (hn : Tendsto n atTop atTop) (hc : ∀ i, 0 < c i)
    (hu : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => log (u i) / log (n i)) atTop (𝓝 1))
    (hr : Tendsto (fun i => rate rule (u i)) atTop (𝓝 α))
    (ht : 0 < τ)
    (hs : Tendsto (fun i => slope rule (c i) / ((n i:ℝ)*log (n i))) atTop (𝓝 (r*τ)))
    (hv : Tendsto (fun i => log (c i) / ((n i:ℝ)*log (n i))) atTop (𝓝 τ)) :
    Tendsto (fun i => rate rule (c i*u i)) atTop (𝓝 r) ∧
      Tendsto (fun i => log ↑(c i*u i : ℕ) / ((n i:ℝ)*log (n i))) atTop (𝓝 τ) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have hsize := hv.add (hl.div_atTop h)
  rw [add_zero] at hsize
  have hlog : Tendsto (fun i => log ↑(c i*u i : ℕ) / ((n i:ℝ)*log (n i))) atTop (𝓝 τ) := by
    refine hsize.congr' ?_
    filter_upwards [hu.eventually (eventually_gt_atTop 0)] with i hi
    have hpos := hc i
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),add_div,
      Function.comp_apply,div_div,mul_comm (log (n i))]
  have hnum := hs.add ((hr.mul hl).div_atTop h)
  rw [add_zero] at hnum
  have hg := hnum.div hlog ht.ne'
  rw [mul_div_cancel_right₀ _ ht.ne'] at hg
  refine ⟨hg.congr' ?_,hlog⟩
  filter_upwards [hu.eventually (eventually_gt_atTop 1),
    hn.eventually (eventually_gt_atTop 1)] with i hi hj
  have hp := log_pos (show (1:ℝ) < n i by exact_mod_cast hj)
  change _ = slope rule (c i*u i) / log ↑(c i*u i : ℕ)
  simp only [Pi.div_apply]
  rw [ordinary_rule.slope_mul (hc i) (by omega : 0 < u i),
    ← mul_div_assoc,rate_mul_log rule hi,Function.comp_apply,div_div,mul_comm (log (n i)),
    ← add_div,div_div_div_cancel_right₀ (by positivity)]

theorem scales (hn : Tendsto n atTop atTop) (hc : ∀ i, 0 < c i) (ht : 0 < τ)
    (hv : Tendsto (fun i => log (c i) / ((n i:ℝ)*log (n i))) atTop (𝓝 τ))
    (hb : Tendsto (fun i => log ↑(c i*(n i+1) : ℕ) / ((n i:ℝ)*log (n i))) atTop (𝓝 τ)) :
    Tendsto (fun i => relativeScale (c i*n i) (c i*(n i+1))) atTop (𝓝 τ) ∧
      Tendsto (fun i => gapExponent (c i*n i) (c i*(n i+1))) atTop (𝓝 1) := by
  have hr := hb.div (loglog_scale hn ht hb) one_ne_zero
  have he := hv.div hb ht.ne'
  rw [div_one] at hr
  rw [div_self ht.ne'] at he
  constructor
  · refine hr.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 1)] with i hi
    have hp := log_pos (show (1:ℝ) < n i by exact_mod_cast hi)
    have hci := hc i
    have hg : c i*(n i+1)-c i*n i = c i := by rw [mul_add,mul_one,Nat.add_sub_cancel_left]
    rw [Pi.div_apply,relativeScale,hg,Nat.cast_mul (c i) (n i),← div_div, div_div_div_cancel_right₀ hp.ne']
    field_simp
  refine he.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 1)] with i hi
  have hp := log_pos (show (1:ℝ) < n i by exact_mod_cast hi)
  rw [Pi.div_apply,gapExponent_scaled,div_div_div_cancel_right₀ (by positivity)]

end ArithmeticDerivative.Collision.Ordinary.Scale
