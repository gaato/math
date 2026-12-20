module

public import ArithmeticDerivative.Conjectures.CollisionEdge.Approach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the reduced index to log log of the collision inputs
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Edge

open Real Filter Topology

variable {n u c z : ℕ → ℕ} {α δ t : ℝ}

/-- If log z is asymptotic to a positive multiple of n log n,
then log log z is asymptotic to log n. -/
theorem loglog_scale (hn : Tendsto n atTop atTop) (hd : 0 < δ)
    (hs : Tendsto (fun i => log (z i) / ((n i:ℝ) * log (n i))) atTop (𝓝 δ)) :
    Tendsto (fun i => log (log (z i)) / log (n i)) atTop (𝓝 1) := by
  have ht := log_top hn
  have hl := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have hv := (((hs.log hd.ne').div_atTop ht).add hl).const_add 1
  rw [add_zero,add_zero] at hv
  refine hv.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 1),
    hs.eventually_const_lt hd] with i hi hu
  have hp := log_pos (show (1:ℝ) < n i by exact_mod_cast hi)
  have ha : 0 < log (z i) := by
    rwa [lt_div_iff₀ (by positivity),zero_mul] at hu
  simp only [Function.comp_apply,id_eq,log_div ha.ne' (by positivity : (n i:ℝ)*log (n i) ≠ 0),
    log_mul (by positivity : (n i:ℝ) ≠ 0) hp.ne']
  field_simp
  ring

/-- A multiplier with slope of order n log n and deficit of order
log n shifts the normalized deficit of each endpoint by t. -/
theorem shift (hn : Tendsto n atTop atTop) (hc : ∀ i, 0 < c i)
    (hu : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => log (u i) / log (n i)) atTop (𝓝 1))
    (hr : Tendsto (fun i => rate rule (u i)) atTop (𝓝 α))
    (hd : 0 < δ)
    (hs : Tendsto (fun i => slope rule (c i) / ((n i:ℝ)*log (n i))) atTop (𝓝 δ))
    (hv : Tendsto (fun i => deficit (c i) / log (n i)) atTop (𝓝 t)) :
    Tendsto (fun i => secondRate (c i*u i)) atTop (𝓝 (t + (topRate-α))) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have hsize := (((hv.div_atTop ht).add hs).div_const topRate).add (hl.div_atTop ht)
  rw [zero_add,add_zero] at hsize
  have hlog : Tendsto (fun i => log ↑(c i*u i : ℕ) / ((n i:ℝ) * log (n i)))
      atTop (𝓝 (δ/topRate)) := by
    refine hsize.congr' ?_
    filter_upwards [hu.eventually (eventually_gt_atTop 1),
      hn.eventually (eventually_gt_atTop 1)] with i hi hj
    have hpos := hc i
    have hp := log_pos (show (1:ℝ) < n i by exact_mod_cast hj)
    have := topRate_pos
    simp only [Function.comp_apply,deficit,Nat.cast_mul,log_mul
      (by positivity : (c i:ℝ) ≠ 0) (by positivity : (u i:ℝ) ≠ 0)]
    field_simp
    ring
  have hden := loglog_scale hn (div_pos hd topRate_pos) hlog
  have hnum := hv.add ((hr.const_sub topRate).mul hl)
  rw [mul_one] at hnum
  have h := hnum.div hden one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [hu.eventually (eventually_gt_atTop 1),
    (log_top hn).eventually (eventually_gt_atTop 0)] with i hi hj
  have hpos := hc i
  simp only [Pi.div_apply,secondRate,additive hpos (by omega : 0 < u i)]
  rw [← mul_div_assoc,← add_div,div_div_div_cancel_right₀ hj.ne',
    sub_mul,rate_mul_log rule hi]
  rfl

end ArithmeticDerivative.Collision.Ordinary.Edge
