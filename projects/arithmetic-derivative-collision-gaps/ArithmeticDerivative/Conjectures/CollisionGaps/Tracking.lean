module

public import ArithmeticDerivative.Conjectures.CollisionGaps.Joint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Recovering both rates from the first input

A bounded error on the initial slope costs o(1) on the corresponding
rate. When the target rate is nonzero, the large-output condition
then follows automatically. Zero will be reached by approximation.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision

open Real Filter Topology

variable {d : ℕ → ℤ} {a b n c : ℕ → ℕ} {r : ℝ}

/-- A bounded error on the logarithmic derivative suffices. -/
theorem rate_of_bounded_error (ha : Tendsto a atTop atTop) (h₁ : ∀ i, 1 < a i)
    (h : ∀ i, |slope d (a i) - r * log (a i)| < 1) :
    Tendsto (fun i => rate d (a i)) atTop (𝓝 r) := by
  have hl := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ha)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (hl.const_div_atTop 1)
  have hi := log_pos (show (1:ℝ) < a i by exact_mod_cast h₁ i)
  rw [Real.dist_eq, rate, div_sub' hi.ne', abs_div, abs_of_pos hi, mul_comm _ r]
  exact div_le_div_of_nonneg_right (h i).le hi.le

theorem rate_of_close (ha : Tendsto a atTop atTop)
    (hab : ∀ i, 1 < a i ∧ a i < b i)
    (ht : Tendsto (fun i => (b i : ℝ) / a i) atTop (𝓝 1))
    (he : ∀ i, d (a i) = d (b i))
    (hr : Tendsto (fun i => rate d (a i)) atTop (𝓝 r)) :
    Tendsto (fun i => rate d (b i)) atTop (𝓝 r) := by
  have hx := hr.div (ht.mul (log_ratio_of_close ha hab ht)) (by norm_num)
  rw [one_mul, div_one] at hx
  refine hx.congr (fun i => ?_)
  obtain ⟨h₁,h₂⟩ := hab i
  have ua := log_pos (show (1:ℝ) < a i by exact_mod_cast h₁)
  have ub := log_pos (show (1:ℝ) < b i by exact_mod_cast h₁.trans h₂)
  have va : 0 < a i := by omega
  have vb : 0 < b i := by omega
  simp only [rate, Pi.div_apply, he]
  field_simp

theorem unbounded_of_rate (hb : Tendsto b atTop atTop)
    (h₁ : ∀ i, 1 < b i) (hr : Tendsto (fun i => rate d (b i)) atTop (𝓝 r)) (h : r ≠ 0) :
    Tendsto (fun i => |(d (b i) : ℝ)| / b i) atTop atTop := by
  have hl := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hb)
  refine (hr.abs.pos_mul_atTop (abs_pos.mpr h) hl).congr (fun i => ?_)
  have hpos := (Nat.cast_nonneg (α := ℝ) (b i))
  simp only [Function.comp_apply]
  rw [← abs_of_nonneg (log_natCast_nonneg (b i)), ← abs_mul,
    rate_mul_log d (h₁ i), slope, abs_div, abs_of_nonneg hpos]

/-- The same colliding pairs eventually meet all the quantitative
conditions. No upper bound on the gap is used. -/
theorem eventually_hit (h : LeibnizZ d) {m : ℕ} (hr : r ≠ 0)
    (hn : ∀ i, i + 1 < n i) (hc : ∀ i, 0 < c i) (hm : ∀ i, m ∣ c i)
    (he : ∀ i, d (c i*n i) = d (c i*(n i+1)))
    (hl : Tendsto (fun i => rate d (c i*n i)) atTop (𝓝 r))
    (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, RateHit d m K r ε (n i) (c i) := by
  let a (i : ℕ) := c i * n i
  let b (i : ℕ) := c i * (n i + 1)
  have ht : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun i => (Nat.le_succ i).trans (hn i).le) tendsto_id
  have ha : Tendsto a atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ (hc i)) ht
  have hab (i : ℕ) : 1 < a i ∧ a i < b i := by
    have hi := hn i
    exact ⟨lt_of_lt_of_le (by omega : 1 < n i) (Nat.le_mul_of_pos_left _ (hc i)),
      Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (hc i)⟩
  have hb := tendsto_atTop_mono (fun i => (hab i).2.le) ha
  have hx : Tendsto (fun i => (b i : ℝ) / a i) atTop (𝓝 1) := by
    have hi := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ht)
    have hl := hi.const_add 1
    rw [add_zero] at hl
    refine hl.congr (fun i => ?_)
    have np : 0 < n i := by have := hn i; omega
    have cp := hc i
    simp only [Function.comp_apply, a, b, Nat.cast_mul, Nat.cast_succ]
    field_simp
  have hy := rate_of_close ha hab hx he hl
  have hz := unbounded_of_rate hb (fun i => (hab i).1.trans (hab i).2) hy hr
  filter_upwards [ht.eventually (eventually_gt_atTop (K+1)),
    hz.eventually (eventually_gt_atTop (K:ℝ)), Metric.tendsto_nhds.mp hl ε hε,
    Metric.tendsto_nhds.mp hy ε hε] with i hi hlarge hleft hright
  refine ⟨hi, hc i, hm i, ⟨_, h.common_value (he i)⟩, he i, ?_,
    by rwa [← Real.dist_eq], by rwa [← Real.dist_eq]⟩
  have hb' : (0:ℝ) < b i := by exact_mod_cast (zero_lt_one.trans (hab i).1).trans (hab i).2
  rw [lt_div_iff₀ hb'] at hlarge
  rw [he i]
  exact_mod_cast hlarge

end ArithmeticDerivative.Collision
