module

public import ArithmeticDerivative.Concentration.Phase.Tails
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The limiting counting function and its discrete scaling law
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Phase

open Finset Real Filter Topology NumberTheory.Distribution

variable {m K : ℕ} {a t ε : ℝ}

/-- The sum over all integer offsets from the central valuation, defined
using symmetric finite windows. -/
def countingProfile (a t : ℝ) := limUnder atTop (window a t)

theorem whole_window (hm : 0 < m) (K : ℕ) (ha : topRate < a) (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ k : ℕ in atTop, |whole m K a k t - window a t l| < ε := by
  have hd : 0 < ε/3 := by positivity
  have hp := (tendsto_const_nhds (x := t)).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num))
  filter_upwards [low_bound m K ha ht hd,hp.eventually (gt_mem_nhds hd)] with l hl hp'
  filter_upwards [eventually_ge_atTop l,
    Metric.tendsto_nhds.mp (band_limit hm K ha ht l) _ hd] with k hk hb
  have hs := scale_pos m a k
  let X := limitX m a k t
  let f := indicator m K a
  have heq : whole m K a k t = band m K a k t l +
      low f X (k-l) / scale m a k + high f X (k+l+1) / scale m a k := by
    change total f X / _ = (high f X (k-l) - high f X (k+l+1)) / _ + _ + _
    rw [← split f X (k-l)]
    ring
  have hp₁ : high f X (k+l+1) / scale m a k < ε/3 := by
    rw [Nat.add_assoc]
    apply lt_of_le_of_lt (high_bound m K k (l+1) a ht)
    exact (div_le_div_of_nonneg_left ht.le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ l))).trans_lt hp'
  have hp₂ : low f X (k-l) / scale m a k < ε/3 := hl k hk
  have hn₁ : 0 ≤ high f X (k+l+1) / scale m a k :=
    div_nonneg (sum_nonneg (fun n _ => bit_nonneg (success m K a n))) hs.le
  have hn₂ : 0 ≤ low f X (k-l) / scale m a k :=
    div_nonneg (sum_nonneg (fun n _ => bit_nonneg (success m K a n))) hs.le
  rw [Real.dist_eq,abs_lt] at hb
  rw [abs_lt]
  constructor <;> linarith only [he,hb,hp₁,hp₂,hn₁,hn₂,heq]

/-- Along every geometric progression, the counting function divided
by the odd cofactor scale converges, independently of m and K. -/
theorem whole_limit (hm : 0 < m) (K : ℕ) (ha : topRate < a) (ht : 0 < t) :
    Tendsto (fun k => whole m K a k t) atTop (𝓝 (countingProfile a t)) :=
  (joint_limit (fun _ he => whole_window hm K ha ht he)).1

theorem window_limit (ha : topRate < a) (ht : 0 < t) :
    Tendsto (window a t) atTop (𝓝 (countingProfile a t)) :=
  (joint_limit (fun _ he => whole_window one_pos 0 ha ht he)).2

theorem scaling (ha : topRate < a) (ht : 0 < t) :
    countingProfile a (base a * t) = step a * countingProfile a t := by
  have hi := (whole_limit one_pos 0 ha ht).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique (whole_limit one_pos 0 ha (mul_pos (base_pos a) ht))
    ((hi.const_mul (step a)).congr ?_)
  intro k
  have he : limitX 1 a k (base a * t) = limitX 1 a (k+1) t := by
    rw [limitX,limitX,size_add,pow_one]
    congr 1
    ring
  have hp := step_pos a
  simp only [Function.comp_apply,whole,he,scale_succ]
  field_simp

/-- The multiplicatively periodic factor in the leading term. -/
def wave (a t : ℝ) := countingProfile a t / t ^ beta a

def ratio (m K : ℕ) (a : ℝ) (X : ℕ) :=
  inverseCount m K a X / (X:ℝ)^beta a

theorem wave_period (ha : topRate < a) (ht : 0 < t) :
    wave a (base a * t) = wave a t := by
  have hp := step_pos a
  rw [wave,wave,scaling ha ht,mul_rpow (base_pos a).le ht.le,base_beta ha]
  field_simp

theorem size_top (m : ℕ) (ha : topRate < a) :
    Tendsto (size m a) atTop atTop := by
  simp_rw [show size m a = fun k => unitScale m * base a ^ k from funext (size_eq m a)]
  exact (tendsto_pow_atTop_atTop_of_one_lt (base_gt ha)).const_mul_atTop (unit_pos m)

theorem limitX_top (m : ℕ) (ha : topRate < a) (ht : 0 < t) :
    Tendsto (fun k => limitX m a k t) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((size_top m ha).const_mul_atTop ht)

theorem ratio_limit (hm : 0 < m) (K : ℕ) (ha : topRate < a) (ht : 0 < t) :
    Tendsto (fun k => ratio m K a (limitX m a k t)) atTop
      (𝓝 (unitScale m ^ (topRate/a) * wave a t)) := by
  have hi := (tendsto_nat_floor_div_atTop (R := ℝ)).comp ((size_top m ha).const_mul_atTop ht)
  have hu := (hi.mul_const t).rpow_const (p := beta a) (Or.inr (beta_pos ha).le)
  rw [one_mul] at hu
  have hv := ((whole_limit hm K ha ht).const_mul (unitScale m ^ (topRate/a))).div hu
    (rpow_pos_of_pos ht _).ne'
  rw [wave,← mul_div_assoc]
  apply hv.congr
  intro k
  have hp := size_pos m a k
  have hd := unit_pos m
  have he : (↑(limitX m a k t):ℝ) / (t * size m a k) * t =
      (limitX m a k t:ℝ) / size m a k := by field_simp
  change _ * (_ / scale m a k) / ((↑(limitX m a k t):ℝ) / (t * size m a k) * t) ^ beta a = _
  rw [he,div_rpow (by positivity) hp.le,← size_beta m ha k,ratio]
  field_simp

theorem wave_pos (ha : topRate < a) (ht : 0 < t) : 0 < wave a t := by
  obtain ⟨c,hc,h⟩ := inverse_lower one_pos 0 ha
  have hX := limitX_top 1 ha ht
  have h₀ : c ≤ unitScale 1 ^ (topRate/a) * wave a t := by
    apply ge_of_tendsto (ratio_limit one_pos 0 ha ht)
    filter_upwards [hX.eventually h,hX.eventually (eventually_gt_atTop 0)] with k hk hx
    exact (le_div_iff₀ (rpow_pos_of_pos (by positivity) _)).mpr hk
  exact pos_of_mul_pos_right (hc.trans_le h₀) (rpow_pos_of_pos (unit_pos 1) _).le

end ArithmeticDerivative.Collision.Ordinary.Phase
