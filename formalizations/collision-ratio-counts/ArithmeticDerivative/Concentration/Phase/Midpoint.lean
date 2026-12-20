module

public import ArithmeticDerivative.Concentration.Phase.Limit
public import ArithmeticDerivative.Concentration.Phase.Avoidance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Midpoint gaps of the limiting counts
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Phase

open Finset Real Filter Topology NumberTheory.Distribution

variable {a t h : ℝ}

def midpointGap (f : ℝ → ℝ) (t h : ℝ) := 2*f t - f (t-h) - f (t+h)

theorem clip_gap (z t h : ℝ) :
    0 ≤ midpointGap (fun x => clip x z) t h := by
  dsimp only [midpointGap,clip]
  rcases le_total t (exp z) with he|he
  · rw [min_eq_left he]
    linarith only [min_le_left (t-h) (exp z),min_le_left (t+h) (exp z)]
  rw [min_eq_right he]
  linarith only [min_le_right (t-h) (exp z),min_le_right (t+h) (exp z)]

theorem clip_gap_near (hh : 0 < h) (h₁ : h ≤ 1) (z : ℝ) :
    h - 2*|z| ≤ midpointGap (fun x => clip x z) 1 h := by
  dsimp only [midpointGap]
  rcases le_total z 0 with hz|hz
  · have he := exp_le_one_iff.mpr hz
    rw [abs_of_nonpos hz,clip,min_eq_right he,clip,clip]
    linarith only [min_le_left (1-h) (exp z),min_le_right (1+h) (exp z),add_one_le_exp z,hz]
  have he := one_le_exp_iff.mpr hz
  have hi := clip_shift (t := 1+h) (by linarith) hz 0
  rw [zero_add,show clip (1+h) 0 = 1 by
    rw [clip,exp_zero,min_eq_right (by linarith)]] at hi
  rw [abs_of_nonneg hz,show clip 1 z = 1 by rw [clip,min_eq_left he]]
  have hl : clip (1-h) z ≤ 1-h := min_le_left _ _
  linarith only [hi,hl,mul_le_mul_of_nonneg_right h₁ hz]

theorem model_gap (a t h : ℝ) (R : ℕ) :
    midpointGap (model a R) t h =
      (∑ r ∈ range (period R), midpointGap (fun x => clip x (residueScore a R r)) t h) /
        (2*period R) := by
  unfold midpointGap model average
  simp only [sum_sub_distrib,← mul_sum]
  ring

theorem gap_limit {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ s, 0 < s → Tendsto (fun i => f i s) atTop (𝓝 (g s)))
    (hh : 0 < h) (ht : h < t) :
    Tendsto (fun i => midpointGap (f i) t h) atTop (𝓝 (midpointGap g t h)) :=
  (((hf t (hh.trans ht)).const_mul 2).sub (hf _ (sub_pos.mpr ht))).sub
    (hf _ (add_pos (hh.trans ht) hh))

theorem profile_gap (ha : topRate < a) (hh : 0 < h) (ht : h < t) :
    0 ≤ midpointGap (profile a) t h := by
  apply ge_of_tendsto (gap_limit (f := model a) (fun _ hs => model_limit ha hs) hh ht)
  filter_upwards with R
  rw [model_gap]
  exact div_nonneg (sum_nonneg fun _ _ => clip_gap ..) (by positivity)

private theorem pair_gap (ha : topRate < a) (hh : 0 < h) (ht : h < t) (j : ℕ) :
    0 ≤ midpointGap (fun x => pair a x j) t h := by
  have hb := pow_pos (base_pos a) (j+1)
  have hd := pow_pos (step_pos a) (j+1)
  have h₁ := profile_gap ha (mul_pos hh hb) (mul_lt_mul_of_pos_right ht hb)
  have h₂ := profile_gap ha (div_pos hh hb) (div_lt_div_of_pos_right ht hb)
  rw [midpointGap,← sub_mul,← add_mul] at h₁
  rw [midpointGap,← sub_div,← add_div] at h₂
  have hi := div_nonneg h₁ hd.le
  rw [sub_div,sub_div,mul_div_assoc] at hi
  dsimp only [midpointGap,pair]
  linarith only [hi,mul_nonneg hd.le h₂]

/-- Every other valuation contributes a nonnegative midpoint gap.
In particular, the central gap cannot be cancelled in the sum. -/
theorem counting_gap (ha : topRate < a) (hh : 0 < h) (ht : h < t) :
    midpointGap (profile a) t h ≤ midpointGap (countingProfile a) t h := by
  have hi := gap_limit (g := countingProfile a) (f := fun l s => window a s l)
    (fun _ hs => window_limit ha hs) hh ht
  apply ge_of_tendsto hi
  filter_upwards with l
  have hu := sum_nonneg (s := range l) (fun j _ => pair_gap ha hh ht j)
  unfold midpointGap at hu ⊢
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum] at hu
  unfold window
  linarith only [hu]

def cost (a : ℝ) := 2 * log 4 * gamma a

theorem cost_pos (ha : topRate < a) : 0 < cost a :=
  mul_pos (mul_pos (by norm_num) log_four_pos) (zero_lt_one.trans (gamma_gt ha))

private theorem residue_gap (ha : topRate < a) (hh : 0 < h) (h₁ : h ≤ 1)
    {Y : ℕ} (hy : 2 < Y) (R r : ℕ) :
    h * bit (avoidsPair (small Y) r) - cost a * (largePart Y R r + largePart Y R (r+1)) ≤
      midpointGap (fun x => clip x (residueScore a R r)) 1 h := by
  have hx := largePart_nonneg Y R r
  have hv := largePart_nonneg Y R (r+1)
  by_cases hs : avoidsPair (small Y) r
  · rw [bit_yes hs,mul_one]
    refine le_trans ?_ (clip_gap_near hh h₁ (residueScore a R r))
    apply sub_le_sub (le_refl _)
    rw [residueScore,largePart_eq hy R (n := r) (fun q hq => (hs q hq).1),
      largePart_eq hy R (n := r+1) (fun q hq => (hs q hq).2)]
    have hg := gamma_gt ha
    have hp := log_four_pos
    have hm := mul_nonneg hp.le (mul_nonneg (sub_pos.mpr hg).le hv)
    have hn := mul_nonneg hp.le (mul_nonneg (zero_lt_one.trans hg).le hx)
    have hu := mul_nonneg hp.le hv
    unfold cost score
    rcases le_total 0 (log 4 * (gamma a * largePart Y R r -
      (gamma a - 1) * largePart Y R (r+1))) with h|h
    · rw [abs_of_nonneg h]
      linarith only [hm,hu]
    rw [abs_of_nonpos h]
    linarith only [hn,hu]
  rw [bit_no hs,mul_zero]
  exact le_trans (sub_nonpos.mpr (mul_nonneg (cost_pos ha).le (add_nonneg hx hv))) (clip_gap ..)

theorem gap_lower (ha : topRate < a) (hh : 0 < h) (h₁ : h < 1)
    {Y : ℕ} (hy : 2 < Y) :
    h * fraction Y / 2 - 2 * cost a / Y ≤ midpointGap (countingProfile a) 1 h := by
  apply le_trans _ (counting_gap ha hh h₁)
  apply ge_of_tendsto (gap_limit (f := model a) (fun _ hs => model_limit ha hs) hh h₁)
  filter_upwards [eventually_ge_atTop Y] with R hR
  have hp := period_pos R
  have hy' : 0 < (Y:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hy
  have hm := sum_le_sum (s := range (period R)) fun r _ => residue_gap ha hh h₁.le hy R r
  rw [sum_sub_distrib,← mul_sum,← mul_sum,fraction_exact hR,sum_add_distrib] at hm
  have hl := largePart_mean hy hR 0
  simp only [Nat.add_zero] at hl
  have hu := mul_le_mul_of_nonneg_left (add_le_add hl (largePart_mean hy hR 1)) (cost_pos ha).le
  rw [model_gap,le_div_iff₀ (by positivity)]
  apply le_trans _ hm
  refine le_trans ?_ (sub_le_sub (le_refl _) hu)
  exact le_of_eq (by ring)

end ArithmeticDerivative.Collision.Ordinary.Phase
