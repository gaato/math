module

public import ArithmeticDerivative.Concentration.CollisionFrequency
public import ArithmeticDerivative.Conjectures.CollisionIndices.Precision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sharp scale of the accuracy at a fixed input ratio

If log n / (ε(n) n) tends to ρ, the full interval is accessible with
tolerance ε(n) above a normalized drop of ρ/(log 4)². Below that cut,
only a set of density zero can attain even the top endpoint.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open NumberTheory.Distribution NumberTheory.ResiduePatterns
open Concentration Filter Real Topology

variable {ε : ℕ → ℝ} {ρ x : ℝ} {m K : ℕ}

private theorem tolerance_top (he : ∀ᶠ n in atTop, 0 < ε n)
    (hr : Tendsto (fun n : ℕ => log n / (ε n * n)) atTop (𝓝 ρ)) :
    Tendsto (fun n : ℕ => ε n * n) atTop atTop := by
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let C := |ρ| + 1
  have hC : 0 < C := by unfold C; positivity
  refine tendsto_atTop_mono' _ ?_ (hl.atTop_div_const hC)
  filter_upwards [hr.eventually (gt_mem_nhds (show ρ < C from
    (le_abs_self ρ).trans_lt (lt_add_one _))),he,eventually_gt_atTop 0] with n h hn hn'
  rw [div_lt_iff₀ (by positivity)] at h
  rw [div_le_iff₀ hC,mul_comm]
  exact h.le

theorem slope_eq {n : ℕ} (hn : 0 < n) : Collision.slope rule n = (L n:ℝ) := by
  rw [Collision.slope,rule,Int.cast_natCast,D_real,mul_div_cancel_left₀ _ (by positivity)]

/-- Bounded initial slopes cannot meet the top endpoint below the cut.
The logarithmic derivative has a limiting law, so its tails cost arbitrarily
little density. -/
theorem missed_below (he : ∀ᶠ n in atTop, 0 < ε n)
    (hr : Tendsto (fun n : ℕ => log n / (ε n * n)) atTop (𝓝 ρ)) (hx : x < topRate^2 * ρ) :
    Density (fun n : ℕ => Covers m K (ε n) n ∧ decline n ≤ x*n) 0 := by
  apply density_zero_of_upper
  intro η hη
  have ht := slope_law.right
  obtain ⟨R,hR⟩ := (ht.eventually (lt_mem_nhds (by linarith : 1-η < 1))).exists
  refine ⟨_,_,(slope_law.half_line R).complement, by linarith, ?_⟩
  have hlim := ((hr.const_mul (topRate^2)).sub
    ((tendsto_const_nhds (x := topRate * R)).div_atTop (tolerance_top he hr))).sub
      (log_over_index.const_mul topRate)
  rw [sub_zero,mul_zero,sub_zero] at hlim
  filter_upwards [hlim.eventually (lt_mem_nhds hx),he,eventually_gt_atTop 0]
    with n ha hn hn' h hs
  have hp := h.1.precision
  rw [slope_eq hn'] at hp
  have hh := mul_le_mul_of_nonneg_left hs topRate_pos.le
  have hl := mul_le_mul_of_nonneg_left h.2 hn.le
  field_simp at ha
  linarith only [ha,hp,hh,hl]

private theorem margin (he : ∀ᶠ n in atTop, 0 < ε n)
    (hr : Tendsto (fun n : ℕ => log n / (ε n * n)) atTop (𝓝 ρ))
    (hx : topRate^2 * ρ < x) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, topRate^2 * (log ↑(n+1) + B) < ε n * (x*n) := by
  have ht := (hr.add ((tendsto_const_nhds (x := log 2+B)).div_atTop
    (tolerance_top he hr))).const_mul (topRate^2)
  rw [add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hx), he,eventually_gt_atTop 0] with n h he' hn
  rw [← add_div,← mul_div_assoc,div_lt_iff₀ (by positivity)] at h
  linarith only [h,mul_le_mul_of_nonneg_left (log_successor_le hn) (sq_nonneg topRate)]

/-- Above the cut, a log budget of (d + O(log n)) / min(ε,topRate)
suffices, uniformly in the size of the drop d. -/
theorem covered_above (hm : 0 < m) (K : ℕ) (he : ∀ᶠ n in atTop, 0 < ε n)
    (hr : Tendsto (fun n : ℕ => log n / (ε n * n)) atTop (𝓝 ρ))
    (hx : topRate^2 * ρ < x) :
    ∃ A : ℝ, ∀ᶠ n : ℕ in atTop, x*n ≤ decline n →
      CoversWithin m K (ε n) ((decline n + topRate * (log n + A)) / min (ε n) topRate) n := by
  have hr₀ : 0 ≤ ρ := by
    apply ge_of_tendsto hr
    filter_upwards [he,eventually_gt_atTop 0] with n hn hn'
    exact div_nonneg (log_nonneg (by exact_mod_cast hn')) (by positivity)
  have hx₀ := lt_of_le_of_lt (mul_nonneg (sq_nonneg _) hr₀) hx
  obtain ⟨C,hC,hbudget⟩ := near_optimal hm
  refine ⟨C,?_⟩
  have ht := topRate_pos
  have hi : Tendsto (fun n : ℕ => x*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hx₀
  filter_upwards [eventually_gt_atTop (K+1), he, hi.eventually (eventually_gt_atTop (required m:ℝ)),
    hi.eventually (eventually_gt_atTop (K:ℝ)),margin he hr hx (log (stableMod m)),
    sufficient hm,hbudget] with n hn hen hd hk hprec hs hb hu
  have h := hs hn hen (hd.trans_le hu) (hk.trans_le hu)
    (hprec.trans_le (mul_le_mul_of_nonneg_left hu hen.le))
  apply (hb K (ε n) h).mono
  let e := min (ε n) topRate
  have he₀ : 0 < e := lt_min hen ht
  have he₁ : e ≤ topRate := min_le_right _ _
  have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  have hf : logFloor n (ε n) * e ≤ decline n + topRate * log n := by
    rw [logFloor,max_mul_of_nonneg _ _ he₀.le]
    apply max_le
    · have h₁ := mul_le_mul_of_nonneg_left he₁ (mul_nonneg h.nonneg log_four_pos.le)
      linarith only [h₁,mul_nonneg ht.le hl,congrArg (fun z => z * decline n) topRate_log]
    rw [sub_mul]
    have h₂ := mul_le_mul_of_nonneg_left (show e ≤ ε n from min_le_left _ _)
      (div_nonneg (add_nonneg h.nonneg (slope_nonneg n)) hen.le)
    rw [div_mul_cancel₀ _ hen.ne'] at h₂
    linarith only [h₂,slope_le_log (show 0 < n by omega),mul_nonneg hl he₀.le]
  rw [le_div_iff₀ he₀]
  change (logFloor n (ε n) + C)*e ≤ _
  linarith only [hf,mul_le_mul_of_nonneg_left he₁ hC]

/-- Limiting frequency for any positive error schedule with a finite limit
of log n / (ε(n) n). In particular the critical scale is log n / n. -/
theorem precision_density (hm : 0 < m) (K : ℕ) (he : ∀ᶠ n in atTop, 0 < ε n)
    (hr : Tendsto (fun n : ℕ => log n / (ε n * n)) atTop (𝓝 ρ)) :
    Density (fun n => Covers m K (ε n) n) (cdf (gapSlope 1) (-(topRate^2 * ρ))) := by
  refine density_at_cut _ (fun y hy => ?_) fun _ h => missed_below he hr h
  obtain ⟨_,h⟩ := covered_above hm K he hr hy
  exact h.mono fun _ hn hd => (hn hd).covers

theorem critical_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => log n / (a * log n / n * n)) atTop (𝓝 (1/a)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hl := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  field_simp

theorem critical_positive {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 0 < a * log n / n := by
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hl := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  positivity

/-- At each positive multiple of log(n)/n the answer is strictly between
zero and one half, independently of the modulus and common-value bound. -/
theorem critical_density (hm : 0 < m) (K : ℕ) {a : ℝ} (ha : 0 < a) :
    let v := cdf (gapSlope 1) (-(topRate^2/a))
    Density (fun n => Covers m K (a * log n / n) n) v ∧ 0 < v ∧ v < 1/2 := by
  have hd := precision_density hm K (critical_positive ha) (critical_limit ha)
  rw [← div_eq_mul_one_div] at hd
  have hs := gap_support one_pos
  have ht := topRate_pos
  let u := -(topRate^2/a)
  have hl : 0 < cdf (gapSlope 1) u :=
    lt_of_le_of_lt (decline_density (-(u-1))).bounds.1
      (hs (by unfold u; linarith))
  exact ⟨hd,hl,(hs (show u < 0 from neg_lt_zero.mpr (by positivity))).trans_eq (median one_pos)⟩

/-- Tolerances of order o(log n / n) succeed only at a density-zero set
of ratios, even with no upper budget on the log gap. -/
theorem finer_density (hm : 0 < m) (K : ℕ)
    (hf : Tendsto (fun n : ℕ => ε n * n / log n) atTop (𝓝 0)) :
    Density (fun n => Covers m K (ε n) n) 0 := by
  apply density_zero_of_upper
  intro η hη
  obtain ⟨y,hy,hd⟩ := ((eventually_lt_atBot (0:ℝ)).and
    ((differences one_pos).left.eventually (gt_mem_nhds hη))).exists
  have hp := topRate_pos
  let a := topRate^2 / (-y)
  have ha : 0 < a := div_pos (by positivity) (neg_pos.mpr hy)
  have hv : -(topRate^2/a) = y := by
    have := hy.ne
    unfold a
    field_simp
  refine ⟨_,_,(critical_density hm K ha).1,by rwa [hv],?_⟩
  filter_upwards [eventually_gt_atTop 1, hf.eventually (gt_mem_nhds ha)] with n hn hl h
  apply h.mono
  rw [div_lt_iff₀ (log_pos (by exact_mod_cast hn))] at hl
  exact (le_div_iff₀ (by positivity)).mpr hl.le

end ArithmeticDerivative.Collision.Ordinary
