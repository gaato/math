module

public import ArithmeticDerivative.Conjectures.CollisionIndices.Minimum
public import ArithmeticDerivative.Concentration.Differences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# How frequently does an input ratio allow a collision?

We count reduced indices n, not the (potentially enormous) scaled inputs.
For the ordinary derivative the entire rate interval can be approximated
at the same density as a single unrestricted collision.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open NumberTheory.Distribution NumberTheory.ResiduePatterns
open Concentration Filter Real Topology

variable {n m K : ℕ} {x ε : ℝ}

theorem decline_density (x : ℝ) :
    Density (fun n : ℕ => x*n ≤ decline n) (cdf (gapSlope 1) (-x)) := by
  refine (difference_le one_pos (-x) 0).congr fun n => ?_
  unfold decline
  constructor <;> intro h <;> linarith

/-- Indices at which some positive scaling gives equality. -/
theorem scalable_density :
    Density (fun n => ∃ c : ℕ, 0 < c ∧ D (c*n) = D (c*(n+1))) (1/2) := by
  have ht := decline_density 0
  rw [neg_zero, median one_pos] at ht
  exact ht.congr fun n => by rw [zero_mul,decline_nonneg,scalable_iff]

/-- With log gap at most Bn the exact cutoff on the drop is Bn / log 4. -/
theorem within_budget_iff {B : ℝ} (n : ℕ) :
    (∃ c : ℕ, 0 < c ∧ D (c*n) = D (c*(n+1)) ∧ log c ≤ B*n) ↔
      0 ≤ decline n ∧ decline n ≤ topRate * B * n := by
  constructor
  · rintro ⟨c,hc,he,hb⟩
    refine ⟨decline_nonneg.mpr (drop_nonneg hc he), ?_⟩
    rw [decline, ← (scaled_iff hc).mp he, mul_assoc]
    exact (slope_le_log hc).trans (mul_le_mul_of_nonneg_left hb topRate_pos.le)
  · rintro ⟨h,hb⟩
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (decline_nonneg.mp h)
    refine ⟨4^t, by positivity, scaled_of_drop ht, ?_⟩
    rw [decline,ht,Nat.cast_add,add_sub_cancel_left,mul_assoc] at hb
    apply (mul_le_mul_iff_right₀ topRate_pos).mp
    rwa [log_four_pow,mul_left_comm,topRate_log,mul_one]

theorem budget_density {B : ℝ} (hB : 0 < B) :
    Density (fun n => ∃ c : ℕ, 0 < c ∧ D (c*n) = D (c*(n+1)) ∧ log c ≤ B*n)
      (1/2 - cdf (gapSlope 1) (-(topRate * B))) := by
  have ht := (difference_interval one_pos (neg_lt_zero.mpr (mul_pos topRate_pos hB)) 0).2
  rw [median one_pos] at ht
  apply ht.change
  refine (relation one_pos one_pos (u := -1) (by decide) 1 (-(topRate * B)) 0).subzero ?_
  filter_upwards with n hn
  simp only [one_mul,Int.cast_neg,Int.cast_one,neg_mul,add_zero]
  rw [within_budget_iff,decline] at hn
  by_contra h
  apply hn
  constructor
  · intro h₁; constructor <;> linarith
  rintro ⟨h₁,h₂⟩
  refine ⟨lt_of_le_of_ne (by linarith) ?_, by linarith⟩
  intro e
  apply h
  linarith

/-- Approximate a predicate from both sides by events of known density.
The outer bound may miss a set of density zero for each fixed parameter. -/
theorem density_squeeze {P : ℕ → Prop} (A : ℝ → ℕ → Prop) (f : ℝ → ℝ)
    (h : ∀ δ, Density (A δ) (f δ)) (hc : Continuous f)
    (lo : ∀ δ > 0, ∀ᶠ n in atTop, A δ n → P n)
    (hi : ∀ δ < 0, Density (fun n => P n ∧ ¬ A δ n) 0) :
    Density P (f 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) _
      (sub_pos.mpr ha)
    have hh := hd (x := δ/2) (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq,abs_lt] at hh
    exact (h _).lower (lo _ (half_pos hδ)) (by linarith)
  intro a ha
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) _
    (sub_pos.mpr ha)
  let t := -δ/2
  have ht : t < 0 := by unfold t; linarith
  have hh := hd (x := t) (by rw [Real.dist_eq,abs_lt]; unfold t; constructor <;> linarith)
  rw [Real.dist_eq,abs_lt] at hh
  have hu : Density (fun n => A t n ∨ P n) (f t) := by
    apply (h t).change
    exact (hi t ht).subzero (.of_forall fun n hn => by
      refine ⟨Classical.byContradiction fun hp => hn (or_iff_left hp).symm, fun he => ?_⟩
      exact hn (iff_of_true he (Or.inl he)))
  exact (show Tendsto _ _ _ from hu).eventually (gt_mem_nhds (by linarith : f t < a))
    |>.mono fun N hN => lt_of_le_of_lt (freq_mono (fun _ => Or.inr) N) hN

/-- Predicates lying between thresholds at x ± η have the threshold density. -/
theorem density_at_cut {P : ℕ → Prop} (x : ℝ)
    (lo : ∀ y > x, ∀ᶠ n : ℕ in atTop, y*n ≤ decline n → P n)
    (hi : ∀ y < x, Density (fun n : ℕ => P n ∧ decline n ≤ y*n) 0) :
    Density P (cdf (gapSlope 1) (-x)) := by
  have h := density_squeeze (P := P) (fun δ n => (x+δ)*n ≤ decline n)
    (fun δ => cdf (gapSlope 1) (-(x+δ))) (fun _ => decline_density _)
    ((differences one_pos).continuous.continuous.comp
      (continuous_const.add continuous_id').neg) (fun δ h => lo _ (by linarith))
    (fun δ h => (hi (x+δ) (by linarith)).subzero
      (.of_forall fun _ he => ⟨he.1,(lt_of_not_ge he.2).le⟩))
  simpa only [add_zero] using h

theorem eventually_sublinear (A B : ℝ) (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, A * log n + B < x*n := by
  have ht := (log_over_index.const_mul A).add
    ((tendsto_const_nhds (x := B)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [mul_zero,zero_add] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hx), eventually_gt_atTop 0] with n h hn
  rwa [← mul_div_assoc, ← add_div, div_lt_iff₀ (by positivity)] at h

/-- Every fixed linear fall eventually passes the quality test. -/
theorem eventually_good (T : ℕ) (hx : 0 < x) :
    ∀ᶠ n : ℕ in atTop, x*n ≤ decline n → GoodDrop rule n T := by
  filter_upwards [eventually_gt_atTop T, eventually_sublinear 0 T hx,
    eventually_sublinear (T * topRate) 0 hx, eventually_sublinear T (T * log 2) hx]
    with n hn h₁ h₂ h₃ hd
  have hn' : 0 < n := by omega
  have hdel : (T:ℝ) < decline n := by linarith only [h₁,hd]
  have hs := mul_le_mul_of_nonneg_left (slope_le_log hn') (Nat.cast_nonneg (α := ℝ) T)
  have hs' : (T:ℝ) * slope rule n < decline n := by linarith only [hs,h₂,hd]
  have hl := mul_le_mul_of_nonneg_left (log_successor_le hn') (Nat.cast_nonneg (α := ℝ) T)
  have hlog : (T:ℝ) * log ↑(n+1) < decline n := by linarith only [hl,h₃,hd]
  rw [slope,← mul_div_assoc,div_lt_iff₀ (by positivity), mul_comm (decline n)] at hs'
  rw [decline_eq] at hs' hdel hlog
  have hlarge : (T:ℤ) < dropAt rule n := by exact_mod_cast hdel
  refine ⟨hn,?_,hlarge,?_,hlog⟩
  · unfold dropAt rule at hlarge
    unfold rule
    omega
  exact_mod_cast hs'

/-- Even after fixing the modulus, common-value lower bound and accuracy,
the set of reduced indices has the same density as unrestricted collisions. -/
theorem covers_density (hm : 0 < m) (K : ℕ) (he : 0 < ε) :
    Density (Covers m K ε) (1/2) := by
  rw [← median one_pos, ← neg_zero (G := ℝ)]
  apply density_at_cut
  · intro y hy
    obtain ⟨T,hT⟩ := ordinary_rule.compact_same_drop (p := 2) (by decide)
      (by rw [D_prime Nat.prime_two]; decide) hm K he isCompact_Icc
      spectrum_eq.symm.subset (fun _ h => h.1)
    filter_upwards [eventually_good T hy] with n hn h r hr
    obtain ⟨c,hc⟩ := hT n (hn h) r hr
    exact ⟨c,(hc n (hn h) rfl).1⟩
  intro y hy
  apply empty_density.subzero
  filter_upwards [eventually_gt_atTop 0] with n hn h
  exact (mul_neg_of_neg_of_pos hy (by positivity : (0:ℝ) < n)).not_ge
    (h.1.nonneg.trans h.2)

end ArithmeticDerivative.Collision.Ordinary
