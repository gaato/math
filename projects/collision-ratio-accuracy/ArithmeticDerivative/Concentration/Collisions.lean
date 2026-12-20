module

public import ArithmeticDerivative.Concentration.CollisionThreshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous limits on accuracy and the gap size

We count ratios 1 + 1/n. Precision imposes a lower cutoff on
(D(n) - D(n+1))/n. A budget on log c imposes an upper cutoff.
The density is the mass of the intervening interval, zero if empty.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary

open NumberTheory.Distribution NumberTheory.ResiduePatterns
open Concentration Filter Real Topology

variable {m n K : ℕ} {ρ z : ℝ} {ε b : ℕ → ℝ}

/-- Probability mass of the drop interval [x,y), also when it is empty. -/
def mass (x y : ℝ) :=
  max (cdf (gapSlope 1) (-x) - cdf (gapSlope 1) (-y)) 0

theorem mass_pos {x y : ℝ} : 0 < mass x y ↔ x < y := by
  simp [mass,lt_max_iff,sub_pos,(gap_support one_pos).lt_iff_lt]

theorem band_density (x y : ℝ) :
    Density (fun n : ℕ => x*n ≤ decline n ∧ decline n < y*n) (mass x y) := by
  unfold mass
  rcases le_total x y with he|he
  · rw [max_eq_left (sub_nonneg.mpr ((gap_support one_pos).monotone (neg_le_neg he)))]
    apply density_sub (decline_density x) (decline_density y)
    intro n
    rcases le_or_gt (y*n) (decline n) with h|h
    · simp [h,h.not_gt,(mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)).trans h]
    simp [h,h.not_ge]
  rw [max_eq_right (sub_nonpos.mpr ((gap_support one_pos).monotone (neg_le_neg he)))]
  exact empty_density.congr fun n => ⟨False.elim,fun h =>
    h.2.not_ge ((mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)).trans h.1)⟩

private theorem covered_between (hm : 0 < m) (K : ℕ) (he : ∀ᶠ n in atTop, 0 < ε n)
    (hr : Tendsto (fun n : ℕ => log n / (ε n * n)) atTop (𝓝 ρ))
    (hb : Tendsto (fun n : ℕ => min (ε n) topRate * b n / n) atTop (𝓝 z))
    {x y : ℝ} (hx : topRate^2 * ρ < x) (hy : y < z) :
    ∀ᶠ n : ℕ in atTop, x*n ≤ decline n ∧ decline n < y*n → CoversWithin m K (ε n) (b n) n := by
  obtain ⟨A,h⟩ := covered_above hm K he hr hx
  obtain ⟨t,hyt,htz⟩ := exists_between hy
  filter_upwards [h, he, hb.eventually (lt_mem_nhds htz), eventually_gt_atTop 0,
    eventually_sublinear topRate (topRate*A) (sub_pos.mpr hyt)]
    with n hn hε h₁ hn' h₂ hd
  apply (hn hd.1).mono
  rw [div_le_iff₀ (lt_min hε topRate_pos)]
  rw [lt_div_iff₀ (by positivity)] at h₁
  linarith only [h₁,h₂,hd.2]

private theorem missed_above (he : ∀ᶠ n in atTop, 0 < ε n)
    (hb : Tendsto (fun n : ℕ => min (ε n) topRate * b n / n) atTop (𝓝 z))
    {y : ℝ} (hy : z < y) :
    ∀ᶠ n : ℕ in atTop, CoversWithin m K (ε n) (b n) n → decline n < y*n := by
  have ht := hb.add (log_over_index.const_mul topRate)
  rw [mul_zero,add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hy), he, eventually_gt_atTop 0]
    with n h hε hn hc
  have hd := hc.cost hε
  rw [← mul_div_assoc,← add_div,div_lt_iff₀ (by positivity)] at h
  have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  rcases le_total (ε n) topRate with hs|hs
  · rw [min_eq_left hs] at h
    linarith only [hd.2,h,mul_le_mul_of_nonneg_right hs hl]
  rw [min_eq_right hs] at h
  linarith only [hd.1,h,mul_nonneg topRate_pos.le hl]

/-- The two cutoffs are sharp jointly. No monotonicity of either schedule
is assumed. The modulus and the lower bound on the common value are fixed. -/
theorem joint_density (hm : 0 < m) (K : ℕ) (he : ∀ᶠ n in atTop, 0 < ε n)
    (hr : Tendsto (fun n : ℕ => log n / (ε n * n)) atTop (𝓝 ρ))
    (hb : Tendsto (fun n : ℕ => min (ε n) topRate * b n / n) atTop (𝓝 z)) :
    Density (fun n => CoversWithin m K (ε n) (b n) n) (mass (topRate^2 * ρ) z) := by
  let x := topRate^2 * ρ
  let f (δ : ℝ) := mass (x+δ) (z-δ)
  have hc : Continuous f := by
    have h : Continuous (cdf (gapSlope 1)) := (differences one_pos).continuous.continuous
    exact ((h.comp (continuous_const.add continuous_id').neg).sub
      (h.comp (continuous_const.sub continuous_id').neg)).max continuous_const
  have h₀ : f 0 = mass (topRate^2 * ρ) z := by simp [f,x]
  rw [← h₀]
  apply density_squeeze (fun δ n => (x+δ)*n ≤ decline n ∧ decline n < (z-δ)*n)
    f (fun _ => band_density ..) hc
  · intro δ hδ
    exact covered_between hm K he hr hb (by unfold x; linarith) (by linarith)
  intro δ hδ
  refine (missed_below (m := m) (K := K) he hr (x := x+δ)
    (by unfold x; linarith)).subzero ?_
  filter_upwards [missed_above (m := m) (K := K) he hb (y := z-δ) (by linarith)] with n hn h
  exact ⟨h.1.covers, le_of_not_gt (fun hv => h.2 ⟨hv.le,hn h.1⟩)⟩

/-- With fixed accuracy and log c ≤ Bn, accuracy below the largest rate
reduces the upper drop cutoff by the exact factor ε / topRate. -/
theorem fixed_budget_density (hm : 0 < m) (K : ℕ) {e B : ℝ} (he : 0 < e) (hB : 0 < B) :
    Density (fun n => CoversWithin m K e (B*n) n)
      (1/2 - cdf (gapSlope 1) (-(min e topRate * B))) := by
  have hr : Tendsto (fun n : ℕ => log n / (e*n)) atTop (𝓝 0) := by
    simpa only [mul_comm e, div_mul_eq_div_div, zero_div] using log_over_index.div_const e
  have hb : Tendsto (fun n : ℕ => min e topRate * (B*n) / n) atTop (𝓝 (min e topRate * B)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← mul_assoc,mul_div_cancel_right₀ _ (by positivity)]
  have hd := joint_density (ε := fun _ => e) (b := fun n => B*n) hm K (.of_forall fun _ => he) hr hb
  have hp := mul_pos (lt_min he topRate_pos) hB
  rw [mul_zero,mass,max_eq_left (sub_nonneg.mpr
    ((gap_support one_pos).monotone (neg_le_neg hp.le))),neg_zero,median one_pos] at hd
  exact hd

/-- At accuracy a log n / n the critical log budget is B n² / log n.
Equality at the transition still gives density zero. -/
theorem critical_budget (hm : 0 < m) (K : ℕ) {a : ℝ} (ha : 0 < a) (B : ℝ) :
    Density (fun n => CoversWithin m K (a * log n / n) (B * (n:ℝ)^2 / log n) n)
      (mass (topRate^2/a) (a*B)) := by
  have he := log_over_index.const_mul a
  rw [mul_zero] at he
  rw [div_eq_mul_one_div (topRate^2)]
  refine joint_density hm K (critical_positive ha) (critical_limit ha) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 1,he.eventually (gt_mem_nhds topRate_pos)] with n hn h
  have hl := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  rw [← mul_div_assoc] at h
  rw [min_eq_left h.le]
  field_simp

theorem critical_mass_pos {a B : ℝ} (ha : 0 < a) :
    0 < mass (topRate^2/a) (a*B) ↔ topRate^2 < a^2*B := by
  rw [mass_pos,div_lt_iff₀ ha]
  constructor <;> intro h <;> linarith

end ArithmeticDerivative.Collision.Ordinary
