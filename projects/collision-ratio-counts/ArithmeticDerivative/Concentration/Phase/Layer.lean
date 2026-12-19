module

public import ArithmeticDerivative.Concentration.Phase.Truncation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A universal limit at a fixed two-adic valuation offset
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Collision.Ordinary.Phase

open Finset Real Filter Topology NumberTheory.Distribution

variable {m K k : ℕ} {a t ε δ : ℝ}

def model (a : ℝ) (R : ℕ) (t : ℝ) :=
  average (period R) (fun r => clip t (residueScore a R r))

def profile (a t : ℝ) := limUnder atTop (fun R => model a R t)

theorem layer_test (hm : 0 < m) (K : ℕ) (ha : topRate < a) :
    ∀ᶠ k : ℕ in atTop, ∀ u : ℕ, 0 < u →
      (success m K a (2^k*u) ↔ (u:ℝ) < exp (level m a k u) * scale m a k) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (inverse_criterion hm K (topRate_pos.trans ha))
  filter_upwards [eventually_ge_atTop N] with k hk u hu
  have hn : N ≤ 2^k*u :=
    hk.trans (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hu))
  rw [success,hN _ hn,passes_layer ha hu,← log_div (by positivity) (scale_pos ..).ne',
    log_lt_iff_lt_exp (div_pos (by positivity) (scale_pos ..)),div_lt_iff₀ (scale_pos ..)]
  rfl

theorem clip_shift (ht : 0 ≤ t) (hδ : 0 ≤ δ) (x : ℝ) :
    clip t (x+δ) - clip t x ≤ t*δ := by
  have h₀ : 0 ≤ clip t (x+δ) := le_min ht (exp_pos _).le
  have h₁ : clip t (x+δ) ≤ t := min_le_left _ _
  have h₂ : clip t (x+δ) * exp (-δ) ≤ clip t x := by
    refine le_min ((mul_le_of_le_one_right h₀ (exp_le_one_iff.mpr (by linarith))).trans h₁) ?_
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (exp_pos (-δ)).le).trans
    rw [← exp_add,add_neg_cancel_right]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-δ)) h₀,h₂,
    mul_le_mul_of_nonneg_right h₁ hδ]

theorem average_le {b : ℕ} (hb : 0 < b) {f g : ℕ → ℝ} {c : ℝ}
    (h : ∀ r, f r - g r ≤ c) :
    average b f - average b g ≤ c/2 := by
  unfold average
  rw [← sub_div,← sum_sub_distrib,div_le_iff₀ (by positivity)]
  apply (sum_le_sum (s := range b) (fun r _ => h r)).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

private theorem charge {P Q : Prop} {z w : ℝ} (hδ : 0 < δ)
    (h : P → ¬Q → δ ≤ |z-w|) : δ * (bit P - bit Q) ≤ |z-w| := by
  by_cases hp : P
  · rw [bit_yes hp]
    by_cases hq : Q
    · rw [bit_yes hq,sub_self,mul_zero]
      exact abs_nonneg _
    rw [bit_no hq,sub_zero,mul_one]
    exact h hp hq
  rw [bit_no hp]
  exact (mul_nonpos_of_nonneg_of_nonpos hδ.le (sub_nonpos.mpr (bit_nonneg _))).trans
    (abs_nonneg _)

private theorem charge_sum {s : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    {S : Finset ℕ} {P Q : ℕ → Prop} {f : ℕ → ℝ}
    (hc : ∀ u ∈ S, δ * (bit (P u) - bit (Q u)) ≤ f u)
    (hf : (∑ u ∈ S, f u) ≤ δ * ε * s) :
    (∑ u ∈ S, bit (P u))/s - (∑ u ∈ S, bit (Q u))/s ≤ ε := by
  rw [← sub_div,div_le_iff₀ hs]
  have hi := (sum_le_sum hc).trans hf
  rw [← mul_sum,sum_sub_distrib,mul_assoc δ ε s] at hi
  exact le_of_mul_le_mul_left hi hδ

/-- Approximate an odd-part count by a finite residue average.
The cutoff is strict and the residue score only needs to approximate
the true logarithmic score in mean. -/
theorem score_average {b q : ℕ} {s : ℝ} {P : ℕ → Prop} {z w res : ℕ → ℝ}
    (hb : 0 < b) (ho : b.Coprime 2) (hcop : b.Coprime q)
    (hs : 0 < s) (ht : 0 < t) (he : 0 < ε)
    (hu : ∀ u : ℕ, 0 < u → (P u ↔ (u:ℝ) < exp (z u) * s))
    (hr : ∀ u : ℕ, ¬2 ∣ u → w u = res (q*u % b))
    (hk : (∑ u ∈ Ioc 0 ⌊t*s⌋₊, |z u - w u|) ≤ ε/(4*t)*(ε/4)*s)
    (hle : 2*(b:ℝ)/s < ε/4) :
    |(∑ u ∈ Ioc 0 ⌊t*s⌋₊, bit (¬2 ∣ u ∧ P u))/s -
      average b (fun r => clip t (res r))| < ε := by
  let δ := ε / (4*t)
  have hd : 0 < δ := by unfold δ; positivity
  have heq : t*δ = ε/4 := by unfold δ; field_simp
  let plus := fun r => res r + δ
  let minus := fun r => res r - δ
  have hplus := abs_le.mp (sample_error hb ho hcop hs ht plus)
  have hminus := abs_le.mp (sample_error hb ho hcop hs ht minus)
  have h₁ : (∑ u ∈ Ioc 0 ⌊t*s⌋₊, bit (¬2 ∣ u ∧ P u))/s - sampled b q s t plus ≤ ε/4 := by
    refine charge_sum hs hd ?_ hk
    intro u h
    apply charge hd
    rintro ⟨hodd,hp⟩ hnot
    rw [hu u (mem_Ioc.mp h).1] at hp
    have hge := lt_of_not_ge (fun he => hnot ⟨hodd,he⟩)
    have hi := exp_lt_exp.mp (lt_of_mul_lt_mul_right (hge.trans hp) hs.le)
    rw [hr _ hodd]
    unfold plus at hi
    exact le_trans (by linarith only [hi]) (le_abs_self _)
  have h₂ : sampled b q s t minus - (∑ u ∈ Ioc 0 ⌊t*s⌋₊, bit (¬2 ∣ u ∧ P u))/s ≤ ε/4 := by
    refine charge_sum hs hd ?_ hk
    intro u h
    apply charge hd
    rintro ⟨hodd,hp⟩ hnot
    have hge := not_lt.mp (fun he => hnot ⟨hodd,(hu u (mem_Ioc.mp h).1).mpr he⟩)
    have hi := exp_le_exp.mp (le_of_mul_le_mul_right (hge.trans hp) hs)
    rw [hr _ hodd]
    unfold minus at hi
    exact le_trans (by linarith only [hi]) (neg_le_abs _)
  have h₃ := average_le hb (f := fun r => clip t (plus r))
    (g := fun r => clip t (res r)) (fun r => clip_shift ht.le hd.le _)
  have h₄ := average_le hb (g := fun r => clip t (minus r))
    (f := fun r => clip t (res r)) (c := t*δ)
    (fun r => by simpa [minus] using clip_shift ht.le hd.le (minus r))
  rw [abs_lt]
  constructor
  · linarith only [he,h₂,h₄,hminus.1,heq,hle]
  · linarith only [he,h₁,h₃,hplus.2,heq,hle]

theorem layer_model (hm : 0 < m) (K : ℕ) (ha : topRate < a) (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ᶠ k : ℕ in atTop, |layer m K a k t - model a R t| < ε := by
  let δ := ε / (4*t)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [level_tail m ha ht (mul_pos hd (show 0 < ε/4 by positivity))] with R hR
  have hb := period_pos R
  have ho := period_odd R
  have htail := (tendsto_const_nhds (x := 2*(period R:ℝ))).div_atTop (scale_top m ha)
  filter_upwards [hR,layer_test hm K ha,eventually_gt_atTop 0,
    htail.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))] with k hk hu hk₀ hle
  have hs := scale_pos m a k
  exact score_average (P := fun u => success m K a (2^k*u)) (res := residueScore a R)
    hb ho (ho.pow_right k) hs ht he hu (fun _ => approx_eq a R hk₀) hk hle

/-- A two-stage uniform approximation gives limits for both sequences,
with no separate assumption of convergence for the finite models. -/
theorem joint_limit {f g : ℕ → ℝ}
    (h : ∀ ε > 0, ∀ᶠ R : ℕ in atTop, ∀ᶠ k : ℕ in atTop, |f k - g R| < ε) :
    Tendsto f atTop (𝓝 (limUnder atTop g)) ∧ Tendsto g atTop (𝓝 (limUnder atTop g)) := by
  have hc : CauchySeq f := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨R,hR⟩ := (h _ (half_pos he)).exists
    obtain ⟨N,hN⟩ := eventually_atTop.mp hR
    refine ⟨N,fun i hi j hj => ?_⟩
    apply lt_of_le_of_lt (dist_triangle _ (g R) _)
    rw [dist_comm (g R),Real.dist_eq,Real.dist_eq]
    linarith only [hN i hi,hN j hj]
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  have hg : Tendsto g atTop (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [h _ (half_pos he)] with R hR
    obtain ⟨k,hk,hk'⟩ := (hR.and (Metric.tendsto_nhds.mp hx _ (half_pos he))).exists
    apply lt_of_le_of_lt (dist_triangle _ (f k) _)
    rw [dist_comm (g R),Real.dist_eq]
    linarith only [hk,hk']
  rw [hg.limUnder_eq]
  exact ⟨hx,hg⟩

theorem layer_limit (hm : 0 < m) (K : ℕ) (ha : topRate < a) (ht : 0 < t) :
    Tendsto (fun k => layer m K a k t) atTop (𝓝 (profile a t)) :=
  (joint_limit (fun _ he => layer_model hm K ha ht he)).1

theorem model_limit (ha : topRate < a) (ht : 0 < t) :
    Tendsto (fun R => model a R t) atTop (𝓝 (profile a t)) :=
  (joint_limit (fun _ he => layer_model one_pos 0 ha ht he)).2

end ArithmeticDerivative.Collision.Ordinary.Phase
