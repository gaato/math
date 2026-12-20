module

public import NumberTheory.ResiduePatterns.Diffuse
import Mathlib.Algebra.BigOperators.Field

/-!
# Empirical distributions and periodic approximants
-/

@[expose] public section
namespace NumberTheory.ResiduePatterns

open NumberTheory.Distribution
open Finset Filter
open scoped Topology

/-- Empirical cumulative distribution over 1, …, N. -/
noncomputable def empirical (f : ℕ → ℝ) (N : ℕ) (x : ℝ) :=
  mean (fun n => bit (f n ≤ x)) N

variable {f t : ℕ → ℝ} {c : ℤ} {N d : ℕ} {η ε : ℝ}

private theorem sum_as_range (P : ℕ → Prop) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, bit (P n) = ∑ r ∈ range N, bit (P (r+1)) := by
  rw [show Ioc 0 N = Ico 1 (N+1) by ext; simp; omega,sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  simp only [add_comm 1]

/-- Uniform discrepancy across all thresholds for a periodic sequence. -/
theorem periodic_uniform (hd : 0 < d) (ht : Pattern ∅ d t c) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, |empirical t N x - empirical t d x| < ε := by
  have hl : Tendsto (fun n : ℕ => (d:ℝ)*2/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (gt_mem_nhds he),eventually_gt_atTop 0] with N hN hn x
  let u := empirical t d x
  have hx : u ∈ Set.Icc (0:ℝ) 1 := mean_bit_bounds (fun n => t n ≤ x) hd
  have hf (j : ℕ) :
      |(∑ r ∈ range d, bit (t (r+d*j+1) ≤ x)) - d*u| ≤ d*(0:ℝ) := by
    have hw (r : ℕ) : t (r+d*j+1) = t (r+1) := by
      obtain ⟨g,hg,_⟩ := ht (r+d*j+1) (r+1)
        (Nat.ModEq.add_right 1 (show r+d*j ≡ r [MOD d] from Nat.add_mul_mod_self_left ..))
      exact sub_eq_zero.mp (by simpa using hg)
    have heq : (d:ℝ)*u = ∑ r ∈ range d, bit (t (r+1) ≤ x) := by
      unfold u empirical mean total
      rw [mul_div_cancel₀ _ (by positivity),sum_as_range]
    simp only [hw,heq,sub_self,abs_zero,mul_zero,le_refl]
  have hh := block_error (P := fun n => t (n+1) ≤ x) hd (by norm_num : (0:ℝ) ≤ 0) hf N
  have hp : (0:ℝ) < N := by positivity
  change (d:ℝ)*2/N < ε at hN
  change |mean (fun n => bit (t n ≤ x)) N - u| < ε
  rw [mean,total,sum_as_range,div_sub' hp.ne',abs_div,abs_of_pos hp]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (hh.trans ?_) hp.le) hN
  rw [mul_zero,zero_add,abs_of_nonneg hx.1]
  exact mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity)

/-- A small perturbation can cross a threshold only inside a
correspondingly small window. -/
private theorem cross {u v x y : ℝ} (h : |u-v| < η → |x-y| + |u-v| < η)
    (hy : |x-y| < η) :
    |bit (u ≤ x) - bit (v ≤ y)| ≤ bit (|u-x| < η) + |u-v|/η := by
  have heta := (abs_nonneg _).trans_lt hy
  have h₁ := bit_nonneg (|u-x| < η)
  have h₂ : 0 ≤ |u-v|/η := by positivity
  have hb : |bit (u ≤ x) - bit (v ≤ y)| ≤ 1 := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [bit_le (u ≤ x),bit_le (v ≤ y),bit_nonneg (u ≤ x),bit_nonneg (v ≤ y)]
  by_cases hn : |u-x| < η
  · rw [bit_yes hn]
    exact hb.trans (le_add_of_nonneg_right h₂)
  by_cases hu : |u-v| < η
  · have he : u ≤ x ↔ v ≤ y := by
      have ht := h hu
      rw [not_lt,le_abs] at hn
      rcases hn with hn|hn <;> constructor <;> intro hle <;>
        linarith [le_abs_self (x-y),neg_le_abs (x-y),le_abs_self (u-v),neg_le_abs (u-v)]
    rw [he,sub_self,abs_zero]
    exact add_nonneg h₁ h₂
  rw [bit_no hn,zero_add]
  exact hb.trans (by rw [le_div_iff₀ heta,one_mul]; exact le_of_not_gt hu)

theorem empirical_bound {x y : ℝ} (h : ∀ n, |f n - t n| < η → |x-y| + |f n - t n| < η)
    (hy : |x-y| < η) (N : ℕ) :
    |empirical f N x - empirical t N y| ≤
      mean (fun n => bit (|f n-x| < η)) N + (∑ n ∈ Ioc 0 N, |f n-t n|)/η/N := by
  rw [empirical,empirical,mean,mean,mean,total,total,total,← sub_div,
    abs_div,abs_of_nonneg (show (0:ℝ) ≤ N by positivity),← sum_sub_distrib,
    ← add_div,Finset.sum_div (s := Ioc 0 N),← sum_add_distrib]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun n _ => cross (h n) hy)) (by positivity)

theorem ScaledApprox.periodic_near (hf : ScaledApprox f) (he : 0 < ε) :
    ∃ t : ℕ → ℝ, ∃ d : ℕ, 0 < d ∧
      ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, |empirical f N x - empirical t d x| < ε := by
  obtain ⟨η,hη,hg⟩ := hf.diffuse _ (half_pos (half_pos he))
  obtain ⟨d,hd,t,ht,h⟩ := hf.periodic (mul_pos (half_pos (half_pos he)) hη)
  refine ⟨t,d,hd,?_⟩
  filter_upwards [hg,periodic_uniform hd ht (half_pos he),eventually_gt_atTop 0] with N hN hu hn x
  have h₁ := empirical_bound (f := f) (t := t) (x := x) (y := x) (η := η)
    (fun n h => by simpa using h) (by simpa) N
  have h₂ : (∑ n ∈ Ioc 0 N, |f n-t n|)/η/N ≤ ε/2/2 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < N),div_le_iff₀ hη]
    exact (h N).trans_eq (by ring)
  linarith only [abs_sub_le (empirical f N x) (empirical t N x) (empirical t d x),h₁,h₂,hN x,hu x]

theorem ScaledApprox.uniform_cauchy (hf : ScaledApprox f) :
    UniformCauchySeqOn (empirical f) atTop Set.univ := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε he
  obtain ⟨t,d,_,h⟩ := hf.periodic_near (half_pos he)
  obtain ⟨N,h⟩ := eventually_atTop.mp h
  refine ⟨N,fun m hm n hn x _ => ?_⟩
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_sub_le _ (empirical t d x) _) ?_
  rw [abs_sub_comm (empirical t d x)]
  exact (add_lt_add (h m hm x) (h n hn x)).trans_eq (add_halves _)

theorem Approx.periodic_near (hf : Approx f c) (hc : c ≠ 0) (he : 0 < ε) :
    ∃ t : ℕ → ℝ, ∃ d : ℕ, 0 < d ∧
      ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, |empirical f N x - empirical t d x| < ε :=
  (hf.scaled hc).periodic_near he

theorem Approx.uniform_cauchy (hf : Approx f c) (hc : c ≠ 0) :
    UniformCauchySeqOn (empirical f) atTop Set.univ :=
  (hf.scaled hc).uniform_cauchy

end NumberTheory.ResiduePatterns
