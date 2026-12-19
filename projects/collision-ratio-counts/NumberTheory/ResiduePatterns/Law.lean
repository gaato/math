module

public import NumberTheory.ResiduePatterns.Empirical

/-!
# Continuous limiting distributions
-/

@[expose] public section
namespace NumberTheory.ResiduePatterns

open NumberTheory.Distribution
open Finset Filter
open scoped Topology

/-- Pointwise candidate for the limiting distribution. -/
noncomputable def cdf (f : ℕ → ℝ) (x : ℝ) :=
  limUnder atTop fun N => empirical f N x

structure HasLaw (f : ℕ → ℝ) : Prop where
  uniform : TendstoUniformly (empirical f) (cdf f) atTop
  mono : Monotone (cdf f)
  continuous : UniformContinuous (cdf f)
  left : Tendsto (cdf f) atBot (𝓝 0)
  right : Tendsto (cdf f) atTop (𝓝 1)

variable {f : ℕ → ℝ} {c : ℤ}

theorem ScaledApprox.uniform (hf : ScaledApprox f) :
    TendstoUniformly (empirical f) (cdf f) atTop := by
  have h := hf.uniform_cauchy
  apply tendstoUniformlyOn_univ.mp (h.tendstoUniformlyOn_of_tendsto ?_)
  intro x hx
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq hx)
  rwa [cdf,hu.limUnder_eq]

theorem empirical_mono (f : ℕ → ℝ) (N : ℕ) : Monotone (empirical f N) := by
  intro x y h
  refine div_le_div_of_nonneg_right (sum_le_sum fun n _ => ?_) (by positivity)
  by_cases he : f n ≤ x
  · rw [bit_yes he,bit_yes (he.trans h)]
  rw [bit_no he]
  exact bit_nonneg _

private theorem empirical_extremes (f : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    (∀ᶠ x in atBot, empirical f N x = 0) ∧ (∀ᶠ x in atTop, empirical f N x = 1) := by
  obtain ⟨lo,hl⟩ := ((Ioc 0 N).image f).bddBelow
  obtain ⟨hi,hh⟩ := ((Ioc 0 N).image f).bddAbove
  constructor
  · filter_upwards [eventually_lt_atBot lo] with x hx
    unfold empirical mean total
    rw [sum_eq_zero,zero_div]
    exact fun n hn => bit_no (hx.trans_le (hl (mem_image_of_mem f hn))).not_ge
  filter_upwards [eventually_ge_atTop hi] with x hx
  rw [empirical,← mean_const 1 hN]
  unfold mean total
  rw [sum_congr rfl (show ∀ n ∈ Ioc 0 N, bit (f n ≤ x) = 1 from
    fun n hn => bit_yes ((hh (mem_image_of_mem f hn)).trans hx))]

theorem ScaledApprox.law (hf : ScaledApprox f) : HasLaw f := by
  have hu := hf.uniform
  have hl := hu.tendsto_at
  refine ⟨hu,fun x y h => le_of_tendsto_of_tendsto' (hl x) (hl y)
    (fun N => empirical_mono f N h),?_,?_,?_⟩
  · rw [Metric.uniformContinuous_iff]
    intro ε he
    obtain ⟨η,hη,h⟩ := hf.diffuse _ (half_pos he)
    refine ⟨η,hη,fun x y hx => ?_⟩
    rw [Real.dist_eq] at hx ⊢
    refine lt_of_le_of_lt (le_of_tendsto ((hl x).sub (hl y)).abs ?_) (half_lt_self he)
    filter_upwards [h] with N hN
    have hb := empirical_bound (f := f) (t := f) (fun n _ => by simpa using hx) hx N
    simp only [sub_self,abs_zero,sum_const_zero,zero_div,add_zero] at hb
    exact hb.trans (hN x).le
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨N,hN,hl⟩ := ((eventually_gt_atTop 0).and (Metric.tendstoUniformly_iff.mp hu ε he)).exists
    filter_upwards [(empirical_extremes f hN).1] with x hx
    rw [← hx]
    exact hl x
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN,hl⟩ := ((eventually_gt_atTop 0).and (Metric.tendstoUniformly_iff.mp hu ε he)).exists
  filter_upwards [(empirical_extremes f hN).2] with x hx
  rw [← hx]
  exact hl x

theorem HasLaw.half_line (h : HasLaw f) (x : ℝ) :
    Density (fun n => f n ≤ x) (cdf f x) :=
  density_of_mean (h.uniform.tendsto_at x)

theorem HasLaw.interval (h : HasLaw f) {x y : ℝ} (hxy : x ≤ y) :
    Density (fun n => x < f n ∧ f n ≤ y) (cdf f y - cdf f x) := by
  refine density_sub (h.half_line y) (h.half_line x) fun n => ?_
  rcases le_or_gt (f n) x with hx|hx
  · simp [hx,hx.trans hxy,not_lt.mpr hx]
  simp [hx,not_le.mpr hx]

theorem HasLaw.strict (hf : HasLaw f) (hd : Diffuse f) (x : ℝ) :
    Density (fun n => f n < x) (cdf f x) := by
  rw [← sub_zero (cdf f x)]
  refine density_sub (hf.half_line x) (hd.level x) fun n => ?_
  rcases lt_trichotomy (f n) x with h|h|h
  · simp [h,h.ne,h.le]
  · simp [h]
  simp [h.ne',h.not_ge,h.not_gt]

theorem HasLaw.neg_limit (hf : HasLaw f) (hd : Diffuse f) (x : ℝ) :
    Tendsto (fun N => empirical (fun n => -f n) N x) atTop (𝓝 (1-cdf f (-x))) := by
  apply density_iff_mean.mp
  exact (hf.strict hd (-x)).complement.congr fun n => by simp [neg_le]

theorem HasLaw.threshold {g : ℕ → ℝ} (hf : HasLaw f) (hd : Diffuse f)
    (hg : Tendsto (fun n => g n - f n) atTop (𝓝 0)) {P : ℕ → Prop}
    (x : ℝ) (ht : ∀ᶠ n in atTop, P n ↔ g n ≤ x) : Density P (cdf f x) := by
  have hu := hg.abs
  rw [abs_zero] at hu
  apply (hf.half_line x).change
  refine hd.shrinking hu (x := x) ?_
  filter_upwards [ht] with n hn he
  rw [hn] at he
  rcases le_or_gt (f n) x with hf|hf
  · have h₁ : x < g n := lt_of_not_ge fun hh => he (iff_of_true hf hh)
    rw [abs_of_nonpos (sub_nonpos.mpr hf),abs_of_pos (sub_pos.mpr (hf.trans_lt h₁))]
    linarith
  have h₁ : g n ≤ x := le_of_not_gt fun hh => he (iff_of_false hf.not_ge hh.not_ge)
  rw [abs_of_pos (sub_pos.mpr hf),abs_of_neg (sub_neg.mpr (h₁.trans_lt hf))]
  linarith

theorem Approx.uniform (hf : Approx f c) (hc : c ≠ 0) :
    TendstoUniformly (empirical f) (cdf f) atTop :=
  (hf.scaled hc).uniform

theorem Approx.law (hf : Approx f c) (hc : c ≠ 0) : HasLaw f :=
  (hf.scaled hc).law

end NumberTheory.ResiduePatterns
