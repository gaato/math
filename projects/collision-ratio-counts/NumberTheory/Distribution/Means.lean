module

public import NumberTheory.Distribution.Counting
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Ordinary means and logarithmically weighted means

A negative feedback relation between the two means forces them both to
converge. The sign matters. The auxiliary quantity used in the induction
is the logarithmic sum with its last partial summation term removed.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.Distribution
open Finset Filter Topology

def total (f : ℕ → ℝ) (N : ℕ) := ∑ n ∈ Ioc 0 N, f n
def weighted (f : ℕ → ℝ) (N : ℕ) := ∑ n ∈ Ioc 0 N, f n / n
def H (N : ℕ) := ∑ n ∈ Ioc 0 N, (n:ℝ)⁻¹
def mean (f : ℕ → ℝ) (N : ℕ) := total f N / N
def logMean (f : ℕ → ℝ) (N : ℕ) := weighted f N / H N

theorem H_log (N : ℕ) : Real.log N ≤ H N := by
  have h := log_le_harmonic_floor (N:ℝ) (by positivity)
  have he : Icc 1 N = Ioc 0 N := by ext; simp; omega
  rw [Nat.floor_natCast,harmonic_eq_sum_Icc,he] at h
  push_cast at h
  exact h

theorem H_top : Tendsto H atTop atTop :=
  tendsto_atTop_mono H_log (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem H_mono : Monotone H := by
  intro a b h
  exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right h) (fun _ _ _ => by positivity)

theorem H_pos {N : ℕ} (h : 0 < N) : 0 < H N := by
  have : H 1 = 1 := by simp [H]
  exact lt_of_lt_of_le (by rw [this]; norm_num : 0 < H 1) (H_mono h)

theorem mean_const (a : ℝ) {N : ℕ} (h : 0 < N) : mean (fun _ => a) N = a := by
  simp [mean,total,mul_div_cancel_left₀ _ (by positivity : (N:ℝ) ≠ 0)]

theorem logMean_const (a : ℝ) {N : ℕ} (h : 0 < N) : logMean (fun _ => a) N = a := by
  unfold logMean weighted
  simp only [div_eq_mul_inv, ← mul_sum,H]
  change a * H N * (H N)⁻¹ = a
  rw [mul_assoc, mul_inv_cancel₀ (H_pos h).ne', mul_one]

private def remainder (f : ℕ → ℝ) (N : ℕ) := weighted f N - total f N / (N+1:ℝ)

private theorem step (f : ℕ → ℝ) (N : ℕ) :
    weighted f (N+1) = remainder f N + mean f (N+1) := by
  unfold remainder mean total weighted
  rw [sum_Ioc_succ_top (Nat.zero_le N), sum_Ioc_succ_top (Nat.zero_le N) f,
    Nat.cast_add, Nat.cast_one, add_div]
  ring

/-- If the current mean is positive the hypothesis controls the weighted sum.
Otherwise the remainder cannot increase. This works without a bound on f. -/
private theorem control {f : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ N in atTop, 0 ≤ mean f N → logMean f N < ε) :
    ∃ C : ℝ, ∀ᶠ N in atTop, weighted f N ≤ C + ε * H N := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  let C := |remainder f M|
  have hc' : 0 ≤ C := abs_nonneg _
  have both (N : ℕ) (hN : M ≤ N) : remainder f N ≤ C + ε * H N := by
    induction N, hN using Nat.le_induction with
    | base =>
      have h₀ : 0 ≤ H M := sum_nonneg fun _ _ => by positivity
      exact (le_abs_self _).trans (le_add_of_nonneg_right (mul_nonneg hε.le h₀))
    | succ i hi ih =>
      have hm : 0 < ((i+1 : ℕ):ℝ) := by positivity
      have hp := H_pos (Nat.succ_pos i)
      by_cases hs : 0 ≤ total f (i+1)
      · have ha : 0 ≤ mean f (i+1) := div_nonneg hs hm.le
        have hb := hM (i+1) (by omega) ha
        have hw := (div_lt_iff₀ hp).mp hb
        exact (sub_le_self _ (div_nonneg hs (by positivity))).trans (by linarith)
      have ha : mean f (i+1) ≤ total f (i+1) / (↑(i+1:ℕ)+1:ℝ) :=
        (div_le_div_iff₀ hm (by positivity)).mpr (by linarith)
      refine le_trans ?_ (ih.trans (add_le_add_right (mul_le_mul_of_nonneg_left
        (H_mono (Nat.le_succ i)) hε.le) C))
      rw [remainder,step]
      linarith
  refine ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 0] with N hn hn'
  by_cases hs : 0 ≤ total f N
  · have ha : 0 ≤ mean f N := div_nonneg hs (by positivity)
    have hb := hM N hn ha
    have hw := (div_lt_iff₀ (H_pos hn')).mp hb
    linarith
  have hv := div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) (by positivity : (0:ℝ) ≤ N+1)
  apply le_trans _ (both N hn)
  unfold remainder
  linarith

private theorem logMean_upper {f : ℕ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, 0 ≤ mean f N → logMean f N < ε)
    (a : ℝ) (ha : 0 < a) : ∀ᶠ N in atTop, logMean f N < a := by
  obtain ⟨C,hC⟩ := control (half_pos ha) (h _ (half_pos ha))
  have ht : Tendsto (fun N => C / H N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop H_top
  filter_upwards [hC,ht.eventually (gt_mem_nhds (half_pos ha)),eventually_gt_atTop 0]
    with N hn hh hp
  rw [logMean,div_lt_iff₀ (H_pos hp)]
  linarith [(div_lt_iff₀ (H_pos hp)).mp hh]

private theorem negative_upper {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun N => mean f N + c * logMean f N) atTop (𝓝 0)) :
    ∀ a : ℝ, 0 < a → ∀ᶠ N in atTop, logMean f N < a := by
  apply logMean_upper
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds (mul_pos hc hε))] with N hn hm
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith

theorem negative_feedback {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun N => mean f N + c * logMean f N) atTop (𝓝 0)) :
    Tendsto (mean f) atTop (𝓝 0) ∧ Tendsto (logMean f) atTop (𝓝 0) := by
  have hn : Tendsto (fun N => mean (-f) N + c * logMean (-f) N) atTop (𝓝 0) := by
    simpa only [mean,logMean,total,weighted,Pi.neg_apply,neg_div,sum_neg_distrib,
      mul_neg,neg_add,neg_zero] using h.neg
  have ht : Tendsto (logMean f) atTop (𝓝 0) := by
    apply tendsto_order.2
    refine ⟨fun a ha => ?_,negative_upper hc h⟩
    simpa only [logMean,weighted,Pi.neg_apply,neg_div,sum_neg_distrib,neg_lt_neg_iff] using
      negative_upper hc hn (-a) (neg_pos.mpr ha)
  refine ⟨?_,ht⟩
  simpa using h.sub (ht.const_mul c)

theorem mean_sub_const (f : ℕ → ℝ) (a : ℝ) {N : ℕ} (h : 0 < N) :
    mean (fun i => f i - a) N = mean f N - a := by
  simp only [mean,total,sum_sub_distrib,sub_div]
  rw [show (∑ _ ∈ Ioc 0 N, a) / (N:ℝ) = a from mean_const a h]

theorem logMean_sub_const (f : ℕ → ℝ) (a : ℝ) {N : ℕ} (h : 0 < N) :
    logMean (fun i => f i - a) N = logMean f N - a := by
  simp only [logMean,weighted,sub_div,sum_sub_distrib]
  rw [show (∑ i ∈ Ioc 0 N, a / (i:ℝ)) / H N = a from logMean_const a h]

theorem logMean_le_of_mean {f : ℕ → ℝ} {a b : ℝ} (h : ∀ᶠ N in atTop, mean f N < a)
    (hb : a < b) : ∀ᶠ N in atTop, logMean f N < b := by
  have hh : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, 0 ≤ mean (fun i => f i-a) N →
      logMean (fun i => f i-a) N < ε := by
    intro ε _
    filter_upwards [h,eventually_gt_atTop 0] with N hn hN
    rw [mean_sub_const _ _ hN]
    exact fun he => (hn.not_ge (sub_nonneg.mp he)).elim
  filter_upwards [logMean_upper hh _ (sub_pos.mpr hb),eventually_gt_atTop 0] with N hn hN
  rwa [logMean_sub_const _ _ hN,sub_lt_sub_iff_right] at hn

theorem logMean_of_mean {f : ℕ → ℝ} {a : ℝ} (h : Tendsto (mean f) atTop (𝓝 a)) :
    Tendsto (logMean f) atTop (𝓝 a) := by
  have he {g : ℕ → ℝ} {z : ℝ} (hg : Tendsto (mean g) atTop (𝓝 z)) :
      ∀ b, z < b → ∀ᶠ N in atTop, logMean g N < b := by
    intro b hb
    obtain ⟨c,hc,hc'⟩ := exists_between hb
    exact logMean_le_of_mean (hg.eventually (gt_mem_nhds hc)) hc'
  refine tendsto_order.2 ⟨fun b hb => ?_,he h⟩
  have hn : Tendsto (mean (-f)) atTop (𝓝 (-a)) := by
    change Tendsto (fun N => mean (-f) N) atTop (𝓝 (-a))
    simpa only [mean,total,Pi.neg_apply,sum_neg_distrib,neg_div] using h.neg
  simpa only [logMean,weighted,Pi.neg_apply,neg_div,sum_neg_distrib,neg_lt_neg_iff] using
    he hn (-b) (neg_lt_neg hb)

private theorem contraction_upper {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1)
    (hb : ∀ᶠ N in atTop, mean f N ≤ 1)
    (h : Tendsto (fun N => mean f N - c * logMean f N) atTop (𝓝 0)) :
    ∀ a, 0 < a → ∀ᶠ N in atTop, mean f N < a := by
  have hp (j : ℕ) (a : ℝ) (ha : c^j < a) : ∀ᶠ N in atTop, mean f N < a := by
    induction j generalizing a with
    | zero =>
      rw [pow_zero] at ha
      exact hb.mono fun _ hn => hn.trans_lt ha
    | succ j ih =>
      rw [pow_succ'] at ha
      let δ := (a - c*c^j) / 3
      have hδ : 0 < δ := by unfold δ; linarith
      have hu := logMean_le_of_mean (ih (c^j+δ) (by linarith))
        (show c^j+δ < c^j + 2*δ by linarith)
      filter_upwards [hu,h.eventually (gt_mem_nhds hδ)] with N hn he
      have hl := mul_le_mul_of_nonneg_left hn.le hc
      have hm := mul_le_mul_of_nonneg_right hc'.le hδ.le
      unfold δ at *
      linarith
  intro a ha
  obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc hc').eventually (gt_mem_nhds ha)).exists
  exact hp j a hj

/-- Solve an asymptotic relation between the means. The coefficient may
be negative with arbitrary magnitude. For a nonnegative coefficient the
bound is used to start a geometric iteration. -/
theorem feedback {f : ℕ → ℝ} {c : ℝ} (hc : c < 1)
    (hb : ∀ᶠ N in atTop, |mean f N| ≤ 1)
    (h : Tendsto (fun N => mean f N - c * logMean f N) atTop (𝓝 0)) :
    Tendsto (mean f) atTop (𝓝 0) := by
  rcases lt_or_ge c 0 with hn | hn
  · exact (negative_feedback (neg_pos.mpr hn) (f := f)
      (by simpa only [neg_mul,sub_eq_add_neg] using h)).1
  have he : Tendsto (fun N => mean (-f) N - c * logMean (-f) N) atTop (𝓝 0) := by
    simpa only [mean,logMean,total,weighted,Pi.neg_apply,neg_div,sum_neg_distrib,
      mul_neg,neg_sub_neg,neg_sub,neg_zero] using h.neg
  have hb' : ∀ᶠ N in atTop, mean (-f) N ≤ 1 := by
    filter_upwards [hb] with N hN
    simpa only [mean,total,Pi.neg_apply,neg_div,sum_neg_distrib] using
      (neg_le_abs (mean f N)).trans hN
  refine tendsto_order.2 ⟨fun a ha => ?_,contraction_upper hn hc
    (hb.mono fun N hN => (le_abs_self _).trans hN) h⟩
  simpa only [mean,total,Pi.neg_apply,neg_div,sum_neg_distrib,neg_lt_neg_iff] using
    contraction_upper hn hc hb' he (-a) (neg_pos.mpr ha)

end NumberTheory.Distribution
