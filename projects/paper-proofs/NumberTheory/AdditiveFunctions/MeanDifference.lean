module

public import NumberTheory.Distribution.Means
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rigidity from small mean differences

For a real function f additive on coprime positive inputs with sublinear
total variation, its mean F satisfies F(N) - F(N/k) → f(k) for each k ≥ 2.
Iterating integer division gives F(N) / log N → f(k) / log k. This proves the
mean-difference criterion of Kátai. Sample one point per block, choosing
the two progressions k*i+1 and k*(k*i+1) so that only coprime arguments
are used. The value at zero contributes at most one fixed difference.
-/

@[expose] public section
noncomputable section
namespace NumberTheory.AdditiveFunctions

open Finset Filter Topology Real Distribution

/-- Total variation up to and including the endpoint N. -/
def variation (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, |f (i+1) - f i|

variable {f : ℕ → ℝ} {n m k : ℕ}

theorem variation_nonneg (f : ℕ → ℝ) (n : ℕ) : 0 ≤ variation f n :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem variation_mono (f : ℕ → ℝ) : Monotone (variation f) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => abs_nonneg _

/-- Rounding N/2 up changes the ratio slightly. For N ≥ 3 the rounded
argument is at most 2N/3, leaving room for the error on this interval. -/
theorem dyadic_limit {V : ℕ → ℝ} (hm : Monotone V) (hp : ∀ n, 0 ≤ V n)
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, V (2*n) ≤ V n + ε*n) :
    Tendsto (fun n => V n / n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hd (ε/4) (by positivity))
  let M := 2*N+3
  have hb (n : ℕ) : V n ≤ V M + ε/2*n := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases le_or_gt n M with hn|hn
      · exact (hm hn).trans (le_add_of_nonneg_right (by positivity))
      · let x := (n+1)/2
        have hx : x < n ∧ N ≤ x ∧ n ≤ 2*x ∧ 3*x ≤ 2*n := by unfold x M at *; omega
        have hr : 3*(x:ℝ) ≤ 2*n := by exact_mod_cast hx.2.2.2
        exact (hm hx.2.2.1).trans ((hN x hx.2.1).trans (by
          linarith only [ih x hx.1,mul_le_mul_of_nonneg_left hr hε.le]))
  have hc := (tendsto_natCast_atTop_atTop.const_div_atTop (V M)).eventually
    (gt_mem_nhds (half_pos hε))
  filter_upwards [eventually_gt_atTop 0,hc] with n hn he
  have hn' : (0:ℝ) < n := by positivity
  change V M / n < ε/2 at he
  rw [div_lt_iff₀ hn'] at he
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (hp _) hn'.le),div_lt_iff₀ hn']
  linarith only [hb n,he]

theorem abs_sub_le_variation (f : ℕ → ℝ) (hmn : m ≤ n) :
    |f n - f m| ≤ variation f n - variation f m := by
  unfold variation
  rw [← sum_Ico_eq_sub _ hmn, ← sum_Ico_sub f hmn]
  exact abs_sum_le_sum_abs _ _

/-- Replace a block by copies of any one of its terms. -/
private theorem block (f : ℕ → ℝ) (hmn : m ≤ n) {j : ℕ} (hmj : m ≤ j) (hjn : j ≤ n) :
    |total f n - total f m - ((n-m:ℕ):ℝ)*f j| ≤
      ((n-m:ℕ):ℝ)*(variation f n - variation f m) := by
  have he : total f n - total f m = ∑ i ∈ Ioc m n, f i := by
    unfold total
    rw [← sum_Ioc_consecutive f (Nat.zero_le m) hmn,add_sub_cancel_left]
  have h (i) (hi : i ∈ Ioc m n) : |f i - f j| ≤ variation f n - variation f m := by
    obtain ⟨hmi,hin⟩ := mem_Ioc.mp hi
    rcases le_total i j with hij | hji
    · rw [abs_sub_comm]
      exact (abs_sub_le_variation f hij).trans (sub_le_sub (variation_mono f hjn)
        (variation_mono f hmi.le))
    exact (abs_sub_le_variation f hji).trans (sub_le_sub (variation_mono f hin)
      (variation_mono f hmj))
  rw [he]
  simpa only [sum_sub_distrib,sum_const,Nat.card_Ioc,nsmul_eq_mul] using
    (abs_sum_le_sum_abs (fun i => f i - f j) (Ioc m n)).trans (sum_le_card_nsmul _ _ _ h)

private theorem total_blocks (f : ℕ → ℝ) {r : ℕ} (hr : r ≤ k) (m : ℕ) :
    |total f (k*m) - k*(∑ i ∈ range m, f (k*i+r))| ≤ k * variation f (k*m) := by
  induction m with
  | zero => simp [total,variation]
  | succ m ih =>
    have h := block f (Nat.mul_le_mul_left k (Nat.le_succ m)) (Nat.le_add_right _ r)
      (by rw [Nat.mul_succ]; omega)
    rw [show k*(m+1)-k*m = k by rw [Nat.mul_succ,Nat.add_sub_cancel_left]] at h
    rw [sum_range_succ]
    rw [abs_le] at ih h ⊢
    constructor <;> linarith

private theorem round_mean (f : ℕ → ℝ) (hm : 0 < m) (hmn : m ≤ n) :
    |mean f n - mean f m| ≤ ((n-m:ℕ):ℝ) * variation f n / n := by
  have hm' : (0:ℝ) < m := by positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hm.trans_le hmn
  have ha (i) (hi : i ∈ Ioc m n) : |f i - mean f m| ≤ variation f n := by
    obtain ⟨hmi,hin⟩ := mem_Ioc.mp hi
    have hb (j) (hj : j ∈ Ioc 0 m) : |f i - f j| ≤ variation f n :=
      (abs_sub_le_variation f ((mem_Ioc.mp hj).2.trans hmi.le)).trans
        ((sub_le_self _ (variation_nonneg f _)).trans (variation_mono f hin))
    have he : ((∑ j ∈ Ioc 0 m, (f i - f j)) / m) = f i - mean f m := by
      rw [sum_sub_distrib,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,
        sub_div,mul_div_cancel_left₀ _ hm'.ne']
      rfl
    rw [← he,abs_div,abs_of_pos hm',div_le_iff₀ hm',mul_comm]
    simpa only [Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] using
      (abs_sum_le_sum_abs (fun j => f i - f j) (Ioc 0 m)).trans (sum_le_card_nsmul _ _ _ hb)
  have he : ((∑ i ∈ Ioc m n, (f i - mean f m)) / n) = mean f n - mean f m := by
    rw [sum_sub_distrib,sum_const,Nat.card_Ioc,nsmul_eq_mul,Nat.cast_sub hmn,
      show (∑ i ∈ Ioc m n, f i) = total f n - total f m by
        unfold total
        rw [← sum_Ioc_consecutive f (Nat.zero_le m) hmn,add_sub_cancel_left]]
    unfold mean
    field_simp
    ring
  rw [← he,abs_div,abs_of_pos hn',div_le_div_iff_of_pos_right hn']
  simpa only [Nat.card_Ioc,nsmul_eq_mul] using
    (abs_sum_le_sum_abs (fun i => f i - mean f m) (Ioc m n)).trans (sum_le_card_nsmul _ _ _ ha)

private def sample (f : ℕ → ℝ) (k r n : ℕ) :=
  (∑ i ∈ range (n/k), f (k*i+r)) / (n/k:ℕ)

private theorem sample_error (hk : 0 < k) {r : ℕ} (hr : r ≤ k)
    (hv : Tendsto (fun n => variation f n / n) atTop (𝓝 0)) :
    Tendsto (fun n => mean f n - sample f k r n) atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    _ (show Tendsto (fun n => 3*k*(variation f n / n)) atTop (𝓝 0) by
      simpa using hv.const_mul (3*(k:ℝ)))
  filter_upwards [eventually_ge_atTop k] with n hn
  let m := n/k
  have hm : 0 < m := Nat.div_pos hn hk
  have hkm : k*m ≤ n := Nat.mul_div_le _ _
  have hrem : n-k*m ≤ k := by rw [← Nat.mod_eq_sub_mul_div]; exact (Nat.mod_lt n hk).le
  have hn' : (0:ℝ) < n := by exact_mod_cast hk.trans_le hn
  have hm' : (0:ℝ) < k*m := by positivity
  have h₁ : |mean f n - mean f (k*m)| ≤ k*(variation f n/n) := by
    rw [← mul_div_assoc]
    exact (round_mean f (Nat.mul_pos hk hm) hkm).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hrem)
        (variation_nonneg _ _)) hn'.le)
  have h₂ : |mean f (k*m) - sample f k r n| ≤ 2*k*(variation f n/n) := by
    have he : mean f (k*m) - sample f k r n =
        (total f (k*m) - k*(∑ i ∈ range m, f (k*i+r))) / (k*m:ℝ) := by
      unfold mean sample
      rw [Nat.cast_mul]
      change total f (k*m) / (k*m:ℝ) - (∑ i ∈ range m, f (k*i+r)) / m = _
      field_simp
    rw [he,abs_div,abs_of_pos hm',← mul_div_assoc,div_le_div_iff₀ hm' hn']
    have hd : (n:ℝ) ≤ 2 * (k*m:ℝ) := by
      have : k ≤ k*m := Nat.le_mul_of_pos_right _ hm
      exact_mod_cast (show n ≤ 2*(k*m) by omega)
    refine (mul_le_mul (total_blocks f hr m) hd hn'.le
        (mul_nonneg (Nat.cast_nonneg _) (variation_nonneg f _))).trans ?_
    rw [show 2*(k:ℝ)*variation f n*((k:ℝ)*m) = k*variation f n*(2*(k*m:ℝ)) by ring]
    gcongr
    exact variation_mono f hkm
  rw [Real.dist_eq,sub_zero]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

/-- Both means are close to samples of exactly the same length. -/
theorem mean_step (hk : 1 < k)
    (hf : ∀ i : ℕ, 0 < i → k.Coprime i → f (k*i) = f k + f i)
    (hv : Tendsto (fun n => variation f n / n) atTop (𝓝 0)) :
    Tendsto (fun n => mean f n - mean f (n/k)) atTop (𝓝 (f k)) := by
  have hk' := Nat.zero_lt_of_lt hk
  have ht : Tendsto (fun n : ℕ => n/k) atTop atTop := by
    refine tendsto_atTop.mpr fun N => ?_
    filter_upwards [eventually_ge_atTop (N*k)] with n hn using (Nat.le_div_iff_mul_le hk').mpr hn
  have h₁ := sample_error (Nat.mul_pos hk' hk') (Nat.le_mul_of_pos_left k hk') hv
  have h₂ := (sample_error hk' hk.le hv).comp ht
  have h := (h₁.sub h₂).add_const (f k)
  rw [sub_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (k*k)] with n hn
  have hp : 0 < n/(k*k) := Nat.div_pos hn (by positivity)
  have he : sample f (k*k) k n = f k + sample f k 1 (n/k) := by
    have hh (i : ℕ) : f (k*k*i+k) = f k + f (k*i+1) := by
      rw [mul_assoc,← Nat.mul_succ]
      apply hf _ (by positivity)
      rw [Nat.succ_eq_add_one,Nat.add_comm]
      exact (Nat.coprime_add_mul_left_right ..).mpr (Nat.coprime_one_right _)
    simp only [sample,Nat.div_div_eq_div_mul,hh,sum_add_distrib,sum_const,
      card_range,nsmul_eq_mul,add_div,mul_div_cancel_left₀ _ (by positivity : (n/(k*k):ℕ) ≠ (0:ℝ))]
  simp only [Function.comp_apply,he]
  ring

/-- Each step of integer division removes one digit. A bounded initial
segment contributes a single constant, however many digits N has. -/
private theorem digit_error {F : ℕ → ℝ} {b δ : ℝ} (hk : 1 < k)
    (h : Tendsto (fun n => F n - F (n/k)) atTop (𝓝 b)) (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ n : ℕ, |F n - (Nat.log k n:ℝ)*b| ≤ C + (Nat.log k n:ℝ)*δ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp h δ hδ).and
    (eventually_ge_atTop k))
  obtain ⟨i,_,hi⟩ := (range (N+1)).exists_max_image
    (fun n => |F n - (Nat.log k n:ℝ)*b|) (nonempty_range_iff.mpr (Nat.succ_ne_zero N))
  refine ⟨|F i - (Nat.log k i:ℝ)*b|,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt N n with h₁|h₁
    · obtain ⟨h₂,h₃⟩ := hN n h₁
      rw [Real.dist_eq] at h₂
      have he := ih (n/k) (Nat.div_lt_self (by omega) hk)
      rw [Nat.log_div_base,Nat.cast_sub (Nat.log_pos hk h₃),Nat.cast_one] at he
      rw [abs_le] at he ⊢
      rw [abs_lt] at h₂
      constructor <;> linarith
    · exact (hi n (mem_range.mpr (by omega))).trans (le_add_of_nonneg_right (by positivity))

theorem mean_log_limit (hk : 1 < k)
    (hf : ∀ i : ℕ, 0 < i → k.Coprime i → f (k*i) = f k + f i)
    (hv : Tendsto (fun n => variation f n / n) atTop (𝓝 0)) :
    Tendsto (fun n => mean f n / log n) atTop (𝓝 (f k / log k)) := by
  have hl : 0 < log k := log_pos (by exact_mod_cast hk)
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨C,hC⟩ := digit_error hk (mean_step hk hf hv)
    (show 0 < log k * (ε/2) by positivity)
  filter_upwards [eventually_gt_atTop 1,
    (ht.const_div_atTop (C+|f k|)).eventually (gt_mem_nhds (half_pos hε))] with n hn hc
  have hln : 0 < log n := log_pos (by exact_mod_cast hn)
  have hlo := log_le_log (by positivity : 0 < (k:ℝ)^Nat.log k n)
    (by exact_mod_cast Nat.pow_log_le_self k (by omega : n ≠ 0) : (k:ℝ)^Nat.log k n ≤ n)
  have hhi := log_le_log (by positivity : (0:ℝ) < n)
    (by exact_mod_cast (Nat.lt_pow_succ_log_self hk n).le : (n:ℝ) ≤ (k:ℝ)^(Nat.log k n+1))
  rw [log_pow] at hlo hhi
  rw [Nat.cast_succ] at hhi
  have he : |log n / log k - Nat.log k n| ≤ 1 := by
    rw [abs_le]
    exact ⟨(show (-1:ℝ) ≤ 0 by norm_num).trans (sub_nonneg.mpr ((le_div_iff₀ hl).mpr hlo)),
      sub_le_iff_le_add.mpr ((div_le_iff₀ hl).mpr (by linarith))⟩
  have hb := mul_le_mul_of_nonneg_right he (abs_nonneg (f k))
  rw [← abs_mul,one_mul] at hb
  have he' : mean f n / log n - f k / log k =
      (mean f n - (log n / log k)*f k) / log n := by field_simp
  rw [Real.dist_eq,he',abs_div,abs_of_pos hln,div_lt_iff₀ hln]
  have ha := hC n
  rw [abs_le] at ha hb
  change (C + |f k|)/log n < ε/2 at hc
  rw [div_lt_iff₀ hln] at hc
  rw [abs_lt]
  constructor <;> linarith [mul_le_mul_of_nonneg_right hlo (half_pos hε).le]

/-- A function additive on coprime inputs with sublinear total variation is a
constant times log on the positive integers. -/
theorem log_multiple_coprime
    (hf : ∀ x y : ℕ, 0 < x → 0 < y → x.Coprime y → f (x*y) = f x + f y)
    (hv : Tendsto (fun n => variation f n / n) atTop (𝓝 0)) (hn : 0 < n) :
    f n = f 2 / log 2 * log n := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with he|he
  · subst n
    have ho := hf 1 1 Nat.one_pos Nat.one_pos (Nat.coprime_one_right _)
    simp only [one_mul] at ho
    simp only [Nat.cast_one,log_one,mul_zero]
    linarith
  have h₂ := mean_log_limit (by decide : 1 < 2) (fun i hi => hf 2 i (by decide) hi) hv
  have hₙ := mean_log_limit he (fun i hi => hf n i hn hi) hv
  rw [Nat.cast_ofNat] at h₂
  exact (div_eq_iff (log_pos (by exact_mod_cast he : (1:ℝ) < n)).ne').mp
    (tendsto_nhds_unique hₙ h₂)

theorem log_multiple (hf : ∀ x y : ℕ, 0 < x → 0 < y → f (x*y) = f x + f y)
    (hv : Tendsto (fun n => variation f n / n) atTop (𝓝 0)) (hn : 0 < n) :
    f n = f 2 / log 2 * log n :=
  log_multiple_coprime (fun x y hx hy _ => hf x y hx hy) hv hn

/-- The classical formulation sums adjacent differences for 1 ≤ i ≤ N.
The extra endpoint in either convention has no effect on rigidity. -/
theorem log_multiple_of_mean
    (hf : ∀ x y : ℕ, 0 < x → 0 < y → x.Coprime y → f (x*y) = f x + f y)
    (hv : Tendsto (fun N : ℕ => (∑ i ∈ Icc 1 N, |f (i+1) - f i|) / N) atTop (𝓝 0))
    (hn : 0 < n) : f n = f 2 / log 2 * log n := by
  refine log_multiple_coprime hf ?_ hn
  have ht := (tendsto_natCast_atTop_atTop.const_div_atTop |f 1 - f 0|).add hv
  rw [zero_add] at ht
  refine squeeze_zero (fun N => div_nonneg (variation_nonneg _ _) (by positivity)) ?_ ht
  intro N
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (variation_mono f (Nat.le_succ N)).trans ?_
  rw [variation,Finset.sum_range_succ',add_comm]
  apply le_of_eq
  congr 1
  apply sum_bij (fun i _ => i+1)
  · simp only [mem_range,mem_Icc]
    omega
  · exact fun _ _ _ _ h => Nat.add_right_cancel h
  · intro i hi
    simp only [mem_Icc] at hi
    exact ⟨i-1,mem_range.mpr (by omega),by omega⟩
  · intros
    rfl

end NumberTheory.AdditiveFunctions
