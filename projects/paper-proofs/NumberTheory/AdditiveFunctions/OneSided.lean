module

public import NumberTheory.AdditiveFunctions.MeanDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The one-sided criterion for additive functions

Kátai, *A remark on additive arithmetical functions* (1967), p. 81.
We give a reduction to the mean-difference criterion. Intervals from m to
3m with m ≡ 1 (mod 3) have bounded signed increment even when additivity
is only known for coprime pairs.
-/

public section
namespace NumberTheory.AdditiveFunctions

open Finset Filter Topology Real

variable {f : ℕ → ℝ}

private theorem interval_bound {m : ℕ} {δ : ℝ} (hp : 0 ≤ δ)
    (h : f (3*m) = f 3 + f m)
    (hd : ∀ i : ℕ, m ≤ i → -δ ≤ f (i+1) - f i) :
    variation f (3*m) ≤ variation f m + f 3 + 4*m*δ := by
  have hm : m ≤ 3*m := by omega
  have hu : ∑ i ∈ Ico m (3*m), |f (i+1)-f i| ≤
      ∑ i ∈ Ico m (3*m), (f (i+1)-f i + 2*δ) := by
    refine sum_le_sum fun i hi => ?_
    have he := hd i (mem_Ico.mp hi).1
    rw [abs_le]
    constructor <;> linarith
  rw [sum_Ico_eq_sub _ hm,sum_add_distrib,sum_Ico_sub f hm,
    sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hm,Nat.cast_mul,Nat.cast_ofNat,h] at hu
  unfold variation
  linarith

/-- The hypothesis is a one-sided lower bound on all sufficiently late
increments. There is no upper bound assumption. -/
theorem variation_of_one_sided
    (hf : ∀ x y : ℕ, 0 < x → 0 < y → x.Coprime y → f (x*y) = f x + f y)
    (hd : ∀ δ : ℝ, 0 < δ → ∀ᶠ i : ℕ in atTop, -δ ≤ f (i+1) - f i) :
    Tendsto (fun n => variation f n / n) atTop (𝓝 0) := by
  refine dyadic_limit (variation_mono _) (variation_nonneg _) fun ε hε => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hd (ε/8) (by positivity))
  have ht := (tendsto_natCast_atTop_atTop.const_div_atTop (f 3)).eventually
    (gt_mem_nhds (half_pos hε))
  filter_upwards [eventually_ge_atTop (N+6),ht] with n hn h
  let m := 1 + 3 * ((n-1)/3)
  have hm : N ≤ m ∧ 0 < m ∧ m ≤ n ∧ 2*n ≤ 3*m := by unfold m; omega
  have hc : Nat.Coprime 3 m :=
    (Nat.coprime_add_mul_left_right ..).mpr (Nat.coprime_one_right _)
  have hl := interval_bound (δ := ε/8) (by positivity)
    (hf 3 m (by decide) hm.2.1 hc) (fun i hi => hN i (hm.1.trans hi))
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [div_lt_iff₀ hp] at h
  have hv := variation_mono f hm.2.2.1
  have hw := variation_mono f hm.2.2.2
  have he := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm.2.2.1) hε.le
  linarith

theorem log_multiple_of_one_sided
    (hf : ∀ x y : ℕ, 0 < x → 0 < y → x.Coprime y → f (x*y) = f x + f y)
    (hd : ∀ δ : ℝ, 0 < δ → ∀ᶠ i : ℕ in atTop, -δ ≤ f (i+1) - f i)
    {n : ℕ} (hn : 0 < n) : f n = f 2 / log 2 * log n :=
  log_multiple_coprime hf (variation_of_one_sided hf hd) hn

private theorem binary_sublinear :
    Tendsto (fun n : ℕ => ((Nat.log 2 n:ℝ)+1) / n) atTop (𝓝 0) := by
  refine dyadic_limit (fun _ _ h => add_le_add_left
    (Nat.cast_le.mpr (Nat.log_mono_right h)) 1) (by intro; positivity) ?_
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_gt_atTop N] with n hn
  rw [Nat.mul_comm,Nat.log_mul_base (by decide) (Nat.zero_lt_of_lt hn).ne',
    Nat.cast_add,Nat.cast_one]
  have hb := (div_lt_iff₀ hε).mp (hN.trans (Nat.cast_lt.mpr hn))
  linarith only [hb]

private theorem weighted_bound {δ : ℝ} (hp : 0 < δ) {n : ℕ}
    (hd : ∀ i : ℕ, n ≤ i → (i:ℝ) * f i - (i+1:ℕ)*f (i+1) ≤ δ*i)
    {m : ℕ} (hm : n ≤ m) : n * f n ≤ m * f m + δ*m^2 := by
  induction m,hm using Nat.le_induction with
  | base => exact le_add_of_nonneg_right (by positivity)
  | succ m hm ih =>
    have hb := hd m hm
    push_cast at hb ⊢
    linarith only [hb,ih,hp,mul_nonneg hp.le (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

/-- For a completely additive function it suffices to control the
decreases of n*f(n) on the scale n. Compare n with the next power of two. -/
theorem variation_of_weighted
    (hf : ∀ x y : ℕ, 0 < x → 0 < y → f (x*y) = f x + f y)
    (hd : ∀ δ : ℝ, 0 < δ → ∀ᶠ i : ℕ in atTop,
      (i:ℝ) * f i - (i+1:ℕ)*f (i+1) ≤ δ*i) :
    Tendsto (fun n => variation f n / n) atTop (𝓝 0) := by
  refine variation_of_one_sided (fun x y hx hy _ => hf x y hx hy) ?_
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hd (ε/16) (by positivity))
  have ht := binary_sublinear.mul_const |f 2|
  rw [zero_mul] at ht
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0,
    ht.eventually (gt_mem_nhds (show 0 < ε/8 by positivity))] with n hn hn' hk
  let k := Nat.log 2 n + 1
  let m := 2^k
  have hnm : n < m := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hm : (m:ℝ) ≤ 2*n := by
    unfold m k
    rw [pow_succ,Nat.mul_comm]
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn'.ne')
  have he (j : ℕ) : f (2^j) = j * f 2 := by
    induction j with
    | zero => have := hf 1 1 Nat.one_pos Nat.one_pos; simp at this; simp [this]
    | succ j hj =>
      rw [pow_succ,hf _ _ (by positivity) (by decide),hj,Nat.cast_succ]
      ring
  have hfn : f n ≤ ε/2*n := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : (0:ℝ) < n)] at hk
    have hu : f m ≤ ε/8*n := by
      rw [he k]
      unfold k
      push_cast
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans hk.le
    have h₁ := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg m)
    have h₂ := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ ε/8*n)
    have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2)
      (by positivity : 0 ≤ ε/16)
    have hw := weighted_bound (by positivity : 0 < ε/16) (fun i hi => hN i (hn.trans hi)) hnm.le
    apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < n)).mp
    linarith only [hw,h₁,h₂,h₃]
  have hb := hN n hn
  push_cast at hb
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < n+1)).mp
  linarith only [hb,hfn,hε,mul_nonneg hε.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end NumberTheory.AdditiveFunctions
