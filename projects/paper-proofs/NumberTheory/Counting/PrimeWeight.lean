module

public import NumberTheory.Counting.Smooth
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Prime weights on both sides of the exponent −1

Chebyshev's bound and Abel's inequality reduce the two contributions to
the rational fibre estimate to the same integral comparison.
-/

@[expose] public section
namespace NumberTheory.Rankin
noncomputable section
open Finset Real

private theorem shift_primes (n : ℕ) (g : ℕ → ℝ) :
    ∑ p ∈ primesBelow (n+1), log p * g p =
      ∑ i ∈ range n, (if (i+1).Prime then log ↑(i+1 : ℕ) else 0) * g (i+1) := by
  rw [primesBelow, sum_filter, sum_range_succ']
  simp [ite_mul]

theorem prime_weight {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : s < 1) (hs₀ : s ≠ 0) :
    ∑ p ∈ primesBelow (n+1), log p * (p:ℝ)^(s-1) ≤ 2 * (1 + ((n:ℝ)^s-1)/s) := by
  let g (i : ℕ) := (i:ℝ)^(s-1)
  let f (i : ℕ) := if (i+1).Prime then log ↑(i+1 : ℕ) else 0
  have hc (k : ℕ) (_ : k ≤ n) : ∑ i ∈ range k, f i ≤ ∑ _i ∈ range k, (2:ℝ) := by
    have h := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) k)
    rw [Chebyshev.theta_eq_sum_primesLE_log] at h
    have he := shift_primes k (fun _ => 1)
    simp only [mul_one] at he
    change ∑ p ∈ primesBelow (k+1), log p ≤ log 4*k at h
    rw [he] at h
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
    have hl : log 4 ≤ 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
      norm_num
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    exact h.trans (mul_le_mul_of_nonneg_right hl (by positivity))
  have hg : AntitoneOn (fun i : ℕ => g (i+1)) (Set.Iio n) := by
    intro i _ j _ hij
    exact rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
      (sub_nonpos.mpr hs.le)
  have hm : AntitoneOn (fun x : ℝ => x^(s-1)) (Set.Icc (1:ℝ) n) :=
    fun _ hx _ _ hxy => rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hx.1) hxy
      (sub_nonpos.mpr hs.le)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hi := AntitoneOn.sum_le_integral_Ico (show 1 ≤ n from hn) (f := fun x : ℝ => x^(s-1))
    (by simpa only [Nat.cast_one] using hm)
  rw [Nat.cast_one, integral_rpow (.inr ⟨fun h => hs₀ (by linarith), by rw [Set.uIcc_of_le hn']; simp⟩),
      sub_add_cancel,one_rpow] at hi
  rw [shift_primes n g]
  have hp : 0 ≤ fun i => g (i+1) := by
    intro i
    change 0 ≤ g (i+1)
    unfold g
    positivity
  refine (sum_mul_le_sum_mul_of_sum_range_le hc hp hg).trans ?_
  rw [← mul_sum, sum_range_eq_add_Ico _ hn]
  gcongr
  simp [g]

theorem prime_weight_pos {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∑ p ∈ primesBelow (n+1), log p * (p:ℝ)^(s-1) ≤ 2 * (n:ℝ)^s / s := by
  refine (prime_weight hn hs' hs.ne').trans ?_
  field_simp
  linarith

theorem prime_weight_neg {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 1 ≤ y) :
    ∑ p ∈ primesBelow (n+1), log p * (p:ℝ)^(-(1/y)-1) ≤ 4*y := by
  have hy₀ : 0 < y := by linarith
  have hs : 0 < 1/y := by positivity
  refine (prime_weight hn (by linarith : -(1/y) < 1) (by linarith)).trans ?_
  rw [div_neg,div_div_eq_mul_div,div_one]
  linarith only [hy, show 0 ≤ (n:ℝ)^(-(1/y)) * y by positivity]

end
end NumberTheory.Rankin
