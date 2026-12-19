module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.PSeries

/-! # A summable majorant indexed by primes -/

@[expose] public section
noncomputable section
namespace NumberTheory.PrimeSeries
open Filter Topology Real

def p (n : ℕ) := Nat.nth Nat.Prime n
def lp (n : ℕ) := log (p n)

theorem prime (n : ℕ) : (p n).Prime := Nat.prime_nth_prime n
theorem p_strict : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
theorem p_gt (n : ℕ) : (1:ℝ) < p n := by exact_mod_cast (prime n).one_lt
theorem p_pos (n : ℕ) : (0:ℝ) < p n := zero_lt_one.trans (p_gt n)
theorem lp_pos (n : ℕ) : 0 < lp n := log_pos (p_gt n)
theorem p_top : Tendsto (fun n => (p n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp p_strict.tendsto_atTop
theorem lp_top : Tendsto lp atTop atTop := tendsto_log_atTop.comp p_top

theorem prime_majorant : Summable (fun n : ℕ => 1 / ((p n : ℝ) * lp n)) := by
  refine (summable_condensed_iff_of_nonneg (f := fun n : ℕ => 1 / ((p n : ℝ) * lp n))
    (fun n => div_nonneg zero_le_one (mul_nonneg (p_pos n).le (lp_pos n).le)) ?_).mp ?_
  · intro m n _ h
    have he : (p m : ℝ) ≤ p n := by exact_mod_cast p_strict.monotone h
    exact one_div_le_one_div_of_le (mul_pos (p_pos _) (lp_pos _))
      (mul_le_mul he (log_le_log (p_pos m) he) (lp_pos m).le (p_pos n).le)
  · let C := log 4 + 1
    have hc : 0 < C := add_pos (log_pos (by norm_num)) zero_lt_one
    have h2 : 0 < log 2 := log_pos (by norm_num)
    have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).mul_left
      (C / (log 2)^2)
    refine Summable.of_norm_bounded_eventually_nat hs ?_
    have hp := (p_top.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))).eventually
      (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1))
    filter_upwards [hp, eventually_ge_atTop 1] with k hk hk1
    let n := (2:ℕ)^k
    change ((⌊(p n:ℝ)⌋₊).primeCounting : ℝ) ≤ C * (p n:ℝ) / lp n at hk
    rw [Nat.floor_natCast] at hk
    have hn : n ≤ (p n).primeCounting := by
      calc
        n = (p n).primeCounting' := (Nat.primeCounting'_nth_eq n).symm
        _ ≤ (p n).primeCounting := Nat.monotone_primeCounting' (Nat.le_succ _)
    have hn' : (2:ℝ)^k ≤ C * (p n:ℝ) / lp n :=
      le_trans (by exact_mod_cast hn) hk
    have hl : (k:ℝ)*log 2 ≤ lp n := by
      rw [← log_pow]
      exact log_le_log (by positivity) (by
        have h := Nat.add_two_le_nth_prime n
        exact_mod_cast (show n ≤ p n from Nat.le_trans (Nat.le_add_right n 2) h))
    have hk' : 0 < (k:ℝ) := by exact_mod_cast hk1
    have hlp := lp_pos n
    have hpn := p_pos n
    rw [Real.norm_of_nonneg (show 0 ≤ (2:ℝ)^k * (1/((p n : ℝ) * lp n)) by positivity)]
    calc
      _ ≤ (C * (p n : ℝ) / lp n) * (1 / ((p n : ℝ)*lp n)) :=
        mul_le_mul_of_nonneg_right hn' (by positivity)
      _ = C / (lp n)^2 := by field_simp
      _ ≤ C / ((k:ℝ)*log 2)^2 :=
        div_le_div_of_nonneg_left hc.le (by positivity) (pow_le_pow_left₀ (by positivity) hl _)
      _ = _ := by field_simp

end NumberTheory.PrimeSeries
