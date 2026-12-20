module

public import ArithmeticDerivative.Summatory.Digits
public import NumberTheory.Correlations.PrimePowers
import Mathlib.Data.Nat.Choose.Factorization

/-!
# Expanding the logarithmic derivative into divisibility tests

The mass of the expansion below a cutoff is at most a constant
times the logarithm of the cutoff.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Summatory

open NumberTheory.PrimeSeries
open NumberTheory.Distribution
open NumberTheory NumberTheory.Correlations
open Finset Generalized

theorem expansion {n N : ℕ} (hn : 0 < n) (hN : n ≤ N) :
    (L n : ℝ) = ∑ z ∈ powers N, mass z * bit (modulus z ∣ n) := by
  have h := (slope_sum ordinary_rule n).tsum_eq
  have he : (D n:ℝ) / n = (L n:ℝ) := by
    have hcast := congrArg (Rat.cast : ℚ → ℝ) (cast_D n)
    push_cast at hcast
    rw [hcast,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
  rw [he] at h
  have hn' (i : ℕ) (hi : i ∉ range N) : n.factorization (p i) = 0 := by
    simp only [mem_range] at hi
    have hi' : n < p i := by
      have : i+2 ≤ p i := Nat.add_two_le_nth_prime i
      omega
    exact Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt hn hi')
  rw [← h,tsum_eq_sum (s := range N) (fun i hi => by simp [hn' i hi])]
  rw [powers,sum_filter,sum_product]
  apply sum_congr rfl
  intro i _
  have ht : n < p i ^ (N+1) := (by omega : n ≤ N+1).trans_lt
    (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (PrimeSeries.prime _).two_le _))
  have hi : Ico 1 (N+1) = Ioc 0 N := by ext; simp; omega
  rw [D_prime (PrimeSeries.prime i),Nat.factorization_eq_card_pow_dvd_of_lt
    (PrimeSeries.prime i) hn ht,hi]
  have ha (j : ℕ) :
      (if modulus (i,j) ≤ N then mass (i,j) * bit (modulus (i,j) ∣ n) else 0) =
        if p i^j ∣ n then 1/(p i:ℝ) else 0 := by
    by_cases hdv : p i^j ∣ n
    · have hle := (Nat.le_of_dvd hn hdv).trans hN
      simp [modulus,mass,hle,hdv]
    simp [modulus,hdv]
  simp_rw [ha]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  simp [div_eq_mul_inv]

end ArithmeticDerivative.Summatory
