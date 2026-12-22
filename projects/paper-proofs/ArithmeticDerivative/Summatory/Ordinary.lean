module

public import ArithmeticDerivative.Summatory.Sharp

/-!
# Sharp order of the summatory error

The ordinary derivative is one instance of the real-valued product
rule. Any bounded prime assignment gives the upper bound, and one
nonzero prime value suffices for the obstruction to a smaller order.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Summatory

open NumberTheory.PrimeSeries
open Finset Asymptotics Filter Topology

def ordinaryK := ∑' i, 1 / ((p i:ℝ) * (p i-1:ℝ))

def ordinaryError (N : ℕ) : ℝ := (∑ n ∈ Ioc 0 N, (D n:ℝ)) - ordinaryK / 2 * (N:ℝ)^2

theorem ordinary_regular : Regular (fun n => (D n:ℝ)) :=
  regular_of_bounded (B := 1) fun _ hp => by simp [D_prime hp]

theorem ordinary_K : K (fun n => (D n:ℝ)) = ordinaryK := by
  apply tsum_congr
  intro i
  simp [coeff,D_prime (prime i)]

theorem ordinary_series :
    HasSum (fun i => 1 / ((p i:ℝ) * (p i-1:ℝ))) ordinaryK := by
  have he : (fun i => 1 / ((p i:ℝ) * (p i-1:ℝ))) = coeff (fun n => (D n:ℝ)) := by
    funext i; simp [coeff,D_prime (prime i)]
  rw [he,← ordinary_K]
  exact ordinary_regular.coeff_sum.hasSum

theorem ordinary_error : error (fun n => (D n:ℝ)) = ordinaryError := by
  funext N
  rw [error,ordinary_K]
  rfl

theorem ordinary_limit :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, (D n:ℝ)) / (N:ℝ)^2)
      atTop (𝓝 (ordinaryK / 2)) := by
  rw [← ordinary_K]
  exact average_limit ordinary_rule ordinary_regular

theorem ordinary_sharp :
    ordinaryError =O[atTop] (fun N : ℕ => (N:ℝ)*Real.log N) ∧
    ¬ordinaryError =o[atTop] (fun N : ℕ => (N:ℝ)*Real.log N) := by
  rw [← ordinary_error]
  exact ⟨error_bigO ordinary_rule ordinary_regular,
    error_not_littleO ordinary_rule Nat.prime_two (by simp [D_prime Nat.prime_two])⟩

theorem ordinary_jumps {c : ℝ} (hc : 0 ≤ c) (hlt : c < 1 / (4 * Real.log 2)) :
    ∀ᶠ k : ℕ in atTop,
      c * scale (2^k-1) < |ordinaryError (2^k-1)| ∨
      c * scale (2^k) < |ordinaryError (2^k)| := by
  rw [← ordinary_error]
  apply jumps ordinary_rule Nat.prime_two hc
  rw [D_prime Nat.prime_two,Nat.cast_one,abs_one,Nat.cast_ofNat]
  linarith [(lt_div_iff₀ (by positivity)).mp hlt]

end ArithmeticDerivative.Summatory
