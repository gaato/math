module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Recovering a shift from logarithmic derivative correlations

Average L(n) L(n+h) over 1 ≤ n ≤ N, where L(n) is the ordinary
arithmetic derivative divided by n. The limiting value C(h) determines
the nonnegative shift h exactly. No positive error tolerance can
distinguish even one shift from every other shift.
-/

@[expose] public section
noncomputable section
namespace ShiftCorrelations

open Asymptotics Filter Real Topology

/-- The logarithmic arithmetic derivative, summing v_p(n) / p over the prime factors. -/
def L (n : ℕ) : ℚ := n.factorization.sum fun p e => (e : ℚ) / p

def S (h N : ℕ) : ℝ := ∑ n ∈ Finset.Ioc 0 N, (L n : ℝ) * (L (n+h) : ℝ)

/-- The next theorem proves convergence to this limit for every h, including zero. -/
def C (h : ℕ) : ℝ := limUnder atTop fun N : ℕ => S h N / N

/-- Exact recovery from the limit. -/
theorem identifies :
    (∀ h : ℕ, Tendsto (fun N : ℕ => S h N / N) atTop (𝓝 (C h))) ∧
    Function.Injective C := by
  sorry

/-- Multiplying a positive shift by one prime changes just one local term. -/
theorem increment (p h : ℕ) (hp : p.Prime) (hh : 0 < h) :
    C (p*h) - C h = ((p : ℝ)+1) / ((p-1 : ℝ) * (p : ℝ)^(h.factorization p + 3)) := by
  sorry

/-- A common approximate period works for all shifts, and every individual
value has arbitrarily close, distinct neighbours at arbitrarily large shifts. -/
theorem approximatePeriods (ε : ℝ) (hε : 0 < ε) :
    (∃ m : ℕ, 0 < m ∧ ∀ a b : ℕ, a ≡ b [MOD m] → |C a - C b| < ε) ∧
    (∀ a B : ℕ, ∃ b : ℕ, B < b ∧ 0 < |C a - C b| ∧ |C a - C b| < ε) := by
  sorry

/-- The same order of error holds along any polynomially bounded sequence of shifts. -/
theorem movingShifts (h : ℕ → ℕ) (k : ℕ) (hh : ∀ᶠ N in atTop, N + h N ≤ N^k) :
    (fun N => S (h N) N - N * C (h N)) =O[atTop] (fun N : ℕ => (log N)^2) ∧
    Tendsto (fun N => S (h N) N / N - C (h N)) atTop (𝓝 0) := by
  sorry

/-- For every fixed shift the squared logarithm is sharp for the sum. -/
theorem sharpError (h : ℕ) :
    (fun N : ℕ => S h N - N * C h) =O[atTop] (fun N : ℕ => (log N)^2) ∧
    ¬ (fun N : ℕ => S h N - N * C h) =o[atTop] (fun N : ℕ => (log N)^2) := by
  sorry

end ShiftCorrelations
