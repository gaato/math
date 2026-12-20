module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Nth

/-!
# Recovering a shift from logarithmic derivative correlations

Average L(n) L(n+h) over 1 ≤ n ≤ N, where L(n) is the ordinary
arithmetic derivative divided by n. The limiting value C(h) determines
the nonnegative shift h exactly. We quantify how accurately to measure
C on a bounded range and how many samples suffice for recovery. For
prime powers the fourth-order gaps detect recurring prime differences.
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

/-- For p the i-th prime, weight p by the reciprocal of p log p. -/
def weight (i : ℕ) : ℝ :=
  1 / ((Nat.nth Nat.Prime i : ℝ) * log (Nat.nth Nat.Prime i))

def B : ℝ := ∑' i, weight i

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

/-- A bounded search separates the limits even when one shift is zero.
Given an error below half the bound, the closest coefficient is unique. -/
theorem separation (a b M : ℕ) (ha : a ≤ M) (hb : b ≤ M) (hab : a ≠ b) :
    3 / (8 * (M:ℝ)^8) ≤ |C a - C b| ∧
    (∀ x : ℝ, |x - C a| < 3 / (16 * (M:ℝ)^8) → |x - C a| < |x - C b|) ∧
    (IsPrimePow a → IsPrimePow b → 2 / (M:ℝ)^4 ≤ |C a - C b|) := by
  sorry

/-- Use the measured average itself to identify the shift. The first
sample bound works on the whole interval and makes the finite sums
injective there. The second works on prime powers alone. -/
theorem finiteRecovery (M N : ℕ) :
    Summable weight ∧
    (48 * (M:ℝ)^8 * B^2 * (4 + log (N+M:ℕ))^2 < N →
      Set.InjOn (fun h => S h N) (Set.Iic M) ∧
      ∀ a b : ℕ, a ≤ M → b ≤ M → a ≠ b →
        |S a N / N - C a| < |S a N / N - C b|) ∧
    (9 * (M:ℝ)^4 * B^2 * (4 + log (N+M:ℕ))^2 < N →
      ∀ a b : ℕ, IsPrimePow a → IsPrimePow b → a ≤ M → b ≤ M → a ≠ b →
        |S a N / N - C a| < |S a N / N - C b|) := by
  sorry

/-- Primes alone come within a logarithmic factor of the fourth-power
bound. Eventually a closest pair among prime powers must consist of primes. -/
theorem primeSpacing :
    ∀ᶠ M : ℕ in atTop,
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ M < 2*p ∧ p < q ∧ q ≤ M ∧
        |C p - C q| < 256 * log M / (M:ℝ)^4) ∧
      (∀ a b : ℕ, IsPrimePow a → IsPrimePow b → a ≤ M → b ≤ M → a ≠ b →
        (∀ p q : ℕ, p.Prime → q.Prime → p < q → q ≤ M →
          |C a - C b| ≤ |C p - C q|) → a.Prime ∧ b.Prime) := by
  sorry

/-- A finite limit at fourth-power scale occurs exactly for three times
a recurring prime difference. The primes need not be consecutive. -/
theorem powerLimits (r : ℝ) :
    (∃ a b : ℕ → ℕ, (∀ n, IsPrimePow (a n) ∧ IsPrimePow (b n) ∧ a n < b n) ∧
      Tendsto b atTop atTop ∧
      Tendsto (fun n => (b n:ℝ)^4 * |C (a n) - C (b n)|) atTop (𝓝 r)) ↔
    ∃ d : ℕ, 0 < d ∧ r = 3*(d:ℝ) ∧ ∃ᶠ p : ℕ in atTop, p.Prime ∧ (p+d).Prime := by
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
