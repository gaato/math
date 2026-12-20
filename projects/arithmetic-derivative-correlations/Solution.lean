module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Nth
import ArithmeticDerivative.Summatory.Peaks
import NumberTheory.Correlations.Periods
import NumberTheory.Correlations.PowerLimits
import NumberTheory.Correlations.PrimeSpacing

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

open ArithmeticDerivative.Summatory NumberTheory.Correlations

private theorem limit_eq : C = coefficient :=
  funext fun h => (correlation_limit h).limUnder_eq

/-- Exact recovery from the limit. -/
theorem identifies :
    (∀ h : ℕ, Tendsto (fun N : ℕ => S h N / N) atTop (𝓝 (C h))) ∧
    Function.Injective C := by
  rw [limit_eq]
  exact ⟨correlation_limit, coefficient_injective⟩

/-- Multiplying a positive shift by one prime changes just one local term. -/
theorem increment (p h : ℕ) (hp : p.Prime) (hh : 0 < h) :
    C (p*h) - C h = ((p : ℝ)+1) / ((p-1 : ℝ) * (p : ℝ)^(h.factorization p + 3)) := by
  rw [limit_eq]
  exact prime_increment hp hh.ne'

/-- A common approximate period works for all shifts, and every individual
value has arbitrarily close, distinct neighbours at arbitrarily large shifts. -/
theorem approximatePeriods (ε : ℝ) (hε : 0 < ε) :
    (∃ m : ℕ, 0 < m ∧ ∀ a b : ℕ, a ≡ b [MOD m] → |C a - C b| < ε) ∧
    (∀ a B : ℕ, ∃ b : ℕ, B < b ∧ 0 < |C a - C b| ∧ |C a - C b| < ε) := by
  rw [limit_eq]
  exact ⟨uniform_period hε, fun a B => no_isolated_shift a B hε⟩

/-- A bounded search separates the limits even when one shift is zero.
Given an error below half the bound, the closest coefficient is unique. -/
theorem separation (a b M : ℕ) (ha : a ≤ M) (hb : b ≤ M) (hab : a ≠ b) :
    3 / (8 * (M:ℝ)^8) ≤ |C a - C b| ∧
    (∀ x : ℝ, |x - C a| < 3 / (16 * (M:ℝ)^8) → |x - C a| < |x - C b|) ∧
    (IsPrimePow a → IsPrimePow b → 2 / (M:ℝ)^4 ≤ |C a - C b|) := by
  rw [limit_eq]
  exact ⟨coefficient_separation ha hb hab, fun _ => coefficient_nearest ha hb hab,
    fun pa pb => power_separation pa pb ha hb hab⟩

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
  rw [limit_eq]
  exact ⟨NumberTheory.PrimeSeries.prime_majorant,
    fun hn => ⟨correlation_injOn hn, fun _ _ ha hb h => correlation_nearest ha hb h hn⟩,
    fun hn _ _ pa pb ha hb h => correlation_nearest_power pa pb ha hb h hn⟩

/-- Primes alone come within a logarithmic factor of the fourth-power
bound. Eventually a closest pair among prime powers must consist of primes. -/
theorem primeSpacing :
    ∀ᶠ M : ℕ in atTop,
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ M < 2*p ∧ p < q ∧ q ≤ M ∧
        |C p - C q| < 256 * log M / (M:ℝ)^4) ∧
      (∀ a b : ℕ, IsPrimePow a → IsPrimePow b → a ≤ M → b ≤ M → a ≠ b →
        (∀ p q : ℕ, p.Prime → q.Prime → p < q → q ≤ M →
          |C a - C b| ≤ |C p - C q|) → a.Prime ∧ b.Prime) := by
  rw [limit_eq]
  filter_upwards [close_primes, primes_beat_composites] with M hc hs
  obtain ⟨p, q, hp, hq, _, hlt, hM, h⟩ := hs
  refine ⟨hc, fun a b pa pb ha hb hab hmin => ?_⟩
  exact of_not_not fun hbad =>
    (h a b pa pb ha hb hab hbad).not_ge (hmin p q hp hq hlt hM)

/-- A finite limit at fourth-power scale occurs exactly for three times
a recurring prime difference. The primes need not be consecutive. -/
theorem powerLimits (r : ℝ) :
    (∃ a b : ℕ → ℕ, (∀ n, IsPrimePow (a n) ∧ IsPrimePow (b n) ∧ a n < b n) ∧
      Tendsto b atTop atTop ∧
      Tendsto (fun n => (b n:ℝ)^4 * |C (a n) - C (b n)|) atTop (𝓝 r)) ↔
    ∃ d : ℕ, 0 < d ∧ r = 3*(d:ℝ) ∧ ∃ᶠ p : ℕ in atTop, p.Prime ∧ (p+d).Prime := by
  rw [limit_eq]
  exact power_limit_iff

/-- The same order of error holds along any polynomially bounded sequence of shifts. -/
theorem movingShifts (h : ℕ → ℕ) (k : ℕ) (hh : ∀ᶠ N in atTop, N + h N ≤ N^k) :
    (fun N => S (h N) N - N * C (h N)) =O[atTop] (fun N : ℕ => (log N)^2) ∧
    Tendsto (fun N => S (h N) N / N - C (h N)) atTop (𝓝 0) := by
  rw [limit_eq]
  exact ⟨correlation_bigO hh, correlation_uniform hh⟩

/-- For every fixed shift the squared logarithm is sharp for the sum. -/
theorem sharpError (h : ℕ) :
    (fun N : ℕ => S h N - N * C h) =O[atTop] (fun N : ℕ => (log N)^2) ∧
    ¬ (fun N : ℕ => S h N - N * C h) =o[atTop] (fun N : ℕ => (log N)^2) := by
  rw [limit_eq]
  exact correlation_sharp h

end ShiftCorrelations
