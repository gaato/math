module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Card
import ArithmeticDerivative.RationalFibers.Largest

/-!
# The largest fibers of the rational arithmetic derivative

Count reduced fractions of either sign with numerator and denominator
bounded in absolute value by N. A single remainder estimate works for
all rational targets, even targets chosen after N is known. It gives
the largest fibers and the size and possible shapes of the runners-up.
-/

@[expose] public section
noncomputable section
namespace RationalDerivativeFibers

open Filter Real Topology

def D (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

def L (n : ℕ) : ℚ := n.factorization.sum fun p e => (e : ℚ) / p

/-- The product rule on fractions gives x times the difference of the two slopes. -/
def derivative (x : ℚ) : ℚ := x * (L x.num.natAbs - L x.den)

def count (t : ℚ) (N : ℕ) : ℕ :=
  {x : ℚ | max x.num.natAbs x.den ≤ N ∧ derivative x = t}.ncard

/-- Prime multiples of a nonzero constant of the derivative. -/
def mainTerm (t : ℚ) (N : ℕ) : ℕ :=
  if (t ≠ 0 ∧ derivative t = 0) ∧ t.den ≤ N then
    {p : ℕ | p.Prime ∧ t.num.natAbs * p ≤ N}.ncard
  else 0

def leading (t : ℚ) : ℝ :=
  if t ≠ 0 ∧ derivative t = 0 then 1 / (t.num.natAbs : ℝ) else 0

open ArithmeticDerivative.RationalFibers

private theorem leading_eq : leading = coefficient := by
  funext t
  unfold leading coefficient
  by_cases h : Active t
  · rw [ite_eq_left h, ite_eq_left (show t ≠ 0 ∧ derivative t = 0 from h)]
  · rw [ite_eq_right h, ite_eq_right (show ¬ (t ≠ 0 ∧ derivative t = 0) from h)]

private theorem count_eq (t : ℚ) (N : ℕ) : count t N = (fiber t N).card := by
  have he : {x : ℚ | max x.num.natAbs x.den ≤ N ∧ derivative x = t} = ↑(fiber t N) :=
    Set.ext fun _ => mem_fiber.symm
  rw [count, he, Set.ncard_coe_finset]

private theorem split (t : ℚ) (N : ℕ) :
    count t N = remainder t N + mainTerm t N := by
  rw [count_eq, split_count, mainTerm]
  by_cases h : Active t ∧ t.den ≤ N
  · rw [ite_eq_left h, ite_eq_left (show (t ≠ 0 ∧ derivative t = 0) ∧ t.den ≤ N from h)]
    have ha := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr h.1.1)
    have he : {p : ℕ | p.Prime ∧ t.num.natAbs * p ≤ N} = ↑(primes t.num.natAbs N) :=
      Set.ext fun _ => (mem_primes ha).symm
    rw [he, Set.ncard_coe_finset]
  · rw [ite_eq_right h, ite_eq_right (show ¬ ((t ≠ 0 ∧ derivative t = 0) ∧ t.den ≤ N) from h)]

/-- The threshold may depend on B, and works simultaneously for every t. -/
theorem uniformEstimate (B : ℝ) (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℚ, mainTerm t N ≤ count t N ∧
      (count t N : ℝ) - mainTerm t N ≤ N * exp (-(B * √(log N))) := by
  filter_upwards [uniform_remainder hB] with N hN t
  rw [split, Nat.cast_add, add_sub_cancel_right]
  exact ⟨Nat.le_add_left _ _, hN t⟩

/-- The fixed-target limit depends only on the numerator when the target is active. -/
theorem fixedTarget (t : ℚ) :
    Tendsto (fun N : ℕ => (count t N : ℝ) * (log N / N)) atTop (𝓝 (leading t)) := by
  simp_rw [count_eq]
  rw [leading_eq]
  exact fiber_limit t

/-- The positive coefficients are exactly the reciprocals of positive integers
with integral logarithmic arithmetic derivative. -/
theorem possibleLimits (r : ℝ) (hr : 0 < r) :
    (∃ t : ℚ, leading t = r) ↔ ∃ a : ℕ, 0 < a ∧ a ∣ D a ∧ r = 1 / (a : ℝ) := by
  rw [leading_eq]
  exact coefficient_iff hr

/-- Exactly the targets 1 and -1 attain the maximum for every sufficiently large N. -/
theorem largestFibers :
    (∀ N : ℕ, count (-1) N = count 1 N) ∧
    (∀ᶠ N : ℕ in atTop, ∀ t : ℚ, count 1 N ≤ count t N ↔ t = 1 ∨ t = -1) := by
  simp_rw [count_eq]
  exact ⟨card_neg 1, largest⟩

/-- The largest size after excluding both 1 and -1. -/
def runnerUp (N : ℕ) : ℕ := sSup {k | ∃ t : ℚ, t ≠ 1 ∧ t ≠ -1 ∧ k = count t N}

private theorem runner_eq {N : ℕ} (hn : 0 < N) : runnerUp N = second N := by
  have h : IsGreatest {k | ∃ t : ℚ, t ≠ 1 ∧ t ≠ -1 ∧ k = count t N} (second N) := by
    simp_rw [count_eq]
    refine ⟨second_attained hn, ?_⟩
    rintro _ ⟨_, hp, hm, rfl⟩
    exact le_second hp hm N
  exact h.csSup_eq

/-- The necessary shape of every eventual runner-up. The prime can vary with N. -/
theorem secondLargest :
    Tendsto (fun N : ℕ => (runnerUp N : ℝ) * (log N / N)) atTop (𝓝 (1/4)) ∧
    (∀ᶠ N : ℕ in atTop, ∀ t : ℚ, t ≠ 1 → t ≠ -1 → runnerUp N = count t N →
      t.num.natAbs = 4 ∧ ∃ p : ℕ, p.Prime ∧ t.den = p^p) := by
  constructor
  · refine second_limit.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [runner_eq hN]
  · filter_upwards [second_shape, eventually_gt_atTop 0] with N hN hn t
    rw [runner_eq hn, count_eq]
    exact hN t

end RationalDerivativeFibers
