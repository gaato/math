module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Card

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

/-- The threshold may depend on B, and works simultaneously for every t. -/
theorem uniformEstimate (B : ℝ) (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℚ, mainTerm t N ≤ count t N ∧
      (count t N : ℝ) - mainTerm t N ≤ N * exp (-(B * √(log N))) := by
  sorry

/-- The fixed-target limit depends only on the numerator when the target is active. -/
theorem fixedTarget (t : ℚ) :
    Tendsto (fun N : ℕ => (count t N : ℝ) * (log N / N)) atTop (𝓝 (leading t)) := by
  sorry

/-- The positive coefficients are exactly the reciprocals of positive integers
with integral logarithmic arithmetic derivative. -/
theorem possibleLimits (r : ℝ) (hr : 0 < r) :
    (∃ t : ℚ, leading t = r) ↔ ∃ a : ℕ, 0 < a ∧ a ∣ D a ∧ r = 1 / (a : ℝ) := by
  sorry

/-- Exactly the targets 1 and -1 attain the maximum for every sufficiently large N. -/
theorem largestFibers :
    (∀ N : ℕ, count (-1) N = count 1 N) ∧
    (∀ᶠ N : ℕ in atTop, ∀ t : ℚ, count 1 N ≤ count t N ↔ t = 1 ∨ t = -1) := by
  sorry

/-- The largest size after excluding both 1 and -1. -/
def runnerUp (N : ℕ) : ℕ := sSup {k | ∃ t : ℚ, t ≠ 1 ∧ t ≠ -1 ∧ k = count t N}

/-- The necessary shape of every eventual runner-up. The prime can vary with N. -/
theorem secondLargest :
    Tendsto (fun N : ℕ => (runnerUp N : ℝ) * (log N / N)) atTop (𝓝 (1/4)) ∧
    (∀ᶠ N : ℕ in atTop, ∀ t : ℚ, t ≠ 1 → t ≠ -1 → runnerUp N = count t N →
      t.num.natAbs = 4 ∧ ∃ p : ℕ, p.Prime ∧ t.den = p^p) := by
  sorry

end RationalDerivativeFibers
