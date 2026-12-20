module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Radical.NatInt

/-!
# Radical bounds for primitive sums

Both the minimum weight on a sum and the size of an equal drop use
the same lower bound for the radical. Keeping the threshold explicit
lets either argument use any proof of this estimate.
-/

@[expose] public section
namespace NumberTheory

open Real UniqueFactorizationMonoid

/-- For a primitive sum a + b = c, rad(abc) is at least c^(1-η)
once log c reaches H η. -/
def RadicalBound (H : ℝ → ℝ) : Prop :=
  ∀ ⦃η : ℝ⦄, 0 < η → η < 1/2 → ∀ ⦃a b : ℕ⦄, 0 < a → 0 < b → a.Coprime b →
    H η ≤ log ↑(a+b : ℕ) → (1-η)*log ↑(a+b : ℕ) ≤ log (radical (a*b*(a+b)) : ℕ)

end NumberTheory
