module

public import Mathlib.Topology.Instances.Rat
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Power equations and second derivatives over the rationals

For a fixed nonzero coefficient, one finite set of inputs suffices for
all integer exponents except one. This strengthens the conclusion of
Haukkanen, Merikoski and Tossavainen's Conjecture 29.

For each of the three systems in their Conjecture 34, the solution set
is dense at zero and finite at every nonzero level. We allow equal primes.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.HigherOperators

def partialD (p : ℕ) (x : ℚ) : ℚ :=
  x * ((x.num.natAbs.factorization p : ℚ) - x.den.factorization p) / p

/-- Generators and operations for the arithmetic differential operators. -/
inductive BuiltOn (S : Set ℕ) : (ℚ → ℚ) → Prop where
  | scalar (a : ℚ) : BuiltOn S (fun x => a*x)
  | axis (p : ℕ) (hp : p.Prime) (hs : p ∈ S) : BuiltOn S (partialD p)
  | add {f g} : BuiltOn S f → BuiltOn S g → BuiltOn S (fun x => f x + g x)
  | sub {f g} : BuiltOn S f → BuiltOn S g → BuiltOn S (fun x => f x - g x)
  | comp {f g} : BuiltOn S f → BuiltOn S g → BuiltOn S (fun x => f (g x))

abbrev Built := BuiltOn Set.univ

/-- A single finite set suffices even when the integral exponent varies. -/
theorem uniformPowers {f : ℚ → ℚ} (hf : Built f) {a : ℚ} (ha : a ≠ 0) :
    Set.Finite {x : ℚ | ∃ j : ℤ, j ≠ 1 ∧ f x = a*x^j} := by
  sorry

/-- All three systems of Haukkanen, Merikoski and Tossavainen, Conjecture 34. -/
theorem hmt34 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (a : ℚ) :
    let A := {x : ℚ | partialD p (partialD q x) = a ∧ partialD q (partialD p x) = a}
    let B := {x : ℚ | partialD p (partialD p x) = a}
    let C := {x : ℚ | partialD p (partialD p x) + partialD q (partialD q x) = a}
    (Dense A ↔ a = 0) ∧ (Dense B ↔ a = 0) ∧ (Dense C ↔ a = 0) ∧
      (a ≠ 0 → A.Finite ∧ B.Finite ∧ C.Finite) := by
  sorry

end ArithmeticDerivative.HigherOperators
