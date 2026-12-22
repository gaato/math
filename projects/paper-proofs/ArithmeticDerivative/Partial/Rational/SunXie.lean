module

public import ArithmeticDerivative.Partial.Rational.SignProduct

/-!
# Conditional depth-two completeness

The input is Sun–Xie, Hexagon 2612.00568v1, Theorem 1.1 (1.1), for
one set. Three variables are signed and only the last is nonnegative.
A product over eight sign choices and a translation give a polynomial
on the four positive readings supported by the depth-two tree.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.HigherOperators.Branching.Level

open MvPolynomial
open NumberTheory.Halting (stops)

def SunXieRepresentation (A : ℕ → Prop) : Prop :=
  ∃ P : MvPolynomial (Fin 5) ℤ, ∀ a : ℕ, A a ↔
    ∃ z : Fin 4 → ℤ, 0 ≤ z 3 ∧ eval (Fin.cases (a : ℤ) z) P = 0

/-- No extra reading is consumed by a sign or a common offset. -/
theorem SunXieRepresentation.positive {A : ℕ → Prop} (h : SunXieRepresentation A) :
    ∃ f : Expr 5, ∀ a, A a ↔ positiveZero f a := by
  obtain ⟨P,hP⟩ := h
  exact lastNonnegative (r := 3) P hP

/-- Depth two for the two decision problems, conditional only on (1.1)
for the halting set. This does not assert a depth-two test for 15 integers. -/
theorem fixedCompleteTwo (h : SunXieRepresentation stops) :
    ∃ j : ℕ, 0 < j ∧ ∃ (n : ℕ) (b : Basis 2 j n) (P : Fin n → Polynomial ℤ),
      Complete b.dense ∧ Complete (fun a => b.dense (specialize P a)) ∧
      ∀ a, ({x | b.eval (specialize P a) x = 0} = {0} ↔ ¬stops a) :=
  fixedCompleteOfSlots (slots (n := 0) (by decide)) h.positive

end ArithmeticDerivative.HigherOperators.Branching.Level
