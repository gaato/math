module

public import ArithmeticDerivative.Partial.Rational.SignProduct

/-!
# Conditional depth-three completeness

The external hypothesis is Sun, arXiv:2609.01594v3, Theorem 1.1(i),
equation (1.2), just for the halting set. The parameter does not need
a reading. The remaining eight entries fit the third level exactly.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.HigherOperators.Branching.Level

open MvPolynomial
open NumberTheory.Halting (stops)

def SunEightRepresentation (A : ℕ → Prop) : Prop :=
  ∃ P : MvPolynomial (Fin 9) ℤ, ∀ a : ℕ, A a ↔
    ∃ z : Fin 8 → ℤ, 0 ≤ z 7 ∧ eval (Fin.cases (a : ℤ) z) P = 0

/-- The product over 128 signs needs no additional unknown. -/
theorem SunEightRepresentation.positive {A : ℕ → Prop} (h : SunEightRepresentation A) :
    ∃ f : Expr 9, ∀ a, A a ↔ positiveZero f a := by
  obtain ⟨P,hP⟩ := h
  exact lastNonnegative (r := 7) P hP

/-- The two reductions at depth three need no four-variable representation. -/
theorem fixedCompleteThree (h : SunEightRepresentation stops) :
    ∃ j : ℕ, 0 < j ∧ ∃ (n : ℕ) (b : Basis 3 j n) (P : Fin n → Polynomial ℤ),
      Complete b.dense ∧ Complete (fun a => b.dense (specialize P a)) ∧
      ∀ a, ({x | b.eval (specialize P a) x = 0} = {0} ↔ ¬stops a) :=
  fixedCompleteOfSlots (slots (n := 1) (by decide)) h.positive

end ArithmeticDerivative.HigherOperators.Branching.Level
