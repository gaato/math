module

public import Mathlib.Topology.Instances.Rat
public import Mathlib.Data.Nat.Factorization.Basic
public import Operators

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

open ArithmeticDerivative.PartialQ

/-- A single finite set suffices even when the integral exponent varies. -/
theorem uniformPowers {f : ℚ → ℚ} (hf : Built f) {a : ℚ} (ha : a ≠ 0) :
    Set.Finite {x : ℚ | ∃ j : ℤ, j ≠ 1 ∧ f x = a*x^j} := by
  obtain ⟨F,rfl⟩ := asOp hf
  exact F.uniform ha

/-- All three systems of Haukkanen, Merikoski and Tossavainen, Conjecture 34. -/
theorem hmt34 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (a : ℚ) :
    let A := {x : ℚ | partialD p (partialD q x) = a ∧ partialD q (partialD p x) = a}
    let B := {x : ℚ | partialD p (partialD p x) = a}
    let C := {x : ℚ | partialD p (partialD p x) + partialD q (partialD q x) = a}
    (Dense A ↔ a = 0) ∧ (Dense B ↔ a = 0) ∧ (Dense C ↔ a = 0) ∧
      (a ≠ 0 → A.Finite ∧ B.Finite ∧ C.Finite) := by
  refine ⟨?_,?_,?_,fun ha => ?_⟩
  · exact (Op.common_iff (F := (Op.axis p hp).comp (Op.axis q hq))
      (G := (Op.axis q hq).comp (Op.axis p hp))
      (by change dp p (dp q 1) = 0; simp) (by change dp q (dp p 1) = 0; simp) a a).trans
      and_self_iff
  · exact Op.dense_iff_zero (F := (Op.axis p hp).comp (Op.axis p hp))
      (by change dp p (dp p 1) = 0; simp) a
  · exact Op.dense_iff_zero (F := ((Op.axis p hp).comp (Op.axis p hp)).add
      ((Op.axis q hq).comp (Op.axis q hq)))
      (by change dp p (dp p 1) + dp q (dp q 1) = 0; simp) a
  · exact ⟨(((Op.axis p hp).comp (Op.axis q hq)).finite ha).subset fun _ hx => hx.1,
      ((Op.axis p hp).comp (Op.axis p hp)).finite ha,
      (((Op.axis p hp).comp (Op.axis p hp)).add
        ((Op.axis q hq).comp (Op.axis q hq))).finite ha⟩

end ArithmeticDerivative.HigherOperators
