module

public import ArithmeticDerivative.Pasten.Height
public import DerivativeATG.Radical

/-!
# Pasten's minimum via the effective radical inequality

This route uses the one-target obstruction and nonvanishing on the
line through the upstream rational reduction. The combinatorial step,
including the exclusion of the kernel, is in the core library.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.Pasten.ATG

open Real

abbrev logThreshold := Pasten.logThreshold ArithmeticDerivative.ATG.radicalThreshold

/-- An explicit uniform bound for each positive exponent increment. -/
theorem energy_lt {ε : ℝ} (hε : 0 < ε) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (h : Nonexceptional a b)
    (hc : logThreshold ε ≤ log ↑(a+b : ℕ)) :
    ∃ e : ℕ, energy a b = ↑e ∧ Small a b e ∧
      (e:ℝ) < (↑(a+b : ℕ):ℝ) ^ (1/2+ε) :=
  energy_lt_of_radical_bound ArithmeticDerivative.ATG.radical_bound hε ha hb hab h hc

/-- Existence of actual integral weights, with a bound uniform in the prime. -/
theorem small_derivatives (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → Nonexceptional a b →
      C ≤ log ↑(a+b : ℕ) →
      ∃ f : ℕ → ℤ, AdditiveAt a b f ∧ W a b f ≠ 0 ∧
        (∀ p ∉ (a*b*(a+b)).primeFactors, f p = 0) ∧
        ∀ p, |(f p:ℝ)| < (↑(a+b : ℕ):ℝ) ^ (1/2+ε) :=
  small_derivatives_of_radical_bound ArithmeticDerivative.ATG.radical_bound ε hε

end ArithmeticDerivative.Pasten.ATG
