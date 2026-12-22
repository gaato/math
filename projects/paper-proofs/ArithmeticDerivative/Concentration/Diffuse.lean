module

public import ArithmeticDerivative.Concentration.Marked
public import NumberTheory.ResiduePatterns.Diffuse

/-!
# Nonconcentration for logarithmic derivatives
-/

@[expose] public section
namespace ArithmeticDerivative.Concentration

open NumberTheory.ResiduePatterns

theorem slope : Diffuse (fun n => (L n:ℝ)) :=
  approx_slope.diffuse one_ne_zero

theorem linear {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u v : ℤ) (hu : u ≠ 0) :
    Diffuse (fun n => (u:ℝ) * (L n:ℝ) + (v:ℝ) * (L (a*n+b):ℝ)) :=
  ((approx_slope.mul u).add ((approx_shift ha hb).mul v)).diffuse (by simpa)

end ArithmeticDerivative.Concentration
