module

public import ArithmeticDerivative.Concentration.Diffuse
public import NumberTheory.ResiduePatterns.Law

/-!
# Continuous limiting distributions of logarithmic derivatives
-/

@[expose] public section
namespace ArithmeticDerivative.Concentration

open NumberTheory.ResiduePatterns

theorem slope_law : HasLaw (fun n => (L n:ℝ)) :=
  approx_slope.law one_ne_zero

theorem linear_law {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u v : ℤ) (hu : u ≠ 0) :
    HasLaw (fun n => (u:ℝ) * (L n:ℝ) + (v:ℝ) * (L (a*n+b):ℝ)) :=
  ((approx_slope.mul u).add ((approx_shift ha hb).mul v)).law (by simpa)

theorem differences {b : ℕ} (hb : 0 < b) : HasLaw (fun n => (L (n+b):ℝ) - L n) := by
  simpa [sub_eq_neg_add] using linear_law one_pos hb (-1) 1 (by decide)

end ArithmeticDerivative.Concentration
