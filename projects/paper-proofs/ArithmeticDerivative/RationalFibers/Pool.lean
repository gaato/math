module

public import ArithmeticDerivative.Affine.Homogeneous
public import NumberTheory.Counting.SelfPowers.Inversion

/-!
# The full pool of candidate denominator classes

The injection used in counting the remainders of rational fibers takes
values among products of prime self-powers. Its codomain has an exact
logarithmic asymptotic. A given fiber need not use all the candidates.
-/

@[expose] public section
noncomputable section
namespace ArithmeticDerivative.RationalFibers

open Real Filter Topology NumberTheory NumberTheory.Counting.SelfPowers

theorem pool_limit :
    Tendsto (fun N : ℕ => log (Counting.count (fun n => n ∣ D n) N) /
      (√(log N) / log (log N))) atTop (𝓝 (4*√zetaTwo)) :=
  count_limit Affine.removes_self_powers
    (fun _ hp _ hm => (IntegralSlope.remove_power hp).mpr hm) (one_dvd _)

end ArithmeticDerivative.RationalFibers
