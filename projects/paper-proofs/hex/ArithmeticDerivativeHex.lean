module

public import ArithmeticDerivative.RationalFibers.Obstructions
public import ArithmeticDerivativeHex.Prime

/-!
# The lower bound from Israel's example, including primality
-/

namespace ArithmeticDerivative.RationalFibers.RunnerUp

/-- Any uniform cutoff for second-place ties must be at least 487^487. -/
public theorem Ties.lower_487_verified {L : ℕ} (h : Ties L) : 487^487 ≤ L :=
  h.lower_487 israel_prime_487

end ArithmeticDerivative.RationalFibers.RunnerUp
