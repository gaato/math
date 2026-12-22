module

import ArithmeticDerivativeHex
meta import Tests.Audit

/-!
# Check the proof, including the auxiliary declarations for individual steps
-/

open ArithmeticDerivative.RationalFibers.RunnerUp

example : Nat.Prime (487^487 - 30) := israel_prime_487
example {L : ℕ} (h : Ties L) : 487^487 ≤ L := h.lower_487_verified

#print axioms israel_prime_487
#print axioms Ties.lower_487_verified

run_cmd Tests.audit `ArithmeticDerivativeHex [`ArithmeticDerivativeHex]
