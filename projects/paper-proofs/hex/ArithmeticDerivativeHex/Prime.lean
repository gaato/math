module

public import Mathlib.Data.Nat.Prime.Defs
import ArithmeticDerivativeHex.Replay

/-!
# Robert Israel's prime

The elliptic curve chain is stored in 487.gp. The result does not assume
the primality of the endpoint or the arithmetic correctness of PARI.
-/

namespace ArithmeticDerivative.RationalFibers.RunnerUp

set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
set_option exponentiation.threshold 487 in
public theorem israel_prime_487 : Nat.Prime (487^487 - 30) := israelCertificate%

end ArithmeticDerivative.RationalFibers.RunnerUp
