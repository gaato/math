module

import Applications
meta import Tests.Audit

#print axioms ArithmeticDerivative.ATG.injective_rational
#print axioms ArithmeticDerivative.Pasten.ATG.small_derivatives
#print axioms ArithmeticDerivative.Pasten.ATG.finite_obstructions

run_cmd Tests.audit `Applications [`DerivativeATG, `Applications]
