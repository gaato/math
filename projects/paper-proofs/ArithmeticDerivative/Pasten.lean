module

public import ArithmeticDerivative.Pasten.ExceptionalSums
public import ArithmeticDerivative.Pasten.FiniteObstructions
public import ArithmeticDerivative.Pasten.LowerBound
public import ArithmeticDerivative.Pasten.PrimePairs
public import ArithmeticDerivative.Pasten.RadicalRange
public import ArithmeticDerivative.Pasten.ReducedPowers
public import ArithmeticDerivative.Pasten.RefinedCount
public import ArithmeticDerivative.Pasten.ThinExact

/-!
# Integer weights preserving one sum

The Wronskian gives a lower bound and a finite count gives upper bounds.
For both neighbours x of q^j with rad(x) < q the forced digit is optimal.
Restricting the radical range reduces the half-loss criterion to finitely
many exponents. The optional ATG target supplies the radical hypothesis
for the unrestricted square-root estimate. See docs/pasten.md.
-/
