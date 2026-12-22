# Optional applications of the ATG radical estimate

[The adapter](DerivativeATG/Radical.lean) uses the
[shared Lean 4.37 port](../../shared/atg/) of the effective radical bound
in OpenAI's *The abc conjecture*. The shared directory contains the
upstream revision, compatibility patch and license.

* [Injective](DerivativeATG/Injective.lean) supplies the fixed-prime
  estimate for the injective rational-valued derivative. The argument
  using the Subspace Theorem remains on paper.
* [Pasten](DerivativeATG/Pasten.lean) supplies the bound for integral
  weights on a primitive sum. [Applications](Applications.lean) uses
  the same radical estimate to deduce finiteness of the exceptional set
  for every fixed positive exponent increment.

From this directory, keeping the parent and the shared library in place, run

```sh
lake exe cache get Applications Checks
lake build
lake test
lake env leanchecker DerivativeATG Applications Checks
```

The upstream port emits linter and deprecation warnings. This package
treats warnings in its own modules as errors. The [test](Checks.lean)
checks the axiom dependencies of the applications, including their
imports. The three comparison targets using ATG in the
[distance project](../../arithmetic-derivative-collision-gaps/) retain
their original build.
