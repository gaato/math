# Lean proof index

Each link opens a declaration at its definition. **Project** refers to
a target in a standalone comparison project. **Library** refers to
a theorem in the accompanying Lean library. **Supporting** lists
additional results used in the text or proof guides. A single result
on paper may use several declarations or an extra argument.

[Build and test](README.md#build-and-test) · [Full library names](Tests/References.lean)

## Collisions

The [published paper](https://hexagonmath.org/2612.04826v1) uses the
two arguments in [Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000015&version=1).
Its direct proof uses the outputs $1,2,3$. The current project and the library
also work directly on positive inputs and give the proof using $1$ alone.
The project keeps the witnesses in the elementary argument. The library
specializes a stronger result on close collisions.
The two results on rational values have
different hypotheses. The collision criterion controls a sum over primes,
and the injective construction takes [a fixed-prime estimate](NumberTheory/FixedPrimes.lean#L47)
as an argument. The optional [ATG application](atg/DerivativeATG/Injective.lean#L23)
supplies that argument. The revised draft derives it from the Subspace Theorem.

Import [`PaperProofs.Collisions`](PaperProofs/Collisions.lean) for the library results.

| Source | Declarations |
| --- | --- |
| Project | [`conjecture15`](../ufnarovski-ahlander-conjectures-15-16/Solution.lean#L22) · [`conjecture16`](../ufnarovski-ahlander-conjectures-15-16/Solution.lean#L27) |
|  | [`PositiveRule.collision`](../ufnarovski-ahlander-conjectures-15-16/Solution.lean#L49) · [`PositiveRule.misses_one`](../ufnarovski-ahlander-conjectures-15-16/Solution.lean#L59) |
| Library | [`Collision.extension_iff`](ArithmeticDerivative/Conjectures/Collisions/Positive.lean#L71) · [`PositiveRule.collision`](ArithmeticDerivative/Conjectures/Collisions/Positive.lean#L91) · [`PositiveRule.misses_one`](ArithmeticDerivative/Conjectures/Collisions/Positive.lean#L97) |
|  | [`log_multiple_of_one_sided`](NumberTheory/AdditiveFunctions/OneSided.lean#L64) · [`log_multiple_of_mean`](NumberTheory/AdditiveFunctions/MeanDifference.lean#L283) · [`ProductRule.oscillation`](ArithmeticDerivative/Conjectures/Collisions/RationalLimit.lean#L191) |
|  | [`PositiveRule.linear_close`](ArithmeticDerivative/Conjectures/Collisions/Linear.lean#L101) · [`close_collisions_of_liminf`](ArithmeticDerivative/Conjectures/Collisions/RationalLimit.lean#L268) · [`linear_collisions_of_liminf`](ArithmeticDerivative/Conjectures/Collisions/RationalLimit.lean#L210) |
|  | [`primeMass_small`](ArithmeticDerivative/Conjectures/Collisions/RationalLimit.lean#L302) · [`dyadic_variation_lower`](NumberTheory/AdditiveFunctions/LocalVariation.lean#L175) · [`mass_lower_of_injOn`](ArithmeticDerivative/Conjectures/Collisions/RationalLimit.lean#L286) |
|  | [`exists_injective`](ArithmeticDerivative/Conjectures/Collisions/Injective.lean#L98) |
| Supporting | [`Collision.misses_one`](ArithmeticDerivative/Conjectures/Collisions/Direct.lean#L57) · [`exists_injective_near`](ArithmeticDerivative/Conjectures/Collisions/Injective.lean#L136) · [`fixedPrimes_of_radical`](ArithmeticDerivative/Questions/Addition/FixedPrimes.lean#L40) |

## Growth rates

The project treats limiting rates, a single prescribed rate and the
number of ratios needed for a whole interval. The explicit sequence of
powers of two is given in the paper.

| Source | Declarations |
| --- | --- |
| Project | [`collisionRates`](../arithmetic-derivative-collisions/Solution.lean#L56) · [`localRealization`](../arithmetic-derivative-collisions/Solution.lean#L77) · [`uniformRealization`](../arithmetic-derivative-collisions/Solution.lean#L109) |
|  | [`ratioCount`](../arithmetic-derivative-collisions/Solution.lean#L145) |

## Distances

The project uses [ATG](../shared/atg/) for `rightBound`, `nearest` and
`edgeBound`. The library takes [finiteness of exceptional pairs](ArithmeticDerivative/Conjectures/CollisionEdge/Subspace.lean#L53)
as an argument and [relates it](ArithmeticDerivative/Conjectures/CollisionEdge/Subspace.lean#L71)
to the fixed-prime estimate. The two reduced-gap results allow a small
additional factor. Only the joint limit requires a [height bound](ArithmeticDerivative/Questions/Addition/PairBudget.lean#L98).
The project's internal [`boundary_size`](../arithmetic-derivative-collision-gaps/ArithmeticDerivative/Conjectures/CollisionEdge/Rigidity.lean#L54)
and [`gap_sandwich`](../arithmetic-derivative-collision-gaps/ArithmeticDerivative/Conjectures/CollisionGaps/Pointwise.lean#L60)
give the boundary limit and the pointwise inequalities.

Import [`PaperProofs.Distances`](PaperProofs/Distances.lean) for the library results.

| Source | Declarations |
| --- | --- |
| Project | [`rightRealization`](../arithmetic-derivative-collision-gaps/Solution.lean#L115) · [`rightBound`](../arithmetic-derivative-collision-gaps/Solution.lean#L138) · [`nearest`](../arithmetic-derivative-collision-gaps/Solution.lean#L152) |
|  | [`edgeRealization`](../arithmetic-derivative-collision-gaps/Solution.lean#L101) · [`edgeBound`](../arithmetic-derivative-collision-gaps/Solution.lean#L124) · [`relativeLimits`](../arithmetic-derivative-collision-gaps/Solution.lean#L76) |
|  | [`commonPower`](../arithmetic-derivative-collision-gaps/Solution.lean#L60) · [`largeGaps`](../arithmetic-derivative-collision-gaps/Solution.lean#L87) |
| Library | [`Subspace.right_edge_iff`](ArithmeticDerivative/Conjectures/CollisionEdge/Subspace.lean#L103) · [`Subspace.corner_gaps`](ArithmeticDerivative/Conjectures/CollisionEdge/Subspace.lean#L111) · [`Subspace.edge_iff`](ArithmeticDerivative/Conjectures/CollisionEdge/Subspace.lean#L98) |
|  | [`reduced_edge_iff`](ArithmeticDerivative/Conjectures/CollisionScales/Reduced.lean#L126) · [`reduced_relative_iff`](ArithmeticDerivative/Conjectures/CollisionScales/Reduced.lean#L106) |

## Accuracy

The five targets cover the exact test, the least multiplier and a
density result. The [counting project](#gap-laws) also proves the
existence of arbitrarily large successful indices. The general varying
budget argument is in the paper.

| Source | Declarations |
| --- | --- |
| Project | [`minimumGap`](../collision-ratio-accuracy/Solution.lean#L71) · [`endpoints`](../collision-ratio-accuracy/Solution.lean#L78) · [`optimalError`](../collision-ratio-accuracy/Solution.lean#L86) |
|  | [`inverseThreshold`](../collision-ratio-accuracy/Solution.lean#L96) · [`budget`](../collision-ratio-accuracy/Solution.lean#L114) |

## Gap laws

The project proves the counting and spacing results. The library proves
the gap laws using empirical probability measures and finite congruence
counts. Identification with the random digit model and the numerical
Fourier estimates are separate arguments in the paper.

Import [`PaperProofs.GapLaws`](PaperProofs/GapLaws.lean) for the library results.

| Source | Declarations |
| --- | --- |
| Project | [`threshold`](../collision-ratio-counts/Solution.lean#L103) · [`boundary`](../collision-ratio-counts/Solution.lean#L112) · [`periodicCount`](../collision-ratio-counts/Solution.lean#L120) |
|  | [`clusterInterval`](../collision-ratio-counts/Solution.lean#L137) · [`spacing`](../collision-ratio-counts/Solution.lean#L158) · [`gapLimit`](../collision-ratio-counts/Solution.lean#L184) |
|  | [`meanGaps`](../collision-ratio-counts/Solution.lean#L194) |
| Library | [`gap_laws`](ArithmeticDerivative/Concentration/Windows/GapMeasures.lean#L53) · [`Approximation.expectation`](NumberTheory/Distribution/GridCutoff.lean#L241) |
| Supporting | [`unique_grid`](ArithmeticDerivative/Concentration/Windows/MeasureLimits.lean#L110) · [`prescribed_grid_pair`](ArithmeticDerivative/Concentration/Windows/MeasureLimits.lean#L28) · [`singular_limits`](ArithmeticDerivative/Concentration/Windows/MeasureLimits.lean#L57) |
|  | [`dyadic_patterns`](ArithmeticDerivative/Concentration/Windows/DyadicOffsets.lean#L28) · [`Approximation.variation`](NumberTheory/Distribution/GridCutoff.lean#L128) · [`Approximation.uniform_integrability`](NumberTheory/Distribution/GridCutoff.lean#L178) |
|  | [`Window.expected_links`](NumberTheory/Distribution/DyadicGaps/Window.lean#L79) · [`Window.count_error`](NumberTheory/Distribution/DyadicGaps/Window.lean#L69) |

## Operators

The two projects cover classification, encoding and the HMT equations.
The library includes the full set of slots and the search procedure.
The completeness reductions at depths four, three and two respectively
assume [Sun's nine-variable representation](ArithmeticDerivative/Partial/Rational/Undecidable.lean#L23),
[the eight-variable version](ArithmeticDerivative/Partial/Rational/SunEight.lean#L20)
and [the Sun–Xie representation](ArithmeticDerivative/Partial/Rational/SunXie.lean#L21).
The search itself uses none of those assumptions.

Import [`PaperProofs.Operators`](PaperProofs/Operators.lean) for the library results.

| Source | Declarations |
| --- | --- |
| Project | [`exceptionalFinite`](../arithmetic-partial-differential-equations/Solution.lean#L322) · [`classification`](../arithmetic-partial-differential-equations/Solution.lean#L336) · [`uniformPowers`](../haukkanen-merikoski-tossavainen-conjectures-29-34/Solution.lean#L25) |
|  | [`hmt34`](../haukkanen-merikoski-tossavainen-conjectures-29-34/Solution.lean#L31) · [`integerTest`](../arithmetic-partial-differential-equations/Solution.lean#L391) · [`twoPrimeTest`](../arithmetic-partial-differential-equations/Solution.lean#L715) |
|  | [`Branching.prescribe`](../arithmetic-partial-differential-equations/Solution.lean#L867) · [`depthFourTest`](../arithmetic-partial-differential-equations/Solution.lean#L1008) |
| Library | [`separated_dense_iff`](ArithmeticDerivative/Partial/Rational/Polynomial.lean#L367) · [`Level.prescribe`](ArithmeticDerivative/Partial/Rational/Levels.lean#L39) · [`allSlotsTest`](ArithmeticDerivative/Partial/Rational/SignProduct.lean#L91) |
|  | [`Basis.dense_re`](ArithmeticDerivative/Partial/Rational/Enumeration.lean#L145) · [`fixedComplete`](ArithmeticDerivative/Partial/Rational/Undecidable.lean#L106) · [`fixedCompleteThree`](ArithmeticDerivative/Partial/Rational/SunEight.lean#L31) |
|  | [`fixedCompleteTwo`](ArithmeticDerivative/Partial/Rational/SunXie.lean#L33) |
| Supporting | [`Level.fixedDegree`](ArithmeticDerivative/Partial/Rational/Families.lean#L212) |

## Multiplicities

The two projects cover simultaneous and affine equations. For rational
right-hand sides, the library excludes zeros of the denominator. It gives
sharp bounds at fixed prime for degree difference other than one, and
bounds at fixed coefficient height in the exceptional case.
The first height range uses [a parity argument](ArithmeticDerivative/Partial/Rational/QuotientParity.lean#L76)
and [interpolation](ArithmeticDerivative/Partial/Rational/QuotientPairs.lean#L149).

Import [`PaperProofs.Multiplicities`](PaperProofs/Multiplicities.lean) for the library results.

| Source | Declarations |
| --- | --- |
| Project | [`finiteFibers`](../simultaneous-arithmetic-partials/Solution.lean#L38) · [`lineSpectrum`](../simultaneous-arithmetic-partials/Solution.lean#L48) · [`signLaw`](../simultaneous-arithmetic-partials/Solution.lean#L58) |
|  | [`commonTarget`](../simultaneous-arithmetic-partials/Solution.lean#L77) · [`threeSolutions`](../affine-arithmetic-partials/Solution.lean#L164) · [`leastCoefficient`](../affine-arithmetic-partials/Solution.lean#L177) |
|  | [`rationalCounterexample`](../affine-arithmetic-partials/Solution.lean#L194) · [`rationalFamily`](../affine-arithmetic-partials/Solution.lean#L264) |
| Library | [`quotient_levels`](ArithmeticDerivative/Partial/Rational/Quotient.lean#L268) · [`quotient_bound`](ArithmeticDerivative/Partial/Rational/Quotient.lean#L287) · [`quotient_sharp`](ArithmeticDerivative/Partial/Rational/QuotientDegrees.lean#L234) |
|  | [`rationalFamily_exact`](ArithmeticDerivative/Partial/Rational/QuotientSharp.lean#L89) · [`quotient_four`](ArithmeticDerivative/Partial/Rational/QuotientSharp.lean#L118) · [`quotient_unbounded`](ArithmeticDerivative/Partial/Rational/QuotientSharp.lean#L164) |
|  | [`quotient_finite`](ArithmeticDerivative/Partial/Rational/QuotientHeight.lean#L437) · [`quotient_level_step`](ArithmeticDerivative/Partial/Rational/QuotientHeight.lean#L197) · [`quotient_level_bound`](ArithmeticDerivative/Partial/Rational/QuotientHeight.lean#L268) |
|  | [`quotient_height`](ArithmeticDerivative/Partial/Rational/QuotientHeight.lean#L446) · [`quotient_height_nonlin`](ArithmeticDerivative/Partial/Rational/QuotientHeight.lean#L457) · [`quotient_height_four`](ArithmeticDerivative/Partial/Rational/QuotientHeight.lean#L609) |
|  | [`quotient_level_sharp`](ArithmeticDerivative/Partial/Rational/QuotientHeight.lean#L541) · [`quotient_level_one`](ArithmeticDerivative/Partial/Rational/QuotientHeight.lean#L562) · [`quotient_first_bound`](ArithmeticDerivative/Partial/Rational/QuotientFirst.lean#L33) |
|  | [`quotient_first_sharp`](ArithmeticDerivative/Partial/Rational/QuotientFirst.lean#L299) |

## Rational fibers

The project locates the two largest fiber sizes asymptotically.
The library sharpens the remainder and studies transitions between ranks.
The core proves the smaller primality example. The optional
[Hex certificate](hex/ArithmeticDerivativeHex/Prime.lean#L18) supplies the
remaining primality input to [`Ties.lower_487_verified`](hex/ArithmeticDerivativeHex.lean#L13),
which bounds any uniform cutoff from below.
The existence of such a cutoff remains open.

Import [`PaperProofs.Fibers`](PaperProofs/Fibers.lean) for the library results.

| Source | Declarations |
| --- | --- |
| Project | [`uniformEstimate`](../rational-derivative-fibers/Solution.lean#L69) · [`fixedTarget`](../rational-derivative-fibers/Solution.lean#L77) · [`possibleLimits`](../rational-derivative-fibers/Solution.lean#L85) |
|  | [`largestFibers`](../rational-derivative-fibers/Solution.lean#L91) · [`secondLargest`](../rational-derivative-fibers/Solution.lean#L109) |
| Library | [`uniform_remainder_power`](ArithmeticDerivative/RationalFibers/PowerSaving.lean#L175) · [`large_remainder`](ArithmeticDerivative/RationalFibers/PrimeProducts.lean#L89) · [`pair_or_balanced`](NumberTheory/Counting/BalancedDivisor.lean#L51) |
|  | [`pool_limit`](ArithmeticDerivative/RationalFibers/Pool.lean#L20) · [`stratum_size`](ArithmeticDerivative/RationalFibers/GroupSize.lean#L58) · [`rank_below`](ArithmeticDerivative/RationalFibers/Ranks.lean#L100) |
|  | [`rank_above`](ArithmeticDerivative/RationalFibers/Ranks.lean#L111) · [`critical_limit_iff`](ArithmeticDerivative/RationalFibers/RankLimits.lean#L75) · [`ties_iff`](ArithmeticDerivative/RationalFibers/TieCriterion.lean#L101) |
|  | [`exact_second`](ArithmeticDerivative/RationalFibers/TieCriterion.lean#L70) · [`second_iff`](ArithmeticDerivative/RationalFibers/TieCriterion.lean#L134) · [`RunnerUp.height_lemma`](ArithmeticDerivative/RationalFibers/HeightLemma.lean#L81) |
| Supporting | [`PowerBound.block_card`](ArithmeticDerivative/RationalFibers/FactorBlocks.lean#L221) · [`Affine.homogeneous_bound`](ArithmeticDerivative/Affine/Homogeneous.lean#L118) · [`remainder_bound`](ArithmeticDerivative/RationalFibers/Asymptotic.lean#L83) |
|  | [`Ties.lower_31`](ArithmeticDerivative/RationalFibers/Obstructions.lean#L38) · [`Ties.lower_487`](ArithmeticDerivative/RationalFibers/Obstructions.lean#L42) |

## Correlations

The project covers identification and recovery. The library gives
stronger separation bounds and treats sums, pairs and minima.
The maximum at zero follows from the project's
[`coefficient_strict`](../arithmetic-derivative-correlations/NumberTheory/Correlations/Identification.lean#L131).
The results `PrimeClusters.minimum` and `PrimeClusters.minimum_limits`
take [a prime-cluster hypothesis](NumberTheory/Correlations/ClusterSpacing.lean#L25)
as an argument. The criteria for a limit point at six and for convergence
to six are unconditional.

Import [`PaperProofs.Correlations`](PaperProofs/Correlations.lean) for the library results.

| Source | Declarations |
| --- | --- |
| Project | [`identifies`](../arithmetic-derivative-correlations/Solution.lean#L50) · [`increment`](../arithmetic-derivative-correlations/Solution.lean#L57) · [`approximatePeriods`](../arithmetic-derivative-correlations/Solution.lean#L64) |
|  | [`separation`](../arithmetic-derivative-correlations/Solution.lean#L72) · [`finiteRecovery`](../arithmetic-derivative-correlations/Solution.lean#L83) · [`movingShifts`](../arithmetic-derivative-correlations/Solution.lean#L124) |
|  | [`sharpError`](../arithmetic-derivative-correlations/Solution.lean#L131) · [`primeSpacing`](../arithmetic-derivative-correlations/Solution.lean#L99) · [`powerLimits`](../arithmetic-derivative-correlations/Solution.lean#L115) |
| Library | [`separation_explicit`](ArithmeticDerivative/Summatory/ExplicitCorrelation.lean#L115) · [`power_separation_six`](NumberTheory/Correlations/CompositePowers.lean#L154) · [`correlation_explicit_bound`](ArithmeticDerivative/Summatory/ExplicitCorrelation.lean#L95) |
|  | [`composite_separation_strict`](NumberTheory/Correlations/CompositePowers.lean#L126) · [`coefficient_exponents`](NumberTheory/Correlations/SumRecovery.lean#L254) · [`coefficient_sum_iff`](NumberTheory/Correlations/SumRecovery.lean#L269) |
|  | [`coefficient_carry`](NumberTheory/Correlations/SumRecovery.lean#L334) · [`power_sum_injective`](NumberTheory/Correlations/SumRecovery.lean#L299) · [`coefficient_pair_iff`](NumberTheory/Correlations/PairSums.lean#L37) |
|  | [`coefficient_diff_ratio`](NumberTheory/Correlations/PairSums.lean#L67) · [`power_spacing_injective`](NumberTheory/Correlations/ClosestPowers.lean#L41) · [`closest_powers`](NumberTheory/Correlations/ClosestPowers.lean#L161) |
|  | [`closest_four`](NumberTheory/Correlations/ClosestPowers.lean#L184) · [`PrimeClusters.minimum`](NumberTheory/Correlations/ClusterSpacing.lean#L88) · [`composite_minimum`](NumberTheory/Correlations/CompositeMinimum.lean#L130) |
|  | [`composite_gap_limit`](NumberTheory/Correlations/CompositeLimit.lean#L86) · [`minimum_liminf`](NumberTheory/Correlations/MinimumLimits.lean#L68) · [`PrimeClusters.minimum_limits`](NumberTheory/Correlations/MinimumLimits.lean#L125) |
|  | [`minimum_six`](NumberTheory/Correlations/MinimumLimits.lean#L150) · [`minimum_tendsto_iff`](NumberTheory/Correlations/MinimumLimits.lean#L215) · [`minimum_tends_six`](NumberTheory/Correlations/MinimumLimits.lean#L260) |
| Supporting | [`correlation_explicit_nearest`](ArithmeticDerivative/Summatory/ExplicitCorrelation.lean#L166) · [`correlation_explicit_nearest_power`](ArithmeticDerivative/Summatory/ExplicitCorrelation.lean#L177) |

## Small derivatives

The library extends the range of the exact minimum and refines the
exceptional count using the elementary estimates in [Radicals](#radicals).
The project theorem `abcSmallWeights` and the library finiteness theorem
take [a radical estimate](../pasten-conjecture-3-9/Solution.lean#L47) as a hypothesis.
The separate ATG build supplies
[small weights](atg/DerivativeATG/Pasten.lean#L31) and
[finiteness](atg/Applications.lean#L19). The project also includes
[`obstruction_summable`](../pasten-conjecture-3-9/ArithmeticDerivative/Pasten/ExceptionalSums.lean#L134)
and [`quarter_count`](../pasten-conjecture-3-9/NumberTheory/Counting/PowerNeighbours/Quarter.lean#L43)
as support lemmas.

Import [`PaperProofs.Weights`](PaperProofs/Weights.lean) for the library results.

| Source | Declarations |
| --- | --- |
| Project | [`halfTransferIff`](../pasten-conjecture-3-9/Solution.lean#L119) · [`powerMinimum`](../pasten-conjecture-3-9/Solution.lean#L135) · [`exceptionalCount`](../pasten-conjecture-3-9/Solution.lean#L151) |
|  | [`transfer`](../pasten-conjecture-3-9/Solution.lean#L97) · [`halfTransfer`](../pasten-conjecture-3-9/Solution.lean#L109) · [`abcSmallWeights`](../pasten-conjecture-3-9/Solution.lean#L165) |
|  | [`pairMinimum`](../pasten-conjecture-3-9/Solution.lean#L177) |
| Library | [`energy_min`](ArithmeticDerivative/Pasten/ThinExact.lean#L42) · [`obstruction_summable`](ArithmeticDerivative/Pasten/ExceptionalSums.lean#L141) · [`energy_square_radical`](ArithmeticDerivative/Pasten/SquarePlusOne.lean#L156) |
|  | [`thin_exponent`](ArithmeticDerivative/Pasten/ThinExponent.lean#L163) · [`quarter_count`](NumberTheory/Counting/PowerNeighbours/Quarter.lean#L43) · [`obstruction_count_refined`](ArithmeticDerivative/Pasten/RefinedCount.lean#L86) |
|  | [`obstruction_summable_refined`](ArithmeticDerivative/Pasten/RefinedCount.lean#L79) |
| Supporting | [`finite_obstructions_of_asymptotic_abc`](ArithmeticDerivative/Pasten/FiniteObstructions.lean#L15) · [`half_transfer_iff_prime_and_dyadic`](ArithmeticDerivative/Pasten/ReducedPowers.lean#L74) · [`energy_box`](ArithmeticDerivative/Pasten/Box.lean#L236) |
|  | [`refined_threshold_iff`](ArithmeticDerivative/Pasten/RefinedCount.lean#L65) · [`Neighbours.exact_of_small_radical`](ArithmeticDerivative/Pasten/ThinExact.lean#L23) |

## Radicals

The general polynomial theorem takes [the power-equation estimate](NumberTheory/Counting/RadicalValues/PolynomialGrowth.lean#L30)
as an argument. The counts for $n^2+1$, neighbours of powers and
pairwise coprime rational divisors do not need it. The divisor bound
allows repeated roots and gives the exponent $1/r$ for $r$ divisors.
The [root count modulo an integer](NumberTheory/Counting/RadicalValues/PolynomialRoots.lean#L222)
uses a certificate obtained from a resultant.

Import [`PaperProofs.Radicals`](PaperProofs/Radicals.lean) for the library results.

| Source | Declarations |
| --- | --- |
| Library | [`polynomial_count`](NumberTheory/Counting/RadicalValues/PolynomialBound.lean#L76) · [`quadratic_lower`](NumberTheory/Counting/RadicalValues/PolynomialBound.lean#L147) · [`square_polynomial_count`](NumberTheory/Counting/RadicalValues/PolynomialBound.lean#L125) |
|  | [`neighbour_uniform`](NumberTheory/Counting/RadicalValues/NeighbourBound.lean#L16) · [`neighbour_sqrt_lower`](NumberTheory/Counting/RadicalValues/NeighbourBound.lean#L41) · [`radical_sum`](NumberTheory/Counting/RadicalValues/ShortIntervals.lean#L67) |
|  | [`short_bound`](NumberTheory/Counting/RadicalValues/ShortIntervals.lean#L119) · [`power_count_sharp`](NumberTheory/Counting/RadicalValues/NormalizedPowerFibre.lean#L237) · [`power_count_log_log`](NumberTheory/Counting/RadicalValues/NormalizedPowerFibre.lean#L249) |
|  | [`coprime_factor_count`](NumberTheory/Counting/RadicalValues/Reducible.lean#L194) · [`coprime_count`](NumberTheory/Counting/RadicalValues/Reducible.lean#L214) · [`repeatedRoot_inputs`](NumberTheory/Counting/RadicalValues/DivisorSharp.lean#L51) |
|  | [`repeatedRoot_optimal`](NumberTheory/Counting/RadicalValues/DivisorSharp.lean#L104) · [`moving_summable`](NumberTheory/Counting/RadicalValues/Moving.lean#L54) · [`moving_summable_small`](NumberTheory/Counting/RadicalValues/Moving.lean#L73) |
| Supporting | [`reducible_count`](NumberTheory/Counting/RadicalValues/Reducible.lean#L248) · [`rational_factor_count`](NumberTheory/Counting/RadicalValues/Reducible.lean#L238) |
