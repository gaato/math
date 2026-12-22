# Mathematics and Lean formalizations

[![Palomar entries](https://data.palomar-registry.org/badges/repo/gaato/math.svg)](https://palomar-registry.org/?repo=gaato/math)

[Gakuto Furuya](https://orcid.org/0009-0001-7732-2716)

The arithmetic derivative is determined by $D(p)=1$ on primes and
$D(xy)=yD(x)+xD(y)$. For example, $D(21)=D(25)=10$. What happens
if we ask for equal derivatives at much closer inputs, change the
values on primes, or allow rational inputs?

The [proof index](projects/paper-proofs/INDEX.md) links 65 targets across
twelve comparison projects and 98 references to library theorems in the
eleven manuscripts. Two results on positive inputs have proofs in both places.
Each comparison project opens with an informal account and a guide to the proofs. For a
short starting point, try the [elementary proofs of Conjectures 15
and 16](projects/ufnarovski-ahlander-conjectures-15-16/). For a
concrete calculation, see [why the ratio $9/8$ misses some rates](projects/collision-ratio-accuracy/#why-eight-is-missing)
even though it approximates both ends of the interval to the required
precision.

## Collisions

A collision is a pair $0<a<b$ with equal derivatives. To compare
growth across inputs, use the rate $R(n)=D(n)/(n\log n)$ for $n>1$.
For the ordinary derivative the maximum is $H=1/\log 4$.

| Project | Result |
|---|---|
| [Ufnarovski–Åhlander conjectures 15 and 16](projects/ufnarovski-ahlander-conjectures-15-16/)<br>[Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000015&version=1) | Every integer-valued derivative on positive inputs takes equal values at $cn$ and $c(n+1)$ for some positive $c,n$. A separate proof rules out a bijection using just the output 1. |
| [Growth rates at collisions](projects/arithmetic-derivative-collisions/)<br>[Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000016&version=1) | For any nonzero integer-valued derivative on positive integers, the common finite limiting rates fill the closed interval spanned by the prime rates, even with $b/a\to1$. |
| [Distances at collisions](projects/arithmetic-derivative-collision-gaps/) | For collisions with $b\to\infty$ and $R(b)\to H$, the relative gap tends to zero while $\log(b-a)/\log b\to1$. Under the [sequence conditions](projects/arithmetic-derivative-collision-gaps/Challenge.lean), including $b-a=\gcd(a,b)$, we construct the full region of joint second-order limits and use [ATG](projects/shared/atg/) to exclude points outside it. |

For the next two projects fix the ratio $(n+1)/n$ and vary the gap
$c$. The inputs are $cn$ and $c(n+1)$. Can a single index $n$ serve
every target rate in $[0,H]$, with $c$ chosen separately for each one?

| Project | Result |
|---|---|
| [Accuracy and cost of one ratio](projects/collision-ratio-accuracy/) | With unrestricted gaps and positive outputs, exactly $4,16,32,64,\ldots$ work at tolerance $H/n$. A bound on the gap leads to a sharp density threshold at a different tolerance. |
| [Counting ratios and spacing their indices](projects/collision-ratio-counts/) | Doubling the tolerance to $2H/n$ changes the count up to $X$ from logarithmic to order $\sqrt X$. The normalized count oscillates. Spacings between consecutive successful indices in $(X,2X]$, divided by their sample mean, have no limiting distribution. |

## Equations on the rationals

The partial derivative at $p$ is $D_p(x)=xv_p(x)/p$ for $x\ne0$
and $D_p(0)=0$. The ordinary derivative sums these contributions
over all primes.

| Project | Result |
|---|---|
| [Finite or dense solution sets](projects/arithmetic-partial-differential-equations/)<br>[Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000017&version=1) | For a finite system of polynomial equations in operator values at a single rational input $x$, the solutions are dense exactly when its homogeneous parts have a common nonzero solution. Otherwise it has finitely many solutions. The primes 3 and 5 suffice to encode integer polynomial solvability. For polynomials in up to 15 integer variables, four nested derivatives suffice. |
| [Haukkanen–Merikoski–Tossavainen conjectures 29 and 34](projects/haukkanen-merikoski-tossavainen-conjectures-29-34/) | A uniform finiteness theorem strengthens Conjecture 29. All three systems in Conjecture 34 have dense solutions only at zero and finitely many solutions elsewhere. Two cases follow by applying first-order finiteness twice. The sum of second derivatives needs a separate argument. |
| [Affine equations at one prime](projects/affine-arithmetic-partials/) | The equation $D_2(x)=1-5x$ has exactly three rational solutions. For every prime $p$ and every count of at least two, we find the least natural $A$ attaining that count in $D_p(x)=1-Ax$. A related rational-function bound fails in every numerator degree above one. |
| [Simultaneous partial derivatives](projects/simultaneous-arithmetic-partials/) | Fix a nonzero rational vector on a finite set of primes and vary its nonzero rational scale. Mixed signs allow exactly 0, 1 or 2 inputs. If all nonzero entries have one sign, every finite count occurs. Each allowed count occurs on a dense set of scales. |
| [The largest rational fibers](projects/rational-derivative-fibers/) | For the ordinary derivative, the targets $1$ and $-1$ eventually tie for the most preimages of bounded height. The second largest size is asymptotic to $N/(4\log N)$ at height $N$. |

## Prime weights and averages

| Project | Result |
|---|---|
| [Small derivatives and Pasten’s Conjecture 3.9](projects/pasten-conjecture-3-9/) | For each $\varepsilon>0$ and every sufficiently large admissible sum $a+b=c$ with $\operatorname{rad}(abc)\ge c$, weights of magnitude below $c^{1/2+\varepsilon}$ preserve the sum with nonzero Wronskian. Assuming abc, this holds for all sufficiently large admissible sums. |
| [Recovering a shift](projects/arithmetic-derivative-correlations/) | The limiting correlation of $L(n)=D(n)/n$ determines the shift. Finite samples suffice on bounded ranges. For prime powers, fourth-order limits correspond exactly to recurring prime differences. |

## Which proofs use the abc estimate?

Three of the 65 comparison targets use the
[ATG library](projects/shared/atg/). In [collision distances](projects/arithmetic-derivative-collision-gaps/),
`edgeBound`, `rightBound` and `nearest` use a radical bound from OpenAI's
Lean formalization accompanying [*The abc conjecture*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-abc-conjecture-December-11-2026/paper.pdf).
The library includes a compatibility patch for the pinned upstream revision.
The three proofs introduce no abc axiom. The constructions
`edgeRealization` and `rightRealization` use only Mathlib and the project's own proofs.

The [small derivatives project](projects/pasten-conjecture-3-9/) depends only on Mathlib.
The conclusion of `abcSmallWeights` is conditional on the explicit hypothesis
`AbcRadical`. The other six results require no global abc bound.
The [optional ATG applications](projects/paper-proofs/atg/) supply a
radical estimate for small derivatives and a height estimate for an
injective rational-valued derivative.

## Verification

The [supplementary library](projects/paper-proofs/#build-and-test) has a
Lake build and an axiom audit. The [paper proofs workflow](.github/workflows/paper-proofs.yml)
checks the core library and the two optional builds for Hex and ATG separately.

Each comparison project has its own Lake configuration. `Challenge.lean`
states the targets with intentional `sorry` placeholders. `Solution.lean`
and its imports prove them. With Elan installed, enter the chosen project
and run Lake. For example,

```sh
cd projects/ufnarovski-ahlander-conjectures-15-16
lake exe cache get
lake build
```

Nine projects use Mathlib alone as their direct dependency. For a
sandboxed comparison on Linux, use a separate fresh checkout with
Bubblewrap installed. As a regular user, run `lake comparator` in the
project directory before creating a `.lake` directory.

Three projects use local Lake dependencies. The collision distances project uses
[ATG](projects/shared/atg/). The classification and the power equations
share [operator estimates](projects/shared/operators/).
Keep the directory structure intact and build the two consumers of the
operator library one at a time. For these three projects, `../shared/compare.sh`
builds and exports from a trusted local checkout, then compares the
exports in Lake's sandbox. See the [steps](projects/shared/operators/#verification).
For collision distances there is also a
[fresh sandboxed build](projects/shared/atg/#build-from-scratch-in-the-sandbox)
that stages the ATG library inside the project.

[Lean builds](.github/workflows/ci.yml) checks changed projects on
pull requests and pushes to main. A change to a shared library selects
each project that depends on it. A manual run checks all twelve projects.
[Palomar preflight](.github/workflows/palomar-preflight.yml) checks one
project at a selected public revision. Enter the directory name without
the `projects/` prefix, for example `arithmetic-derivative-collisions`.
[Registration](https://palomar-registry.org/how-to-submit) is separate.

## Papers

[Integer-valued arithmetic derivatives are never injective](papers/#integer-valued-arithmetic-derivatives-are-never-injective)
gives elementary proofs of Conjectures 15 and 16 of Ufnarovski and Åhlander.
[Hexagon v1](https://hexagonmath.org/2612.04826v1) · [LaTeX source](papers/integer-valued-collisions/main.tex) · [Build instructions](papers/)

## Citation and license

For a library proof, cite the commit, module and declaration name.
For a comparison target, use the project's `CITATION.cff`, directory and full commit SHA to
identify the result. Each `formalization.yaml` records sources, the
contributions of AI tools and the extent of human review.
The paper above, including its LaTeX source, is licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The rest of the repository
uses the [Apache License 2.0](LICENSE) unless otherwise noted. The shared
library includes [OpenAI's license](projects/shared/atg/OAI-LICENSE)
and a [record of modifications](projects/shared/atg/upstream/).
