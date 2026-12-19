# Multiplicities of simultaneous arithmetic partial derivatives

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Metadata](formalization.yaml)

Fix distinct primes $p,q$ and a nonzero rational direction $(a,b)$.
For $D_p(x)=xv_p(x)/p$ on nonzero rationals and $D_p(0)=0$, how many
rational inputs can give the two prescribed values
$$
D_p(x)=ca,\qquad D_q(x)=cb
$$
as the nonzero rational scale $c$ varies?

| Direction | Possible numbers of inputs |
|---|---|
| $ab<0$ | Exactly 0, 1 and 2 |
| $ab>0$ | Every nonnegative integer |
| Exactly one coordinate zero | Every nonnegative integer |

**Every allowed count occurs in every open interval of scales.**
The direction is fixed throughout. For example, for $p=2,q=3$ and
targets $(4/9,-8/27)$ both $4/9$ and $8/27$ work. Their valuation pairs
are $(2,-2)$ and $(3,-3)$. The opposite-sign bound excludes a third input.

## The four comparison targets

* **`finiteFibers`** proves finiteness away from the origin and the
  upper bound of two for opposite signs. Finiteness matters because
  Lean's `Set.ncard` also returns zero on infinite sets.
* **`lineSpectrum`** proves both existence and density for precisely the
  counts in the table.
* **`signLaw`** gives the corresponding integer theorem. For $A>0$ and
  any integer $B$, vary $T,U\in\mathbb Z$ independently in
  $$At+v_p(t)=T,\qquad Bt+v_q(t)=U,\qquad t\in\mathbb Z\setminus\{0\}.$$
  The possible counts are exactly $0,1,2$ if $B<0$, and all nonnegative
  integers otherwise. No common-divisor restriction on $A,B$ is needed.
* **`manyPrimes`** treats any $N>1$ whose positive prime exponents have
  gcd one. The simultaneous equations $D_p(x)=v_p(N)c/p$ at every
  $p\mid N$ have finite fibers for $c\ne0$, and every nonnegative
  integer occurs as the fiber size densely in $c$.

## A common integer parameter

For a fixed target pair $(a',b')\ne(0,0)$, write
$pa'=A d$, $qb'=B d$ with coprime integers $A,B$ and $d\ne0$.
By swapping the coordinates and changing the common sign we can arrange
$A>0$. At any solution $x$, the quantities $A d/x$ and $B d/x$ are
the two integer valuations. Bézout's identity gives an integer $t=d/x$.
Substituting $x=d/t$ gives exactly the system in `signLaw` with
$T=v_p(d)$ and $U=v_q(d)$. The [bijection](ArithmeticDerivative/Partial/Rational/Rays.lean)
works in both directions. Conversely, take $d=p^T q^U$ to prescribe
the two right sides while staying on the line.

### Why signs matter

**Opposite signs.** If $t<u<v$ are three indices, the first equation
forces $p^{v-u}\mid u-t$, and the second forces $q^{u-t}\mid v-u$.
Each gap would be strictly greater than the other. Two are attainable
by imposing $v_p(t)=A$ and $v_q(t+1)=-B$ with the Chinese remainder
theorem. The other two valuations vanish. See the
[integer argument](NumberTheory/ValuationEquations/Nodes.lean).

**Positive weights.** For $N=p^Aq^B$ consider
$R_0=0$, $R_{j+1}=R_j+N^{R_j}$. This extends the single-prime recurrence
of [Emmons and Xiao, Lemma 19](https://cs.uwaterloo.ca/journals/JIS/VOL25/Xiao/xiao3.pdf#page=12).
With $d=N^{R_k}$ each earlier record gives one index and they exhaust
the solutions. The
[composite-base argument](NumberTheory/ValuationEquations/Composite.lean)
extends to any finite support. The gcd condition in
[the rational version](ArithmeticDerivative/Partial/Rational/Positive.lean)
ensures the shared parameter is integral.

**One zero.** In the primitive case take $A=1,B=0$, $U=0$ and choose
$T$ divisible by $q$. The second equation keeps exactly the first-equation
indices $r=T-t$ with $q\nmid r$. Consecutive records cannot both be
multiples of $q$. The count grows without bound in steps of at most one.
The [congruence construction](NumberTheory/ValuationEquations/Congruent.lean)
prescribes the residue of $T$ while keeping the index set. The
[axis proof](NumberTheory/ValuationEquations/Axis.lean) handles any $A>0$.

## Why one witness gives a dense set

For each multiplier $z$ with valuation zero at all support primes,
$D_p(zx)=zD_p(x)$. Thus multiplication by $z$ carries an entire fiber
bijectively to the fiber at the new scale. If $P$ is the product of the
support primes, signed ratios of integers congruent to $1$ modulo $P$
are dense in the rationals. [Units.lean](Units.lean) proves this using
a grid with growing denominators. The [spectrum proof](ArithmeticDerivative/Partial/Rational/Spectrum.lean)
then transports each attained multiplicity.

For background, [Haukkanen, Merikoski and Tossavainen](https://cs.uwaterloo.ca/journals/JIS/VOL19/Tossavainen/tossa6.pdf#page=17)
asked about a bound for a single prime in Conjecture 27.
[Emmons and Xiao, Theorem 21 and Remark 22](https://cs.uwaterloo.ca/journals/JIS/VOL25/Xiao/xiao3.pdf#page=13)
already refute that bound. The line problem here prescribes two outputs
simultaneously and varies one scale. A separate
[project on polynomial systems](../arithmetic-partial-differential-equations/)
studies when solution sets are finite or dense.

## Verification

With Elan installed, run these commands from this directory.

```sh
lake exe cache get
lake build
```

For a sandboxed comparison, use a separate fresh checkout on Linux
with Bubblewrap installed. As a regular user, run `lake comparator`
in this directory before creating a `.lake` directory. Building the
dependencies from source can take considerably longer than a cached build.

[Challenge.lean](Challenge.lean) has 4 intentional `sorry` placeholders.
[Solution.lean](Solution.lean) proves the [selected statements](comparator.json).
To print the axioms of each proof, run the following after building.

```sh
lake env lean --stdin <<'EOF'
import Solution
#print axioms PartialMultiplicities.finiteFibers
#print axioms PartialMultiplicities.lineSpectrum
#print axioms PartialMultiplicities.signLaw
#print axioms PartialMultiplicities.manyPrimes
EOF
```

## Provenance and review

The 20 support modules come from the private `arithmetic-derivative`
research repository at `faeff78985afacd102bfb564ef83381270075e45`.
[Units.lean](Units.lean) supplies density and equivariance in place of
the broader `ArithmeticDerivative.Partial.Rational.Homogeneous` module.
It adapts the [grid argument](../shared/operators/Operators.lean)
for individual partial derivatives.

Gakuto Furuya directed the research. OpenAI Codex developed the
arguments and Lean proofs for this project and prepared the documentation.
See the [metadata](formalization.yaml) for sources, review status and theorem statements
and the [citation file](CITATION.cff) for attribution.
