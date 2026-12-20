# Multiplicities of simultaneous arithmetic partial derivatives

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Metadata](formalization.yaml)

Fix a finite set $S$ of primes. For $x\in\mathbb Q^\times$ put
$D_p(x)=xv_p(x)/p$ and set $D_p(0)=0$. Fix a rational vector
$(a_p)_{p\in S}$ with at least one nonzero entry. How many rational
inputs give all the prescribed values

$$
D_p(x)=c a_p\qquad(p\in S)
$$

as the nonzero rational scale $c$ varies?

| Signs among the nonzero entries | Possible numbers of inputs |
|---|---|
| Both signs | Exactly 0, 1 and 2 |
| One sign | Every nonnegative integer |

**Every allowed count occurs in every open interval of scales.**
Zero coordinates are allowed in either row. For instance, with
$S=\{2,3,5\}$ the two inputs $4/9$ and $8/27$ give the same vector
$(4/9,-8/27,0)$. Opposite signs rule out a third input.

## The four comparison targets

* **`finiteFibers`** proves finiteness for every nonzero scale and the
  upper bound of two when both signs occur. Thus zero in the table
  means an empty fiber. Lean's `Set.ncard` also returns zero on infinite sets.
* **`lineSpectrum`** characterizes both occurrence and dense occurrence
  by the table. In particular, for any $N>1$ the direction
  $a_p=v_p(N)/p$ at the primes dividing $N$ admits all finite counts,
  even if the exponents have a common factor.
* **`signLaw`** gives the integer version. Fix integer weights $A_p$
  with at least one positive entry. Let the $T_p$ vary independently in
  $$A_p t+v_p(t)=T_p\qquad(p\in S),\qquad t\in\mathbb Z\setminus\{0\}.$$
  The same table holds for these weights. There is no gcd restriction.
* **`commonTarget`** shows that for nonnegative weights we can even
  require $T_p=A_p b$ for a single arbitrarily large integer $b$.

## A common integer parameter

Write $p a_p=d A_p$ with $d\in\mathbb Q^\times$ and relatively prime
integer weights $A_p$, choosing the sign of $d$ so that some weight is
positive. For any solution, $A_p cd/x=v_p(x)$ is integral at every
coordinate. By Bézout's identity $t=cd/x$ is an integer. Substituting
$x=cd/t$ gives exactly the system in `signLaw` with $T_p=v_p(cd)$.
This [bijection](ArithmeticDerivative/Partial/Rational/FiniteSpectrum.lean)
works in both directions. Conversely, take $cd=\prod_{p\in S}p^{T_p}$
to prescribe the entire vector of right sides.

### Why opposite signs allow exactly three counts

Suppose $A_p>0>A_q$ and $t<u<v$ are three indices. The valuations at
$p$ decrease by at least one per unit step, so $p^{v-u}\mid u-t$.
Similarly $q^{u-t}\mid v-u$. Each gap would exceed the other.
See the [two-coordinate argument](NumberTheory/ValuationEquations/Nodes.lean).

The right sides $T_p=0$ for all $p$ give no solutions, and $T_p=A_p$
give only $t=1$. To get two, prescribe a common pair $t,t+2$.
We need $v_p(t)-v_p(t+2)=2A_p$. For a positive weight, prescribe
$v_p(t)=v_p(2)+2A_p$ so that $v_p(t+2)=v_p(2)$. For a negative weight
interchange the two inputs and use $-A_p$. For a zero weight require
$t\equiv-1\pmod p$. The gap of two makes this possible even at $p=2$.
The [Chinese remainder theorem](NumberTheory/ValuationEquations/Mixed.lean)
combines these conditions. For example, at $2,3,5$ with weights
$(0,1,-1)$ the pair $423,425$ gives right sides $(0,425,-423)$.

### Nonnegative weights, including zeros

Put $N=\prod_{p\in S}p^{A_p}>1$. First ignore the zero weights. For
$T_p=A_p b$ the [recurrence](NumberTheory/ValuationEquations/Composite.lean)
$R_0=0$, $R_{j+1}=R_j+N^{R_j}$ produces exactly $j$ indices at
$b=R_j$, one for each earlier record $r=R_i$ via $t=b-r$. This extends
the single-prime recurrence of [Emmons and Xiao, Lemma 19](https://cs.uwaterloo.ca/journals/JIS/VOL25/Xiao/xiao3.pdf#page=12).

Now let $m$ be the product of the zero-weight primes. These coordinates
require $t$ to be coprime to $m$. Among $mk$ earlier records at least
$k$ have the same residue modulo $m$. Choose $b$ one above that residue
modulo $m$. All those records pass the unit tests. Stop at the first
prefix with $k$ survivors, which exists because each step adds at most
one. The [congruence construction](NumberTheory/ValuationEquations/Congruent.lean)
lets us move $b$ arbitrarily far into its chosen residue class while
preserving exactly that prefix of levels. This proves
[the common-target result](NumberTheory/ValuationEquations/FiniteFamily.lean).

## Why one witness gives a dense set

Take $z\ne0$ with $v_p(z)=0$ for every $p\in S$, including primes
where $a_p=0$. Then
$D_p(zx)=zD_p(x)$. Thus multiplication by $z$ carries an entire fiber
bijectively to the fiber at the new scale. If $P$ is the product of the
primes in $S$, signed ratios of integers congruent to $1$ modulo $P$
are dense in the rationals. [Units.lean](Units.lean) proves this using
a grid with growing denominators. The [spectrum proof](ArithmeticDerivative/Partial/Rational/FiniteSpectrum.lean)
then transports each attained multiplicity.

For background, [Haukkanen, Merikoski and Tossavainen](https://cs.uwaterloo.ca/journals/JIS/VOL19/Tossavainen/tossa6.pdf#page=17)
asked about a bound for a single prime in Conjecture 27.
[Emmons and Xiao, Theorem 21 and Remark 22](https://cs.uwaterloo.ca/journals/JIS/VOL25/Xiao/xiao3.pdf#page=13)
already refute that bound. The line problem here prescribes finitely many outputs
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
#print axioms PartialMultiplicities.commonTarget
EOF
```

## Provenance and review

The 23 support modules come from the private `arithmetic-derivative`
research repository at `e4a656a28a3f3a86181d6a610532898c083cc99b`.
[Units.lean](Units.lean) supplies density and equivariance in place of
the broader `ArithmeticDerivative.Partial.Rational.Homogeneous` module.
It adapts the [grid argument](../shared/operators/Operators.lean)
for individual partial derivatives.

Gakuto Furuya directed the research. OpenAI Codex developed the
arguments and Lean proofs for this project and prepared the documentation.
See the [metadata](formalization.yaml) for sources, review status and theorem statements
and the [citation file](CITATION.cff) for attribution.
