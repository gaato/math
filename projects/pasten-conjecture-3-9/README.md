# Small prime weights for a nondegenerate arithmetic derivative

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Metadata](formalization.yaml)

How small can integer weights on primes be if a derivative must preserve
one sum $a+b=c$? Take coprime positive $a,b$ and write

$$
D_f(n)=\sum_{p\mid n}v_p(n)\frac np f(p),\qquad
W_f(a,b)=aD_f(b)-bD_f(a).
$$

Minimize $\max_p |f(p)|$ subject to
$D_f(a)+D_f(b)=D_f(c)$ and $W_f(a,b)\ne0$. Denote the minimum by
$E(a,b)$, with value $\infty$ if there are no such weights. The second
condition excludes a common proportional change on all three terms.
Weights outside the prime divisors of $abc$ can be set to zero.

For instance, $E(4,35)=1$. With weight one at each relevant prime,
$D_f(4)+D_f(35)=4+12=16=D_f(39)$ and $W_f(4,35)=-92$.

## Results

In the asymptotic statements exclude permutations of $(1,N,q)$ with $q$
prime. This is the exception in [Pasten's Small Derivatives Conjecture
3.9](https://arxiv.org/pdf/2106.16165#page=8). All logarithms are natural.

Write $R=\operatorname{rad}(abc)$. The question is how much a small
radical costs in the exponent of $c$. For each fixed $\varepsilon>0$,
the bounds below hold for all sufficiently large $c$ in the indicated
range. The threshold is uniform in $\delta\ge0$.

**When $R\ge c$, the weights can be chosen with
$E(a,b)<c^{1/2+\varepsilon}$ and nonzero Wronskian.** This follows
by setting $\delta=0$ in `transfer`. Only `abcSmallWeights` takes a
global abc bound as a hypothesis. All seven proofs use Mathlib and
the local modules.

* **`transfer`.** For a single triple with
  $\operatorname{rad}(abc)\ge c^{1-\delta}$, $\delta\ge0$, the bound
  is $E(a,b)<c^{1/2+\delta+\varepsilon}$. The same threshold works for
  every $\delta$ in this statement, so the loss may vary with the triple.
* **`halfTransfer`.** Under the same radical inequality,
  $E(a,b)<c^{1/2+\delta/2+\varepsilon}$ except possibly when the three
  terms in some order are $1,x,q^j$, with $q$ an odd prime, $j\ge2$,
  $x=q^j\pm1$ and $\operatorname{rad}(x)<q$. For instance, $1+8=9$
  is in this family. Membership alone does not imply failure.
  In the family $R=q\operatorname{rad}(x)<q^2\le c$, so it never
  occurs in the range $R\ge c$.
* **`halfTransferIff`.** The bound with loss $\delta/2$ holds uniformly
  for all admissible triples if and only if, for every fixed $j\ge2$
  and $\alpha>0$, both $\operatorname{rad}(q^j-1)$ and
  $\operatorname{rad}(q^j+1)$ are at least $q^{1-\alpha}$ for all
  sufficiently large odd primes $q$. Both implications use only the
  arithmetic of the triple and elementary estimates.
* **`abcSmallWeights`.** Suppose that for every $\eta>0$ all sufficiently
  large primitive sums satisfy $R\ge c^{1-\eta}$ (`AbcRadical`).
  Then $E(a,b)<c^{1/2+\varepsilon}$ on all admissible triples for
  sufficiently large $c$. The proof takes $\eta=\delta=\varepsilon/2$
  and applies `transfer` with tolerance $\varepsilon/2$.
  The conclusion for $0<\varepsilon<1/2$ gives the exponent required
  by Conjecture 3.9 under this assumption.
* **`pairMinimum`.** For primes $p,q$ satisfying $1+p^2=2q$,
  $E(1,p^2)=(p+1)/2$. The first four examples $p=3,5,11,19$ give
  $2,3,6,10$. Infinitude of these prime pairs would imply sharpness of
  the exponent $1/2$. The theorem establishes the minimum for each pair.

### What remains at a prime power?

The next two results describe the same exceptional family. One computes
the minimum for an individual triple. The other bounds how often the
half-loss estimate can fail, even if we choose a different $\delta$ for
each sum.

* **`powerMinimum`.** In the prime-power case above, put
  $c=\max(x,q^j)$. If $8\lfloor\log_2 c\rfloor\operatorname{rad}(x)\le q$,
  the minimum equals the [forced weight](#the-forced-weight-at-an-isolated-prime)
  at $q$, given by a gcd. We put the unit first since swapping $a,b$
  only negates the Wronskian. This covers any sufficiently large triple
  where the bound with half loss could fail for fixed $\varepsilon$.
* **`exceptionalCount`.** For fixed $\varepsilon>0$, count sums $c\le X$
  at which half loss fails for at least one admissible decomposition and
  one allowed $\delta$. For each $s\ge0$ with
  $s>\min\{1/4,1/2-2\varepsilon\}$ the count is $O_{\varepsilon,s}(X^s)$.
  For example $\varepsilon=1/100$ allows $s=0.26$, while
  $\varepsilon=1/5$ allows $s=1/8$.

## Comparison with earlier bounds

[Pasten, Theorem 2.8](https://arxiv.org/pdf/2106.16165#page=5)
obtains the exponent $1/2+\varepsilon$ for $a,b>1$ with a weaker
requirement that at least one derivative be nonzero. We require a nonzero
Wronskian. For this stronger requirement
[Pasten, Theorem 3.3](https://arxiv.org/pdf/2106.16165#page=6)
gives $E\ge c\log 2/(R\log c)$ when $(a,b)\ne(1,1)$.
Thus for $R=c^{1-\delta}\le c$ outside the exceptional family,

$$
\frac{c^\delta\log 2}{\log c}\le E(a,b)<c^{1/2+\delta/2+\varepsilon}.
$$

Here $\delta$ is the actual logarithmic deficit. An inequality
$R\ge c^{1-\delta}$ alone only suffices for the upper bound.

For $1<M<2$, suppose $c\le R^M$. Taking $\delta=1-1/M$ gives
the following strict thresholds for the exponent. The first row
assumes $c<R^M$ for all primitive sums, as in Pasten’s Conjecture 3.2.
The other two apply to one triple at a time.

| Estimate | Any exponent above | At $M=3/2$ |
|---|---|---|
| [Pasten, Theorem 4.5](https://arxiv.org/pdf/2106.16165#page=11) | $5/4-1/(2M)$ | $11/12$ |
| `transfer` | $3/2-1/M$ | $5/6$ |
| `halfTransfer` outside `ExceptionalPower` | $1-1/(2M)$ | $2/3$ |

The first row's $11/12$ is just the value of the formula. The universal
hypothesis fails at $M=3/2$: for $1+2\cdot3^7=7\cdot5^4=4375$,
we have $R=210$ and $R^3<c^2$. This example is compatible with a
bound that allows finitely many exceptions.

In the exceptional family, $q^j\le c\le(q\operatorname{rad}(x))^M<q^{2M}$
forces $j<2M$. For $1<M\le3/2$ only squares can remain.
For further bounds in terms of the radical, see [Laniewski and Müller, §4](https://arxiv.org/pdf/2610.26490#page=6).

The premise in `abcSmallWeights` allows arbitrarily small losses,
as in [Pasten, Conjecture 3.1](https://arxiv.org/pdf/2106.16165#page=6).
The fixed constant in that formulation can be absorbed for large $c$
by first taking a smaller loss. For each fixed $1<M<2$, discard the
finitely many exceptions to $c<R^M$ before applying the argument of
Theorem 4.5. Letting $M\downarrow1$ gives a limiting threshold of $3/4$.
Under the same asymptotic hypothesis, `abcSmallWeights` gives every
exponent above $1/2$. In the other direction,
[Pasten, Lemma 4.1](https://arxiv.org/pdf/2106.16165#page=9) shows
that an unconditional exponent $\alpha<1$ in Conjecture 3.9 would
imply an abc bound for every $M>1/(1-\alpha)$. The cited lower bound
and this converse are literature comparisons outside the Lean targets.

### Earlier statements of the exponents and the prime-pair minimum

[Uchida, proposed Theorem 8 and Corollary 8.1](https://doi.org/10.5281/zenodo.25123698)
proposes the two exponents in the last two rows above and the conditional
conclusion of `abcSmallWeights`. For the stronger exponent, Uchida treats
$a,b>1$ and unit summands where the odd member of the other two terms
has at least two distinct prime factors. Here `halfTransfer` also covers
an odd prime power $q^j$ when its neighbour $x$ has
$\operatorname{rad}(x)\ge q$. Both Lean estimates apply to individual
triples with a threshold uniform in $\delta$.

[Kravatskiy, Theorems 1 and 2](https://github.com/alexlegeartis/MathNotSlop/blob/cd1dddde55d62ca77e4db44d5c42317c497934fa/results/number-theory/pasten-small-arithmetic-derivatives/note.tex#L32-L55)
also gives the general exponent under an eventual radical bound and
the exact minimum $(p+1)/2$ in `pairMinimum`. In the same note,
[Kravatskiy uses Green and Sawhney's prime theorem](https://github.com/alexlegeartis/MathNotSlop/blob/cd1dddde55d62ca77e4db44d5c42317c497934fa/results/number-theory/pasten-small-arithmetic-derivatives/note.tex#L142-L151)
to rule out every exponent below $1/4$ unconditionally. This last
lower bound is outside the Lean results here.

### Relation to DkMath

[DkMath NOTE-012, §1](https://github.com/Deskuma/dkmath/blob/3aa62cded158ee6de606ff54cbe1998982a98a6d/lean/dk_math/docs/dev/ABC-GN-core-261211-v0/ASTRA-RESEARCH-NOTE012.md#L5)
already derives $E\ll_\varepsilon c^{1+\varepsilon}/\sqrt R$
on paper for $a,b>1$ and $R<c$. This gives the same exponent as
`halfTransfer` throughout that range after absorbing the constant.
Its Lean lemma
[`two_pivot_height`](https://github.com/Deskuma/dkmath/blob/3aa62cded158ee6de606ff54cbe1998982a98a6d/lean/dk_math/DkMath/ABC/ArithmeticHeight.lean#L70-L73)
allows a unit term and places no size restriction on $R$.
Both arguments use two unrestricted prime coordinates and control the
others by congruences. Our [count](ArithmeticDerivative/Pasten/Box.lean)
uses a separate implementation. We formalize the asymptotic bound,
include $R\ge c$ and isolate the obstruction when a summand is one.
The criterion, count and minimum above describe that remaining family.

## Counting the weights

Choose primes $p,q$ from distinct terms among $a,b,c$. Put $N=abc$,
$T=D(a)+D(b)+D(c)$ for the ordinary derivative, and

$$
S=\{r\mid N : r\text{ prime},\ r\ne p,q,\ r\nmid v_r(N)\},
\qquad M_S=\prod_{r\in S}r.
$$

Suppose no valid weights have norm at most $B$. Choose digits from
$0$ through $B$ at $p,q$, from $0$ through $\min(B+1,r)-1$ at
$r\in S$, and zero elsewhere. Record
$D_f(a)+D_f(b)-D_f(c)+BD(c)$, an integer in $[0,BT]$.

Two vectors with the same record have a difference $g$ preserving the
sum. Since its norm is at most $B$, the Wronskian must vanish. Thus
$D_g(x)/x$ has the same value on $a,b,c$. Its denominator divides both
$a$ and $b$, so this value is integral. Clearing the prime denominators
shows $r\mid v_r(N)g(r)$ for $r\in S$, hence $g(r)=0$ by the digit
range. Only $p,q$ remain. The third term now has derivative zero, so
all three derivatives vanish, forcing both remaining digits to agree.

This [injection](ArithmeticDerivative/Pasten/Box.lean) gives
$(B+1)^2\prod_{r\in S}\min(B+1,r)\le BT+1$. First take $B=T$ to
obtain finiteness, then $B=E-1$ to deduce $E^2\le T$ or $E M_S\le T$.

The same alternative follows from
[Kravatskiy's inequality (1)](https://github.com/alexlegeartis/MathNotSlop/blob/cd1dddde55d62ca77e4db44d5c42317c497934fa/results/number-theory/pasten-small-arithmetic-derivatives/note.tex#L57-L85).
Fixing $p,q$ in his minimum gives $E\le\max\{\sqrt J,J/M_S\}$,
where the covolume $J$ is at most the sum $T$ of the absolute coefficients.

## Passing to the exponent

Take $p=2$ and $q$ the least prime dividing either odd term. If both
odd terms exceed one, they have different least prime factors, so
$q^2\le\operatorname{rad}(N)$. Otherwise the nonunit odd term is
composite by the exception above and $q^2\le c$.

For the discarded primes put $Z=\prod_{r\mid N,\ r\mid v_r(N)} r$.
Then $\operatorname{rad}(N)\le 2q M_S Z$. For each positive integer
$k$, the [bound](ArithmeticDerivative/Pasten/Radical.lean)
$Z^k\le(k!)^kN$ follows by separating primes at most $k$ from larger
ones. The latter each occur in $N$ at least $k$ times.

With $N\le c^3$ and $T\le2c\log c$, the
[height estimate](ArithmeticDerivative/Pasten/Height.lean) gives

$$
\log E\le(1/2+\delta+3/k)\log c+\log(4k!\log c).
$$

Choose $k$ large in terms of $\varepsilon$, then take $c$ large to
absorb the last term. For `abcSmallWeights` take the maximum of the
threshold here and the threshold in the abc hypothesis, each with
loss $\varepsilon/2$.

## When can the loss be halved?

Keep the factor $q$ in the second branch of the count. Then
$ER\le 2qTZ$. If $q^2\le R$, we have $E\le 2TZ/\sqrt R$ and obtain
the [half loss](ArithmeticDerivative/Pasten/HalfLoss.lean). Otherwise
the odd terms together cannot have two distinct prime factors, since
each would be at least $q$. They must be $1$ and $q^j$. This leaves
an even neighbour $x$ with $R=q\operatorname{rad}(x)<q^2$.

For these triples, additivity and nondegeneracy imply
$D_f(x)=D_f(q^j)=jq^{j-1}f(q)\ne0$. Since
$x\mid\operatorname{rad}(x)D_f(x)$ and $q\nmid x$, the
[lower bound](ArithmeticDerivative/Pasten/Neighbours.lean) is

$$
E\ge\frac{x}{j\operatorname{rad}(x)}.
$$

Suppose the uniform half-loss assertion holds. Here $R<q^2\le c$,
so take $\delta=1-\log R/\log c$. The two estimates for $E$ give
$q\le4j^2c^{2\varepsilon}\operatorname{rad}(x)$ using $c\le2x$.
For fixed $j$, taking $\varepsilon$ small enough gives the required
bound on both neighbours. If $\operatorname{rad}(x)\ge q$ it already holds.

Conversely, the [fixed-exponent bounds](ArithmeticDerivative/Pasten/FixedPowers.lean)
give $q\le\operatorname{rad}(x)c^\eta$ for any $\eta>0$ and all
sufficiently large $c$, uniformly in $j$. Indeed $j\ge1/\eta$ gives
$q\le c^\eta$ directly. Only finitely many exponents remain.
Thus $q^2\le R c^\eta$, costing only an extra $\eta/2$ in the
exponent, which can be absorbed in $\varepsilon$.

## The remaining prime powers

### The forced weight at an isolated prime

For $x=q^j\pm1$ write $e_p=v_p(x)$ and put

$$
 A=j q^{j-1},\qquad
 g=\gcd_{p\mid x}\left(e_p\frac{x}{p}\right),\qquad
 d=\frac{g}{\gcd(g,A)}.
$$

The [possible values](ArithmeticDerivative/Pasten/Content.lean) of
$D_f(x)$ are the multiples of $g$. Since $D_f(x)=A f(q)\ne0$, we
must have $d\mid f(q)$ and hence $E\ge d$.

For $c=q^j$ this lower bound is [Laniewski and Müller, Proposition 5.2,
equation (5.5)](https://arxiv.org/pdf/2610.26490v1#page=7).
Their minimum in (5.4) concerns the magnitude of the derivative,
whereas $E$ measures the largest absolute prime weight.
[Uchida, Supplementary Lemma 8A](https://doi.org/10.5281/zenodo.25123698) gives a related lower bound
for either placement of the prime power. The next step in `powerMinimum`
is to attain $E=d$ under the stated size condition for either placement.

Start with $f(q)=d$ and any solution to $D_f(x)=Ad$. For each odd
prime $p\mid x$, [reduce](ArithmeticDerivative/Pasten/Reduction.lean)
$f(p)$ modulo $e_2p$ to have magnitude at most $e_2p/2$. The change
in the derivative is a multiple of $P=e_2 x/2$, so adjusting $f(2)$
restores the equation. Each reduced odd term has magnitude at most
$Pe_p$, hence $|f(2)|\le Ad/P+\sum_{p\mid x,\ p>2} e_p$.

If $8\lfloor\log_2 c\rfloor\operatorname{rad}(x)\le q$, the
[estimates](ArithmeticDerivative/Pasten/Imbalance.lean) give $d\ge4q$,
$2A\le P$ and $\sum e_p\le\lfloor\log_2 c\rfloor$. Thus every weight
has magnitude at most $d$ and $E=d$.

Sometimes the same minimum holds well below this sufficient threshold.
For $239^2+1=2\cdot13^4$ the equation is
$13^3(13 f(2)+8f(13))=478 f(239)$. Hence $13^3\mid f(239)$ and
$(f(2),f(13),f(239))=(38,-2,2197)$ gives $E(1,57121)=2197$.

### Counting possible failures

Fix $0<\eta<2\varepsilon$. Whenever $q\le c^\eta\operatorname{rad}(x)$,
the [same count](ArithmeticDerivative/Pasten/Criterion.lean) loses
at most $\eta/2$ in the exponent, leaving room for the other factors.
Thus a failure at large $c$ forces $q>c^\eta\operatorname{rad}(x)$,
which puts it in the exact range above. Since $q^2\le c$, this also
implies $\operatorname{rad}(x)<c^{1/2-\eta}$ with $x=c$ or $c-1$.

Given $s>1/2-2\varepsilon$, choose $\eta$ so that
$\sigma=s-(1/2-\eta)>0$. Then
$c^{-s}\le1/(\operatorname{rad}(x)x^\sigma)$. Summed over all positive
$x$, the [right side](NumberTheory/Counting/Radicals.lean) has a finite
sum since its Euler factors are $1+1/(p(p^\sigma-1))$. Each $x$ accounts
for at most two sums $c$, so the [exceptional series](ArithmeticDerivative/Pasten/ExceptionalSums.lean)
converges. For $s\ge0$ each term with $c\le X$ is at least $X^{-s}$,
giving the bound for this range of $s$.

The neighbouring powers also give a bound independent of the tolerance
in the exponent. Count distinct $c=\max(x,q^j)\le X$ with $j\ge2$,
$x=q^j\pm1$ and $\operatorname{rad}(x)<q$. Even allowing composite
bases $q\ge2$, [the count](NumberTheory/Counting/PowerNeighbours/Quarter.lean)
is $O_s(X^s)$ for each $s>1/4$.

To see the fourth root, set $K=\lceil X^{1/4}\rceil$. We may absorb
both the maximum divisor count up to $K^4$ and the sum of reciprocal
radicals up to $K^4$ into an arbitrarily small power of $X$.
The first estimate is the [divisor bound](NumberTheory/DivisorBound.lean).
The second follows from the same Euler product as above.
For $j\ge4$ one has $q\le K$. Each of
[$q^2-1,q^3-1,q^3+1$](NumberTheory/Counting/PowerNeighbours/Split.lean)
factors into two increasing functions of $q$ with gcd at most three.
One factor has radical at most $2K$, so the sum of reciprocal radicals
bounds the number of choices for it.

For $x=q^2+1$, write $x=de$ with $d=\operatorname{rad}(x)$.
Put $h=\operatorname{rad}(e)$, $d=hu$, $e=hB$ and $t=\operatorname{rad}(B)$.
Then $d<q$ implies $u<B$. There are [three cases](NumberTheory/Counting/PowerNeighbours/Layers.lean).

1. If $Bt<K$, the squarefree part of $x=uBh^2$ is at most $ut<K$.
   For each squarefree part $r$, the equation $q^2+1=rk^2$ has
   [at most one $k$ per dyadic interval](NumberTheory/Counting/PowerNeighbours/Pell.lean).
2. If $t\le K\le Bt$, then $m=t^2B$ divides $x$, with
   $\operatorname{rad}(m)=t$ and $m\ge Kt$.
   The number of [roots of $-1$ modulo $m$](NumberTheory/Counting/PowerNeighbours/Moduli.lean)
   up to $K^2$ is at most $3K\tau(m)/t$. Summing this over $m$
   uses the two estimates above.
3. If $t>K$, then $t^3\mid x$. Factor
   [$q+i=wz^3$ in the Gaussian integers](NumberTheory/Counting/PowerNeighbours/Gaussian.lean)
   with $N(z)\ge t$ and $N(w)\le K$, where $N$ is the squared modulus.
   For fixed $w$, two such bases $z,v$ in the same octant would satisfy
   $z\bar v=U+iV$ with $|V|\le|U|$. The corresponding values of $q$
   differ in absolute value by $N(w)|V|(3U^2-V^2)$.
   If nonzero, this is at least $N(z)N(v)>K^2$.
   Thus the [eight octants](NumberTheory/Counting/PowerNeighbours/Cubes.lean)
   and at most $9K$ choices of $w$ give at most $72K$ values of $q$.

Combining the two counts gives the smaller exponent threshold in
`exceptionalCount`. This count does not assume abc. Under `AbcRadical`,
`abcSmallWeights` would leave only finitely many failures for each
fixed tolerance because $\delta\ge0$.

For a related treatment of small radicals of quadratic and cubic values,
[Saito, §§2–4](https://doi.org/10.5281/zenodo.21942580) also separates
large cube divisors and uses uniform bounds for cubic equations.
For $q^2+1$ the octant argument above proves the required estimate directly.

## Why the minimum on prime pairs is exact

The equation reduces to $2p f(p)=qf(2)+2f(q)$ with $f(p)\ne0$.
The weights $(f(2),f(p),f(q))=(2,(p+1)/2,(p-1)/2)$ work.
Conversely $f(2)$ is even. If zero, the norm is at least $p$.
Otherwise $q\le(p+1)\max_r |f(r)|$, so rounding up proves the
[matching lower bound](ArithmeticDerivative/Pasten/PrimePairs.lean).

## Verification

With Elan installed, run these commands from this directory.

```sh
lake exe cache get
lake build
```

In a separate fresh copy without `.lake`, run `lake comparator`
as an unprivileged user on Linux with Bubblewrap. It builds dependencies
from source. No sibling package is needed.

[Challenge.lean](Challenge.lean) has 7 intentional `sorry` placeholders.
[Solution.lean](Solution.lean) proves the [selected statements](comparator.json).
To print the axioms of each proof, run the following after building.

```sh
lake env lean --stdin <<'EOF'
import Solution
#print axioms PastenBounds.transfer
#print axioms PastenBounds.halfTransfer
#print axioms PastenBounds.halfTransferIff
#print axioms PastenBounds.powerMinimum
#print axioms PastenBounds.exceptionalCount
#print axioms PastenBounds.abcSmallWeights
#print axioms PastenBounds.pairMinimum
EOF
```

## Provenance and review

The 34 support modules come from the private `arithmetic-derivative`
research repository at `14cb310005febe9d40ba764621b1b3da88ef1b75`.
This project retains six results from the
[earlier version](https://github.com/gaato/math/tree/e49de8c3bfb2aa850245f597e758a5d4c3ba8bc7/projects/pasten-conjecture-3-9)
and replaces its ATG-dependent `smallWeights` with a conditional
deduction from `transfer`. The earlier version supplies the radical
bound internally. The present one states it as a hypothesis.

Gakuto Furuya directed the research. OpenAI Codex developed the
arguments and Lean proofs for this project and prepared the documentation.
See the [metadata](formalization.yaml) for sources, review status and theorem statements
and the [citation file](CITATION.cff) for attribution.
