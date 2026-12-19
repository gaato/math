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

The first two statements exclude permutations of $(1,N,q)$ with $q$
prime. This is the exception in [Pasten's Small Derivatives Conjecture
3.9](https://arxiv.org/pdf/2106.16165#page=8). All logarithms are natural.

* **`smallWeights`.** For every $\varepsilon>0$ and all sufficiently
  large $c$, one has $E(a,b)<c^{1/2+\varepsilon}$. The threshold depends
  only on $\varepsilon$. This proof uses the radical bound from
  [OpenAI’s Lean formalization of the abc conjecture](../shared/atg/).
* **`transfer`.** For a single triple with
  $\operatorname{rad}(abc)\ge c^{1-\delta}$, $\delta\ge0$, the bound
  is $E(a,b)<c^{1/2+\delta+\varepsilon}$. The same threshold works for
  every $\delta$ in this statement, so the loss may vary with the triple.
* **`pairMinimum`.** For primes $p,q$ satisfying $1+p^2=2q$,
  $E(1,p^2)=(p+1)/2$. The first four examples $p=3,5,11,19$ give
  $2,3,6,10$. Infinitude of these prime pairs would imply sharpness of
  the exponent $1/2$. The theorem establishes the minimum for each pair.

[Pasten, Theorem 4.5](https://arxiv.org/pdf/2106.16165#page=11)
obtains exponents above $1-(2-M)/(4M)$ from an abc bound with
$1<M<2$. See also [Laniewski and Müller, Section 4](https://arxiv.org/pdf/2610.26490#page=6).
Under $c\le\operatorname{rad}(abc)^M$, `transfer` takes
$\delta=1-1/M$ and gives exponents above $3/2-1/M$. For $M=3/2$ these
two thresholds are $11/12$ and $5/6$ respectively. Both are strict.

[DkMath NOTE-012, §1](https://github.com/Deskuma/dkmath/blob/3aa62cded158ee6de606ff54cbe1998982a98a6d/lean/dk_math/docs/dev/ABC-GN-core-261211-v0/ASTRA-RESEARCH-NOTE012.md#L5)
formalizes a related finite counting lemma in Lean. For $a,b>1$ and
$R=\operatorname{rad}(abc)<c$, the note derives on paper
$E(a,b)\ll_\varepsilon c^{1+\varepsilon}/\sqrt R$.
When $R\ge c^{1-\delta}$ in this range, the exponent loss is
$\delta/2$ instead of the $\delta$ in `transfer`. Our formalized
estimate also covers $R\ge c$ and admissible triples with a summand of one.

The proof of [`transfer`](ArithmeticDerivative/Pasten/Height.lean) uses
only the radical inequality for the given triple. Although `smallWeights`
also implies its conclusion by monotonicity in the exponent, the counting
argument below works independently of the abc estimate.

Conversely, [Pasten, Lemma 4.1](https://arxiv.org/pdf/2106.16165#page=9)
shows that an exponent $\eta<1$ in Conjecture 3.9 gives the abc
inequality for every $M>1/(1-\eta)$. For any $M>2$, choose
$0<\varepsilon<1/2-1/M$ and put $\eta=1/2+\varepsilon$.
Thus `smallWeights` implies the abc inequality for each $M>2$.
This implication is an informal consequence outside the Lean comparison.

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
absorb the last term. For `smallWeights` the
[radical estimate](DerivativeATG/Radical.lean) supplies arbitrarily
small positive $\delta$ via the [shared formal proof](../shared/atg/).
The other two comparison targets require no such estimate.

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

Keep the [shared ATG library](../shared/atg/) in the same checkout.
On Linux with Bash, jq and Bubblewrap, run `../shared/compare.sh`
as a regular user in this directory. The script builds and exports
from the trusted local checkout and compares the exports in Lake's
sandbox. The default `lake comparator` build sandbox cannot read a
sibling directory. See the [comparison procedure](../shared/atg/#local-comparison).

[Challenge.lean](Challenge.lean) has 3 intentional `sorry` placeholders.
[Solution.lean](Solution.lean) proves the [selected statements](comparator.json).
To print the axioms of each proof, run the following after building.

```sh
lake env lean --stdin <<'EOF'
import Solution
#print axioms PastenBounds.transfer
#print axioms PastenBounds.smallWeights
#print axioms PastenBounds.pairMinimum
EOF
```

## Provenance and review

The 14 support modules come from the private `arithmetic-derivative`
research repository at `faeff78985afacd102bfb564ef83381270075e45`.
Only `smallWeights` uses the radical bound from OpenAI's Lean development.
The [shared package](../shared/atg/#source-and-scope) records the
upstream revision, license and porting changes.

Gakuto Furuya directed the research. OpenAI Codex developed the
arguments and Lean proofs for this project and prepared the documentation.
See the [metadata](formalization.yaml) for sources, review status and theorem statements
and the [citation file](CITATION.cff) for attribution.
