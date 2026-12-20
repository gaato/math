# Recovering a shift from arithmetic derivative correlations

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Metadata](formalization.yaml)

Write $D$ for the ordinary arithmetic derivative and put
$L(n)=D(n)/n=\sum_{p\mid n} v_p(n)/p$ for $n\ge1$.
Can one recover an unknown nonnegative integer $h$ from
$$
C(h)=\lim_{N\to\infty}\frac{1}{N}\sum_{n=1}^N L(n)L(n+h)?
$$

**Yes.** Exact knowledge of $C(h)$ determines $h$. If $0\le h\le M$,
even an error below $3/(16M^8)$ suffices for $M\ge1$. Without an upper
bound on $h$, every positive tolerance admits arbitrarily large
alternatives. For example, $C(2)-C(1)=3/8$, while $C(3)-C(1)=2/27$.

## Recovery from finitely many samples

Write $S(h,N)$ for the unnormalized sum and
$B=\sum_{p\ \mathrm{prime}}1/(p\log p)$. The series converges.
Given $S(h,N)/N$, select the closest $C(a)$ among the allowed shifts.
The two [bounds](Challenge.lean) below guarantee a unique answer.

| Allowed shifts through $M$ | Minimum separation guaranteed by `separation` | Sufficient sample size in `finiteRecovery` |
|---|---|---|
| All nonnegative integers | $3/(8M^8)$ | $N>48 M^8 B^2(4+\log(N+M))^2$ |
| Prime powers $p^j$ with $j\ge1$ | $2/M^4$ | $N>9 M^4 B^2(4+\log(N+M))^2$ |

For unrestricted shifts, `separation` and the prime pairs from
`primeSpacing` give, for all sufficiently large $M$,
$$
\frac{3}{8M^8}\le \min_{0\le a<b\le M}|C(a)-C(b)|
  <\frac{256\log M}{M^4}.
$$
These bounds leave the optimal exponent between $4$ and $8$.
For prime powers the fourth power has a precise interpretation.

* **`primeSpacing`** gives two primes $M/2<p<q\le M$ with
  $|C(p)-C(q)|<256\log M/M^4$ for every sufficiently large $M$.
  Eventually every closest pair among the prime powers consists of primes.
* **`powerLimits`** characterizes the finite limits of
  $b^4|C(a)-C(b)|$ for prime powers $a<b$ with $b\to\infty$.
  They are exactly $3d$ for positive integers $d$ such that $p$ and
  $p+d$ are both prime for infinitely many $p$. The primes need not be
  consecutive. In particular, $6$ occurs if and only if there are
  infinitely many twin primes. This equivalence leaves their infinitude open.

[Polymath, Theorem 1.4(i)](https://arxiv.org/pdf/1407.4897#page=2)
gives infinitely many consecutive prime gaps of size at most $246$.
Some even gap $2\le d\le246$ must therefore recur infinitely often.
Thus at least one limit in $[6,738]$ exists. This consequence of
`powerLimits` and the bounded gaps theorem is outside the Lean proof.

## Limits and error terms

* **`identifies`.** The limit exists for every $h\ge0$, and $C$ is
  injective on the nonnegative integers.
* **`increment`.** For a prime $p$ and a positive shift $h$,
  $$C(ph)-C(h)=\frac{p+1}{(p-1)p^{v_p(h)+3}}.$$
* **`approximatePeriods`.** For each $\varepsilon>0$ a single modulus
  $m>0$ gives $|C(a)-C(b)|<\varepsilon$ whenever $a\equiv b\bmod m$.
  For each $a$ and cutoff $B$ there is a $b>B$ with
  $0<|C(a)-C(b)|<\varepsilon$.
* **`movingShifts`.** Whenever $N+h(N)\le N^k$ eventually for a fixed
  natural $k$, the error $S(h(N),N)-N C(h(N))$ is $O((\log N)^2)$.
  In particular the difference of the corresponding averages tends
  to zero.
* **`sharpError`.** For every fixed shift, including zero, that error
  is $O((\log N)^2)$ and fails to be $o((\log N)^2)$.

[Haukkanen, Merikoski and Tossavainen (2020)](https://www.mathos.hr/mc/index.php/mc/article/view/3206)
study partial sums associated with the arithmetic derivative. The
observable here is a product at two inputs separated by the same shift
throughout each sum.

## How the correlation records a shift

Expand $L(n)$ as a sum of $1/p$ over prime powers $p^j\mid n$, $j\ge1$.
For $r=p^j$, $s=q^k$ let $g=\gcd(r,s)$, $\ell=\operatorname{lcm}(r,s)$.
The tests $r\mid n$ and $s\mid n+h$ select one residue class modulo
$\ell$ when $g\mid h$, and none otherwise. This gives the convergent sum
$$
C(h)=\sum_{p,q}\sum_{j,k\ge1}\frac{\mathbf 1_{g\mid h}}{pq\ell}.
$$

Only terms with $p=q$ can change when $h$ changes. Replacing a positive
shift by $ph$ adds precisely the terms with gcd $p^{v_p(h)+1}$.
Summing two geometric series and counting their diagonal once gives the
[increment](NumberTheory/Correlations/Increments.lean).

In particular two positive shifts can be compared by rational arithmetic.
For $T_p(e)=(p+1)/((p-1)^2p^{e+2})$,
$$
C(h)-C(1)=\sum_{p\mid h}\big(T_p(0)-T_p(v_p(h))\big).
$$
Cancel equal exponents for two shifts. At the largest prime $q$ left,
one summand has strictly more factors of $q$ in its reduced denominator
than all others. Smaller primes contribute denominators free of $q$.
Clearing denominators and reducing modulo $q$ proves
[injectivity](NumberTheory/Correlations/Identification.lean).
Shift zero is the strict maximum because every positive integer divides
zero and the coefficient increases strictly under proper divisibility.

## Why a bounded search works

For $h>0$, summing the increments at $p^e\parallel h$ leaves a
denominator dividing $(p-1)p^{e+2}\le p^{4e}$. Hence $C(h)-C(1)$
has denominator at most $h^4$. Two distinct such rationals with
$h\le M$ differ by at least $M^{-8}$. To compare with shift zero,
take the first power of two missing from $h$. Its contribution alone is
$3/(8\cdot 2^{v_2(h)})\ge3/(8M)$. The [separation proof](NumberTheory/Correlations/Separation.lean)
combines these cases.

For prime powers one can compare the [individual increments](NumberTheory/Correlations/PowerSpacing.lean)
directly. If one of the two prime powers is composite, their distance
is at least [$1/(8M^3)$](NumberTheory/Correlations/CompositePowers.lean).
In contrast the [prime number theorem and pigeonhole principle](NumberTheory/Correlations/PrimeSpacing.lean)
put two prime shifts within $256\log M/M^4$ of each other in correlation.
Indeed there are order $M/\log M$ primes in $(M/2,M]$ and their increments
lie in an interval of length $O(M^{-3})$.

For primes $p<q$, the scaled difference $q^4(C(p)-C(q))$ is at least
$3(q-p)$ and [tends to $3d$](NumberTheory/Correlations/PrimeGaps.lean)
when $q=p+d$ with $d$ fixed and $p\to\infty$. A convergent sequence of
scaled gaps between prime powers must eventually use primes, and its
prime differences stay bounded. Passing to a constant difference on a
subsequence proves the [classification](NumberTheory/Correlations/PowerLimits.lean).

## Controlling the errors

Truncate both prime powers at $M$. The resulting coefficient is periodic
modulo $M!$. The [uniform tail bound](NumberTheory/Correlations/Pairs.lean)
is $O((1+\log M)^2/M)$, giving [common approximate periods](NumberTheory/Correlations/Periods.lean).
For $M=N+h$ every term of the finite sum is present. Counting a residue
class incurs an error at most one, and the sum of the weights $1/p$ over
$p^j\le M$ is at most $(\log M)\sum_p 1/(p\log p)$. This proves the
[finite error estimate](ArithmeticDerivative/Summatory/Correlation.lean)
$
|S(h,N)-NC(h)|\le 9B^2(4+\log(N+h))^2,\qquad N\ge1.
$
After division by $N$, the sample bounds above make this error less than
half the corresponding separation. In particular, the finite sums
themselves are injective throughout the first search range.

For sharpness choose $2^k\le n\le6^k$ with $2^k\mid n$ and $3^k\mid n+h$.
The summand at $n$ is at least $k^2/6$. The change in the main term
from $n-1$ to $n$ is just $C(h)$. Comparing the errors at these two
cutoffs rules out a smaller order. See [Peaks.lean](ArithmeticDerivative/Summatory/Peaks.lean).

### Fixed and moving shifts in the literature

Write $L(n)=\sum_{d\mid n}f(d)$ with $f(p^j)=1/p$ for primes $p$ and
$j\ge1$, and $f(d)=0$ otherwise. See
[En-naoui, equation (25)](https://arxiv.org/pdf/2305.09445#page=14).
Then
$$
\sum_{d\le X}|f(d)|\le \log X\sum_p\frac{1}{p\log p}=O(\log X).
$$
For fixed $h>0$, the divisor-sum estimate of
[Balasubramanian and Giri, Theorem 1 and Remark 1](https://arxiv.org/pdf/1408.3394#page=2)
gives the same main term and an $O_h((\log N)^2)$ upper bound.
Take both base functions equal to one and both divisor weights equal to
$f$. The progression error is bounded, and multiplicativity is needed
only for the Euler product. Shifting the summation endpoint to $N+h$
changes the main term by a constant for fixed $h$.
This gives the existence of the limit for each fixed positive shift.
Recovering the shift from that limit requires the injectivity argument above.

[Balasubramanian, Giri and Srivastav, Theorem A and Theorem 2.2](https://arxiv.org/pdf/1511.02221#page=1)
distinguish fixed shifts from uniform estimates. The power decay required
by Theorem 2.2 fails here since $f(2^j)=1/2$ for every $j\ge1$.
The direct estimate here allows polynomially growing shifts. For fixed
shifts, including zero, the lower bound shows why the squared logarithm
cannot be replaced by a smaller order.

In the Erdős–Kátai line of work,
[Mauclaire (1999), §II](https://matwbn.icm.edu.pl/ksiazki/aa/aa91/aa9134.pdf)
studies what the differences $F(an+b)-G(n)$ tell us about two additive
functions. Here we fix $L$ and ask what its correlation tells us about $h$.

For background on sums of additive functions at shifted arguments,
see Elliott's [1980 paper](https://doi.org/10.1112/jlms/s2-22.1.25)
and [1994 memoir](https://doi.org/10.1090/memo/0538).

### A Ramanujan expansion of the limit

The double sum above also gives a short derivation outside Lean.
Let $c_r(h)$ be the sum of $\zeta^h$ over primitive $r$th roots of unity.
Grouping all $g$th roots by order gives
$\sum_{r\mid g}c_r(h)=g\mathbf 1_{g\mid h}$.
For $g=\gcd(d,e)$ this rewrites the correlation as
$$
C(h)=\sum_{d,e\ge1}\frac{f(d)f(e)}{de}\sum_{r\mid g}c_r(h).
$$
Since $\sum_{r\mid g}|c_r(h)|\le\sum_{r\mid g}\varphi(r)=g$ and $f\ge0$,
the sum of absolute values is at most $C(0)<\infty$. Summing first over
the multiples of $r$ gives
$$
C(h)=\sum_{r\ge1}\widehat L(r)^2c_r(h),\qquad
\widehat L(r)=\sum_{r\mid d}\frac{f(d)}d.
$$
This is the main term per sample in
[Coppola, Murty and Saha, Theorem 1](https://arxiv.org/pdf/1612.03136#page=3).
For $r>1$ the coefficient vanishes unless $r$ is a prime power.
For $k\ge1$ the geometric series gives
$\widehat L(p^k)=1/(p^k(p-1))$. In particular $\widehat L(2^k)=2^{-k}$,
so the theorem's hypothesis $\widehat L(r)=O(r^{-1-\delta})$ fails for
every $\delta>0$.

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

[Challenge.lean](Challenge.lean) has 9 intentional `sorry` placeholders.
[Solution.lean](Solution.lean) proves the [selected statements](comparator.json).
To print the axioms of each proof, run the following after building.

```sh
lake env lean --stdin <<'EOF'
import Solution
#print axioms ShiftCorrelations.identifies
#print axioms ShiftCorrelations.increment
#print axioms ShiftCorrelations.approximatePeriods
#print axioms ShiftCorrelations.separation
#print axioms ShiftCorrelations.finiteRecovery
#print axioms ShiftCorrelations.primeSpacing
#print axioms ShiftCorrelations.powerLimits
#print axioms ShiftCorrelations.movingShifts
#print axioms ShiftCorrelations.sharpError
EOF
```

## Provenance and review

The 26 support modules come from the private `arithmetic-derivative`
research repository at `e4a656a28a3f3a86181d6a610532898c083cc99b`.

Gakuto Furuya directed the research. OpenAI Codex developed the
arguments and Lean proofs for this project and prepared the documentation.
See the [metadata](formalization.yaml) for sources, review status and theorem statements
and the [citation file](CITATION.cff) for attribution.
