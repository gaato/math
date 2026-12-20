# The largest rational fibers of the arithmetic derivative

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Metadata](formalization.yaml)

For all sufficiently large height cutoffs $N$, the targets **1 and −1**
have the most rational preimages, tied with each other and with no
other target. Remove both, and the largest remaining fiber has size
asymptotic to $N/(4\log N)$. Every eventual runner-up has the form
$\pm4/p^p$ for an odd prime $p$. The proof leaves open which of these
candidates win at each cutoff.

[Deza et al., Theorem 4](https://doi.org/10.22405/2226-8383-2025-26-3-96-112)
use rational preimages to describe solutions of $D(x)+ax=b$ when
the homogeneous equation has a nonzero solution. Here we count
preimages by height, uniformly over the target.

## How to count

Write $x=n/d$ in lowest terms with $d>0$ and set
$H(x)=\max(|n|,d)$. Both signs and zero are included, with $H(0)=1$.
For the ordinary arithmetic derivative $D$, put $L(k)=D(k)/k$ for
positive $k$ and $L(0)=0$. The rational extension is
$$
D_{\mathbb Q}(x)=x\big(L(|n|)-L(d)\big).
$$
Let $F_t(N)$ count the rational $x$ with $H(x)\le N$ and
$D_{\mathbb Q}(x)=t$. Call a target *active* if $t\ne0$ and
$D_{\mathbb Q}(t)=0$. We use the rational derivative of
[Ufnarovski and Åhlander](https://cs.uwaterloo.ca/journals/JIS/VOL6/Ufnarovski/ufnarovski.pdf#page=14).

## A bound uniform in the target

**`uniformEstimate`.** Write $t=a/b$ in lowest terms with $b>0$.
For each $B>0$, once $N$ is sufficiently large the following holds
simultaneously for **all** rational $t$.

$$
F_t(N)=
\begin{cases}
\pi(N/|a|)+R_t(N)&\text{if }t\text{ is active and }b\le N,\\
R_t(N)&\text{otherwise},
\end{cases}
\qquad 0\le R_t(N)\le N\exp(-B\sqrt{\log N}).
$$

Here $\pi(y)$ counts primes at most $y$. For active targets the product
rule gives $D_{\mathbb Q}(tp)=pD_{\mathbb Q}(t)+t=t$ at each prime $p$.
The main term counts these inputs under the sufficient height conditions
$|a|p\le N$ and $b\le N$. Cancellation can add further inputs to the
remainder. For example, $3(4/27)=4/9$ has height nine and derivative
$4/27$. It contributes to the remainder for $9\le N<27$ and to the main
term for $N\ge27$.

For $t=1$ the main term counts exactly the primes. The remainder includes
$-5/4$ from height five onward. It also includes the positive noninteger
$1945086/3125$ once $N\ge1945086$, the counterexample to Conjecture 12
formalized in [Doug Phillips's Palomar entry](https://palomar-registry.org/entry?id=PALOMAR-2026-11-28-000097&version=1).

**`fixedTarget`** uses the prime number theorem to give the following limits.

| $t$ | Limit of $F_t(N)\log N/N$ |
|---|---:|
| $\pm1$ | $1$ |
| $4/27$ | $1/4$ |
| $27/4$ | $1/27$ |
| $0$ or $2/3$ | $0$ |

**`possibleLimits`.** The set of positive limits is exactly
$\{1/a:a\in\mathbb N,\ a>0,\ a\mid D(a)\}$. Indeed, an active target
has coprime numerator and denominator with equal logarithmic derivative.
Their common slope must be integral. Conversely, if $a>1$ and $D(a)=ka$,
any prime $q>a$ makes $a/q^{qk}$ active. See
[Coefficients.lean](ArithmeticDerivative/RationalFibers/Coefficients.lean).

**`largestFibers` and `secondLargest`.** Only $\pm1$ have leading
coefficient one. The next possible numerator magnitude is four, with
slope one. Its denominator must be a single prime self-power coprime to
four. The [uniform bound](ArithmeticDerivative/RationalFibers/Asymptotic.lean)
controls even competitors chosen separately for each $N$.
[Largest.lean](ArithmeticDerivative/RationalFibers/Largest.lean) compares
them with 1 and $4/27$. Negating the input preserves height and
negates its derivative. Thus the counts at $1$ and $-1$ agree for every
$N$, while strict dominance over all other targets holds for sufficiently
large $N$.

## Where the uniformity comes from

**Denominators.** Take two positive reduced inputs $n/d,m/e$ in the
same fiber. If $j=v_p(d)>k=v_p(e)$, clearing the quotient rules gives
$$
D(n)d e^2+mD(e)d^2=D(m)e d^2+nD(d)e^2.
$$
The first three terms are divisible by $p^{j+2k}$. Since $p\nmid n$,
we obtain $p^j\mid D(d)$, or equivalently $p\mid j$. Thus the map
$$
d\longmapsto \prod_{p^j\parallel d,\ p\mid j}p^j
$$
is [injective on these denominators](ArithmeticDerivative/RationalFibers/Denominators.lean).
Where two exponents differ, the larger one survives. Every image divides
its own derivative. This gives a bound on the number of denominators
that is independent of $t$.

**Numerators.** For fixed $d$ write a positive numerator as $mp$ with
a prime $p$ and put $z=m/d$. The remaining equation
$pD_{\mathbb Q}(z)+z=t$ determines at most one $p$ unless $z=t$
and $t$ is active. The exceptional prime multiples are accounted for
in the main term when the fraction is reduced. A
[smooth-number estimate](NumberTheory/Counting/Smooth.lean) handles
numerators lacking a sufficiently large prime factor.

To see how the bounds combine, put $u=\sqrt{\log N}$. For any fixed
$B>0$ and all sufficiently large $N$, at most $e^u$ denominators occur
among positive inputs in a fiber. Each contributes at most
$Ne^{-(B+1)u}$ inputs outside the main term. Their product gives the
bound $Ne^{-Bu}$ uniformly in $t$. Applying this argument with $B+1$
in place of $B$ leaves room for both signs and the input zero.
The identity $D_{\mathbb Q}(-x)=-D_{\mathbb Q}(x)$ gives the
[estimate for both signs](ArithmeticDerivative/RationalFibers/Counting.lean).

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

[Challenge.lean](Challenge.lean) has 5 intentional `sorry` placeholders.
[Solution.lean](Solution.lean) proves the [selected statements](comparator.json).
To print the axioms of each proof, run the following after building.

```sh
lake env lean --stdin <<'EOF'
import Solution
#print axioms RationalDerivativeFibers.uniformEstimate
#print axioms RationalDerivativeFibers.fixedTarget
#print axioms RationalDerivativeFibers.possibleLimits
#print axioms RationalDerivativeFibers.largestFibers
#print axioms RationalDerivativeFibers.secondLargest
EOF
```

## Provenance and review

The 37 support modules come from the private `arithmetic-derivative`
research repository at `faeff78985afacd102bfb564ef83381270075e45`.

Gakuto Furuya directed the research. OpenAI Codex developed the
arguments and Lean proofs for this project and prepared the documentation.
See the [metadata](formalization.yaml) for sources, review status and theorem statements
and the [citation file](CITATION.cff) for attribution.
