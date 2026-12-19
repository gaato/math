# Counting collision ratios and the gaps between successful indices

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Metadata](formalization.yaml)

With unrestricted gaps and positive outputs, only logarithmically many
indices work up to $X$ at tolerance $H/n$, where $H=1/\log4$.
Doubling the tolerance gives order $\sqrt X$.
The ratio of the count to $\sqrt X$ continues to oscillate as $X$ grows.
Even scaling the gaps between successful indices by their sample mean
fails to produce a limiting distribution.

## The indices

Use the ordinary arithmetic derivative $D$, with $D(p)=1$ at primes.
Write $L(n)=D(n)/n$ and $R(n)=L(n)/\log n$. Fix positive $m$ and
nonnegative $K$, both integers. An index $n>K+1$ succeeds if for
**every** $r\in[0,H]$ there is a positive multiple $c$ of $m$ with

$$
D(cn)=D(c(n+1))>Kc(n+1),\qquad
\max\{|R(cn)-r|,|R(c(n+1))-r|\}<a/n.
$$

The multiplier $c$ may depend on $r$. It divides the common output
automatically, as recorded in `Hit`. Let $N_a(X)$ count successful
indices $n\le X$, counting each ratio $(n+1)/n$ once.
The [fixed-ratio project](../collision-ratio-accuracy/) gives the
criterion at a single index.

## Three regimes

| Coefficient | Eventual behaviour for fixed $m,K$ |
|---|---|
| $a<H$ | The count becomes constant. |
| $a=H$ | For $m$ a power of two, the count is $\lfloor\log_2 X\rfloor$ plus a constant. Otherwise it becomes constant. |
| $a>H$ | The count has order $X^{1-H/a}$ with a nonconstant periodic factor in $\log X$. |

**`threshold`** characterizes when arbitrarily large successes exist.
**`boundary`** gives the offset for powers of two. For $m=1,K=0$
and $X\ge8$ the formula is exactly $\lfloor\log_2 X\rfloor-2$.
The missing exponents are 1 and 3.

### The periodic factor

Suppose $a>H$. Round each prime exponent in $m$ up to a multiple of that
prime, giving $M$. Put
$$
C=\log M-(\log4)L(M),\quad \rho=e^{-C},\quad
\theta=H/a,\quad \beta=1-\theta,\quad B=2^{1/\theta}.
$$
For example, $\rho=1$ when $m$ is a power of two and $\rho=4/27$
when $m=3$.

**`periodicCount`.** A single positive continuously differentiable
function $W_a$ on $(0,\infty)$ works for all $m,K$ and satisfies
$$
\frac{N_a(X)}{X^\beta}=\rho^\theta W_a(X/\rho)+o(1),
\qquad W_a(Bt)=W_a(t).
$$
It varies in every neighbourhood of 1. **`clusterInterval`** gives a
nondegenerate compact interval of subsequential limits. Changing $m$
multiplies both endpoints by the same factor $\rho^\theta$ relative
to $m=1$. The endpoints are independent of $K$.

## Distances between successful indices

Assume $a>H$ throughout this section.
List the successes in $(X,2X]$ as $n_1<\cdots<n_s$. The distances in
this section are $n_{j+1}-n_j$. In the original collision the input
gap is $c$, which can be much larger.

**`spacing`.** If the integer radius $h_X$ is $o(X^\theta)$, the
proportion of these indices with another success in the block within
$h_X$ tends to zero. If $h_X/X^\theta\to\infty$, the proportion
without such a neighbour tends to zero.

**`gapLimit`.** For any eventually positive sequence $w_X$, consider
$$
\frac1{s-1}\sum_{j=1}^{s-1} f\left(\frac{n_{j+1}-n_j}{w_X}\right).
$$
This converges for every continuous $f:\mathbb R\to[0,1]$ exactly when
$X^\theta/w_X\to0$. In that case its limit is $f(0)$. Thus no such
scaling gives a nondegenerate limiting distribution.
**`meanGaps`** gives a continuous test function for which convergence
fails with $w_X=(n_s-n_1)/(s-1)$.

Here is a finite illustration for $a=2H$, $m=1$, $K=0$. The table
uses the single-index criterion. The seven comparison targets concern
the theorems above.

| $X$ | Successes in $(X,2X]$ | Most frequent gap | Occurrences | Gap divided by $\sqrt X$ |
|---:|---:|---:|---:|---:|
| $2^{18}$ | 450 | 512 | 184 | $1$ |
| $2^{19}$ | 637 | 1024 | 248 | $\sqrt2$ |
| $2^{20}$ | 888 | 1024 | 369 | $1$ |

## Proof guide

1. **Reduce to one inequality.** For large $n$, the
   [endpoint criterion](ArithmeticDerivative/Concentration/Inverse/Criterion.lean)
   tests $H$ using the least admissible gap $M4^{d-L(M)}$,
   $d=D(n)-D(n+1)$. It gives
   $$(\theta n-1)[H(\log(n+1)+C)-L(n+1)]<n[L(n)-L(n+1)].$$
   The odd member of the pair has rate at most $1/\log27$, leaving
   enough room to meet the output condition and reach the other endpoint.
2. **Group by powers of two.** Write $n=2^k u$ with $u$ odd.
   The function $V(u)=4^{L(u)}$ satisfies $V(2u)=2V(u)$, while
   its [second moment on the odd integers](ArithmeticDerivative/Concentration/Inverse/Moment.lean)
   is bounded on average. Truncating odd prime powers makes the remaining
   sums periodic. Multiplication by $2^k$ permutes the classes
   modulo any odd period. The [limit argument](ArithmeticDerivative/Concentration/Phase/Asymptotic.lean)
   sums the contributions at successive scales and normalizes by $X^\beta$.
3. **Prove variation.** The central contribution has a large midpoint
   difference near 1. Retain residue classes where neither neighbour
   has a small odd prime factor. Their density is a product of factors
   $1-2/p$. This gives a midpoint difference too large for a constant
   times $t^\beta$, proving [oscillation](ArithmeticDerivative/Concentration/Phase/Oscillation.lean).
   The [derivative argument](ArithmeticDerivative/Concentration/Phase/Derivative.lean)
   controls the tails of the differentiated sums.
4. **Test the gap law.** For powers of two $Q$, the fraction of
   successful indices outside $Q\mathbb Z$ is $O(Q/X^\theta)$.
   Different choices of $Q/X^\theta$ concentrate most gaps near
   disjoint finite sets after normalization. Moving the block one
   step changes only a bounded number of consecutive gaps. The
   [general classification](NumberTheory/Distribution/DyadicGaps/Classification.lean)
   uses this fact to handle scales chosen separately for every block.
   [Spacing.lean](ArithmeticDerivative/Concentration/Windows/Spacing.lean)
   applies it to the success criterion.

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

[Challenge.lean](Challenge.lean) has 7 intentional `sorry` placeholders.
[Solution.lean](Solution.lean) proves the [selected statements](comparator.json).
To print the axioms of each proof, run the following after building.

```sh
lake env lean --stdin <<'EOF'
import Solution
#print axioms CollisionCounts.threshold
#print axioms CollisionCounts.boundary
#print axioms CollisionCounts.periodicCount
#print axioms CollisionCounts.clusterInterval
#print axioms CollisionCounts.spacing
#print axioms CollisionCounts.gapLimit
#print axioms CollisionCounts.meanGaps
EOF
```

## Provenance and review

The 120 support modules come from the private `arithmetic-derivative`
research repository at `faeff78985afacd102bfb564ef83381270075e45`.

Gakuto Furuya directed the research. OpenAI Codex developed the
arguments and Lean proofs for this project and prepared the documentation.
See the [metadata](formalization.yaml) for sources, review status and theorem statements
and the [citation file](CITATION.cff) for attribution.
