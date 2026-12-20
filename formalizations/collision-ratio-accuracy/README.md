# Accuracy and cost at a fixed collision ratio

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Metadata](formalization.yaml)

For the ordinary arithmetic derivative $D$, write $L(n)=D(n)/n$,
$R(n)=L(n)/\log n$ for $n>1$, and $H=1/\log 4$. The [classical bound](https://arxiv.org/pdf/1901.02216#page=9)
puts the rates in $[0,H]$. Can the same ratio $(n+1)/n$ approximate **every**
target in this interval at tolerance $H/n$?

For unrestricted gaps and positive output the complete list of indices is

$$
4,\ 16,\ 32,\ 64,\ 128,\ \ldots
$$

At $n=8$ both endpoints can be approximated, but some intermediate
rates are missed. The obstruction is a gap between two attainable
ranges of rates.

## What counts as success?

Fix integers $m>0$ and $K\ge0$. An index $n>K+1$ covers the interval
at tolerance $\varepsilon$ if for every $r\in[0,H]$ there is a positive
multiple $c$ of $m$ such that

$$
D(cn)=D(c(n+1))>Kc(n+1),\qquad
\max\{|R(cn)-r|,|R(c(n+1))-r|\}<\varepsilon .
$$

The multiplier $c$ may change with $r$. It is also the gap between
the inputs. The Lean predicate `Hit` records $c\mid D(cn)$ explicitly.
This follows from the product rule at a collision.

## Exact tests

**`minimumGap`.** Put $d=D(n)-D(n+1)$. The collision condition alone
is $L(c)=d$. Thus there is a collision exactly when $d\ge0$, and
the least gap is $4^d$. In fact $L(c)=\sum_{p\mid c}v_p(c)/p$ is an
integer exactly when each $p$ divides its exponent. Clear the prime
denominators and reduce modulo each prime. See
[Ufnarovski and Åhlander, Theorems 16–17](https://cs.uwaterloo.ca/journals/JIS/VOL6/Ufnarovski/ufnarovski.pdf#page=14).
For a positive integer $d$,
[Kovič, Proposition 2](https://cs.uwaterloo.ca/journals/JIS/VOL15/Kovic/kovic4.pdf#page=4)
describes the solutions of $D(c)=dc$ as products of $d$ factors
$p^p$, with repetition. Taking every prime equal to two gives the
[minimum](ArithmeticDerivative/Conjectures/CollisionIndices/Minimum.lean).
At a tie, $d=0$ and only $c=1$ works.

For $m=1$, **`endpoints`** reduces interval coverage to hitting zero
and $H$ separately, with just one extra test at eight. At a strict drop,
**`optimalError`** gives the following equivalent conditions.

$$
\begin{aligned}
n&>K+1,\qquad d+L(n+1)>K,\\
\varepsilon&>E_n=H-\frac{d+L(n+1)}{d\log4+\log(n+1)},\\
n=8&\implies\varepsilon>J=\tfrac12\left(H-\frac4{3\log12}\right).
\end{aligned}
$$

Indeed the common output divided by the larger input is $d+L(n+1)$.
Both rates decrease with $c$. The least gap gives the smallest error
$E_n$ at the top, and making a prime factor arbitrarily large handles
zero. The [overlap argument](ArithmeticDerivative/Conjectures/CollisionIndices/Overlap.lean)
bounds the change in log size between available multipliers. The key
margin comes from the odd member of the pair, whose prime rates are at
most $1/\log27$. The [endpoint proof](ArithmeticDerivative/Conjectures/CollisionIndices/Exact.lean)
then fills the intervening targets.

### Why eight is missing

At $n=8$ the drop is six, and the common output is $60c$.
Each admissible $c$ covers the open interval
$(R(8c)-\varepsilon,R(9c)+\varepsilon)$ intersected with $[0,H]$.
At $\varepsilon=H/8$ the first two multipliers give the rounded endpoints
below, before intersection.

| $c$ | Lower endpoint | Upper endpoint |
|---|---:|---:|
| $4^6$ | 0.631179 | 0.724184 |
| $4^5\cdot27$ | 0.519253 | 0.626741 |

Every larger multiplier pushes the upper endpoint lower still.
The two intervals overlap precisely for $\varepsilon>J$ and
$E_8<H/8<J$. At this tolerance the inequality at $H$ rules out
every nontrivial odd part of $n$. **`inverseThreshold`** gives exactly
$n=4$ or $n=2^k$ with $k\ge4$, subject to $n>K+1$.
See the [power-of-two test](ArithmeticDerivative/Conjectures/CollisionIndices/Powers.lean).

## How much can the gap cost?

**`budget`.** Fix $a>0$ and $B\in\mathbb R$. Require
$\varepsilon_n=a\log n/n$ and $\log c\le Bn^2/\log n$ for each target.
For every fixed $m,K$ as above, the natural density of successful
indices exists and equals that of the band

$$
\frac{H^2}{a}\le\frac{D(n)-D(n+1)}{n}<aB .
$$

This density is positive exactly when $a^2 B>H^2$. Equality gives
zero density. Doubling the error coefficient divides the critical
coefficient for **log gap** by four.

The lower cutoff comes from approximating the top rate with the least
available multiplier. The upper cutoff comes from reaching zero, which
requires $\log c>(d+L(n))/\varepsilon_n-\log n$.
The [rounding lemma](ArithmeticDerivative/Conjectures/CollisionIndices/Mesh.lean)
constructs admissible log sizes in a long interval with bounded extra
cost. For a prescribed divisor, first round each prime exponent in $m$
up to a multiple of that prime. This changes the log cost by a bounded
amount for fixed $m$. The [density argument](ArithmeticDerivative/Concentration/Collisions.lean)
uses the continuous, strictly increasing limiting distribution of the
normalized drops to pass from these margins to the exact band.

[Counting successful ratios](../collision-ratio-counts/) studies the
finer tolerance $a/n$ without a budget and the distances between
successive successful indices.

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
#print axioms CollisionAccuracy.minimumGap
#print axioms CollisionAccuracy.endpoints
#print axioms CollisionAccuracy.optimalError
#print axioms CollisionAccuracy.inverseThreshold
#print axioms CollisionAccuracy.budget
EOF
```

## Provenance and review

The 81 support modules come from the private `arithmetic-derivative`
research repository at `faeff78985afacd102bfb564ef83381270075e45`.

Gakuto Furuya directed the research. OpenAI Codex developed the
arguments and Lean proofs for this project and prepared the documentation.
See the [metadata](formalization.yaml) for sources, review status and theorem statements
and the [citation file](CITATION.cff) for attribution.
