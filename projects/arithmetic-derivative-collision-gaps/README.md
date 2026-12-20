# Distances at collisions of the arithmetic derivative

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Metadata](formalization.yaml)

How large must $b-a$ be when $D(a)=D(b)$ and $b/a$ is close to one?
For the ordinary arithmetic derivative, $D(98433)=D(98434)=65631$
([OEIS A226779](https://oeis.org/A226779)).
The gap here is one. At nearly maximal growth rates, however, even the
largest power of two dividing both inputs must be large.

Take $D(p)=1$ at primes and $D(xy)=yD(x)+xD(y)$. Write
$L(z)=D(z)/z$, $R(z)=L(z)/\log z$, $A=\log 4$, $B=\log 27$ and
$H=1/A$. All logarithms are natural. For the rate bound $R(z)\le H$ at
$z>1$, see [Merikoski, Haukkanen and Tossavainen, Theorem 5.1](https://arxiv.org/pdf/1901.02216#page=9).

## A bound at one collision

For $0<a<b$ with $D(a)=D(b)$, set $h=b-a$, $g=\gcd(a,b)$,
$P=2^{v_2(g)}$. **`commonPower`** proves that for $\varepsilon\ge0$,

$$
R(b)\ge (1-\varepsilon)H\quad\Longrightarrow\quad
b^{1-2\varepsilon}\le P\le g\le h\le\varepsilon b.
$$

For example, at 99 percent of the maximum rate the gap lies between
$b^{0.98}$ and $b/100$. Along any sequence with $b\to\infty$ and
$R(b)\to H$, **`largeGaps`** gives
$\log g/\log b,\log h/\log b\to1$. At the same time $h/b\to0$.

For the [finite estimate](ArithmeticDerivative/Conjectures/CollisionGaps/Pointwise.lean),
use $aL(a)=bL(b)$ and $L(a)\le H\log a$ to bound $h$ above. One of
$a/P,b/P$ is odd. Every odd prime has rate at most $1/B<H/2$, so
complete additivity of $L$ gives
$L(b)\le H\log P+(\log b-\log P)/B$. This bounds $P$ below.

## Which joint limits occur?

Write
$$
T(a,b)=\frac{h}{a}\frac{\log b}{\log\log b},\qquad
E(z)=H\log z-L(z),\qquad Q(z)=\frac{E(z)}{\log\log z}.
$$

Fix any sequence of positive divisors $m_i$. For the joint limits we
require $1<a_i<b_i$, equal derivatives, $h_i=g_i$,
$m_i\mid h_i\mid D(a_i)$, $a_i\to\infty$, $b_i/a_i\to1$ and
$D(a_i)/b_i\to\infty$.

* **`relativeLimits`.** The possible common finite limits $r$ of the
  two rates and simultaneous finite limits $t$ of $T$ are exactly
  $0\le r\le H$, $t\ge0$, $rt\le H$. In particular there is no upper
  bound on finite $t$ at $r=0$.
* **`edgeRealization` and `edgeBound`.** When $r=H$, the possible joint
  finite limits $Q(a_i)\to X$ and $Q(b_i)\to Y$ satisfy exactly
  $$0\le Y-X\le H,\qquad AX+BY\ge BH.$$

For the larger input alone, allow **any** sequence of collisions $0<a_i<b_i$
with $b_i\to\infty$. Put $J=1/(A+B)=1/\log108$.

* **`rightRealization` and `rightBound`.** The finite limits of
  $Q(b_i)$ fill $[H-J,\infty)$.
* **`nearest`.** If $Q(b_i)\to H-J$, then $T\to0$ and both
  $\log(b_i/h_i)/\log\log b_i$ and $\log(b_i/P_i)/\log\log b_i$
  tend to one. Thus the gap and the common power of two both have
  size $b_i/(\log b_i)^{1+o(1)}$.

In both classifications the constructions use no abc estimate.
The reverse inclusions and the endpoint rigidity use the
[shared radical estimate](../shared/atg/).

## Constructing the collisions

When $h=g$, the inputs are $cn,c(n+1)$. The product rule gives the
collision condition $L(c)=d$ with $d=D(n)-D(n+1)$. At a collision,
$L(b)/n=L(n)-L(n+1)\le H\log n$. Splitting at $n=\log b$ and using
$L(b)\le H\log b$ gives $R(b)T\le H$ for all sufficiently large $b$.

To attain a positive pair $(r,t)$ choose $\alpha,\beta\ge0$ with
$A\alpha+B\beta=1$ and $\alpha-\beta=rt$. The
[Chinese remainder construction](NumberTheory/ConsecutivePowers.lean)
puts powers of $4$ in $n$ and powers of $27$ in $n+1$ while keeping
small primes out of the remaining cofactors. The resulting
[neighbouring rates](ArithmeticDerivative/Conjectures/CollisionEdge/Neighbors.lean)
tend to $\alpha,\beta$, so $d\sim rt\,n\log n$.
For each fixed divisor $m$, the [multiplier estimate](ArithmeticDerivative/Conjectures/CollisionScales/Multiplier.lean)
gives $m\mid c$, $L(c)=d$ and $\log c=d/r+O_m(1)$.
This forces $\log b\sim t n\log n$. The
[limit argument](ArithmeticDerivative/Conjectures/CollisionScales/Realization.lean)
selects a sufficiently large pair after fixing each $m_i$, keeping
$D(a_i)>i b_i$ even when approximating a zero limiting rate.

For the second-order boundary choose $u\ge0$ and use
$$
j=\left\lfloor\frac{u\log n}{HB-1}\right\rfloor,\qquad
c=m^m 27^j 4^{d-D(m)-j}.
$$
The last exponent is eventually nonnegative. This choice preserves
$L(c)=d$ and adds $j(HB-1)$ to $E(m^m)$. Since $\log\log b\sim\log n$,
the limits are $(H-\alpha+u,H-\beta+u)$. These cover the region off
the diagonal. A [diagonal choice](ArithmeticDerivative/Conjectures/CollisionEdge/Realize.lean)
also gives the points with $X=Y$. Substituting $X=Y$ in the region
gives $(A+B)Y\ge BH$, or $Y\ge H-J$. This realizes every point of
the ray even with prescribed gap divisors.

## Where the height estimate enters

At any collision, $E(b)-E(a)=H\log(b/a)+(h/a)L(b)$. For the joint
limits with $h=g$, this gives $0\le Y-X\le H$. The remaining
restriction uses the [two-input bound](ArithmeticDerivative/Questions/Addition/PairBudget.lean)
on the coprime integers $x=a/g$, $y=b/g$. It requires $L(y)\le L(x)$.
This holds because $L$ is completely additive and the common derivative
is nonnegative. Indeed,

$$
L(x)-L(y)=L(a)-L(b)=D(a)\left(\frac1a-\frac1b\right)\ge0.
$$

For each $\varepsilon>0$ and all sufficiently large $y$, the bound gives

$$
A L(x)+B L(y)\le(1+\varepsilon)\log y+\log(y-x).
$$

The [formal application](DerivativeATG/Edge.lean) supplies this bound
from the [shared radical estimate](../shared/atg/) on $x+(y-x)=y$.
Keeping the odd part of $g$ in the calculation gives the
[inequality](ArithmeticDerivative/Conjectures/CollisionEdge/Inequality.lean)

$$
\log(b/h)+(BH-\varepsilon-1)\log(b/P)
\le A E(a)+B E(b)+\log 2
$$

along sequences with bounded $Q(b)$, for all sufficiently small
$\varepsilon>0$ and large $b$. The bound $h/b\le E(b)/(H\log b)$
forces the first logarithm, divided by $\log\log b$, to have lower
limit at least one. The second logarithm is at least as large.
Letting $\varepsilon\downarrow0$ gives $AX+BY\ge BH$.
At $Y=H-J$, use $E(a)\le E(b)$ to force equality in both estimates.
See the [rigidity proof](ArithmeticDerivative/Conjectures/CollisionEdge/Rigidity.lean).

## Verification

With Elan installed, run these commands from this directory.

```sh
lake exe cache get
lake build
```

The [shared ATG library](../shared/atg/) must be in the same checkout.
For a [fresh sandboxed build and comparison](../shared/atg/#build-from-scratch-in-the-sandbox),
use a temporary copy with the dependency inside the project. For a
quicker check on a trusted checkout, run `../shared/compare.sh` here.
It builds and exports locally, then compares the exports in Lake's
sandbox. Both procedures require Linux and Bubblewrap.

[Challenge.lean](Challenge.lean) has 8 intentional `sorry` placeholders.
[Solution.lean](Solution.lean) proves the [selected statements](comparator.json).
To print the axioms of each proof, run the following after building.

```sh
lake env lean --stdin <<'EOF'
import Solution
#print axioms CollisionDistance.commonPower
#print axioms CollisionDistance.relativeLimits
#print axioms CollisionDistance.largeGaps
#print axioms CollisionDistance.edgeRealization
#print axioms CollisionDistance.rightRealization
#print axioms CollisionDistance.edgeBound
#print axioms CollisionDistance.rightBound
#print axioms CollisionDistance.nearest
EOF
```

## Provenance and review

The 48 support modules come from the private `arithmetic-derivative`
research repository at `a6833ffa8e1b5a4845ec3ac7871a5d05a6c5da84`.
The proofs of `edgeBound`, `rightBound` and `nearest` use the radical bound
from OpenAI's Lean development.
The [shared package](../shared/atg/#source-and-scope) records the
upstream revision, license and porting changes.

Gakuto Furuya directed the research. OpenAI Codex developed the
arguments and Lean proofs for this project and prepared the documentation.
See the [metadata](formalization.yaml) for sources, review status and theorem statements
and the [citation file](CITATION.cff) for attribution.
