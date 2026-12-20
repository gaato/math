# Growth rates at collisions of generalized arithmetic derivatives

[![Palomar registration](https://data.palomar-registry.org/badges/PALOMAR-2026-12-20-000016.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000016)

The ordinary arithmetic derivative satisfies $D(256)=D(320)=1024$.
Can two inputs with the same derivative be arbitrarily close in ratio,
with the common value growing as fast as the derivative allows?

**Every finite limiting growth rate survives this restriction.**
This holds for every nonzero integer-valued derivative satisfying the
product rule, even when its values on primes have both signs.
For the ordinary derivative, given any $\varepsilon>0$, we can choose
one input ratio that works for the whole interval of rates to within
$\varepsilon$.

More generally, for bounded subsets of the prime interval, two ratios
always suffice. Both are necessary exactly when the targets include
both signs. [The classification](#how-many-ratios-are-needed) also
covers sets that are not closed.

[Read the four statements](Challenge.lean) · [See the proofs](Solution.lean) · [Check the sources and review status](formalization.yaml) · [Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000016&version=1)

## The limiting rates

Let $D$ take integer values on the positive integers and satisfy
$D(xy)=yD(x)+xD(y)$. For $n>1$ write

$$
R(n)=\frac{D(n)}{n\log n}.
$$

Assume $D$ is nonzero. Prescribe any sequence of positive integers $m_i$.
The [main theorem](Solution.lean#L56), `CollisionNote.collisionRates`,
says that a real number $r$ lies in the smallest closed interval containing
all prime rates $R(p)$ if and only if there are sequences $1<a_i<b_i$ such that

$$
D(a_i)=D(b_i),\qquad m_i\mid(b_i-a_i),\qquad
\gcd(a_i,b_i)=b_i-a_i,\qquad (b_i-a_i)\mid D(a_i),
$$

$$
a_i\to\infty,\qquad \frac{b_i}{a_i}\to 1,
$$

$$
\frac{|D(a_i)|}{b_i}\to\infty,\qquad R(a_i)\to r,\qquad R(b_i)\to r.
$$

The interval may be unbounded at either end. Taking $m_i=i!$ makes every
fixed positive integer divide all sufficiently late gaps. Even at $r=0$,
when it belongs to the interval, the common derivative grows faster
in magnitude than the larger input.

Why does this describe **all** finite limiting rates? The product rule makes
$L(n)=D(n)/n$ completely additive
([Haukkanen, Merikoski and Tossavainen, Corollary 2.1](https://arxiv.org/pdf/1803.06849#page=4)).
Expanding over prime factors gives

$$
R(n)=\sum_{p\mid n}\frac{v_p(n)\log p}{\log n}\,R(p).
$$

Here $v_p(n)$ is the exponent of $p$ in $n$. The weights are positive
and sum to one, so each $R(n)$ lies in the interval
([rate_mem](Proof/CollisionRates/Spectrum.lean#L53)). Since the interval
is closed ([spectrum_closed](Proof/CollisionRates/Spectrum.lean#L85)),
every finite limit along unrestricted inputs lies there too.
Conversely, the first members of the pairs above realize each point
of the interval. For the ordinary rule $D(p)=1$ this interval is
$[0,1/(2\log 2)]$. The upper bound is classical
([Ufnarovski and Åhlander, Theorem 9](https://cs.uwaterloo.ca/journals/JIS/VOL6/Ufnarovski/ufnarovski.pdf#page=5)).

## One input ratio for many rates

Write $a=cn$ and $b=c(n+1)$. The gap is $c$ and the ratio is
$1+1/n$. How precisely can we choose this ratio?

**[Local realization](Solution.lean#L77).** A real number $r$ belongs
to the prime interval exactly when the following holds. For every choice of integers
$m,S\ge 1$, $K\ge 0$ and tolerance $\varepsilon>0$, and every
sufficiently large integer $X$ there is a collision with

$$
X<n<X+X/S,\qquad n>K+1,\qquad c>0,\qquad m\mid c,\qquad c\mid D(a),
$$

$$
|D(a)|>Kb,\qquad |R(a)-r|<\varepsilon,\qquad |R(b)-r|<\varepsilon.
$$

The window locates the reduced input $n$, not $a$ or $b$.
Lean uses $S(n-X)<X$, which also allows $S=0$ with no upper bound.

**[Uniform realization](Solution.lean#L109).** Suppose $D$ takes a
positive value. Fix a bounded set of nonnegative rates in the prime
interval. The set need not be closed. In every sufficiently large window, we can choose **one**
$n$ for the entire set. For each target $r$ in it, we can then choose
$c$ satisfying the conditions above with $D(a)>Kb$. For the ordinary
derivative this works for the whole interval $[0,1/(2\log 2)]$.

For a finite illustration, take the ordinary derivative and $n=16$.
Both $4$ and $27$ have logarithmic derivative $1$. Thus for
$c_i=4^{31-i}27^i$ with $0\le i\le31$ we get

$$
D(16c_i)=D(17c_i)=528c_i.
$$

The 32 left rates $33/\log(16c_i)$ are distinct, yet every input
ratio is $17/16$.

### How many ratios are needed?

**[Ratio count](Solution.lean#L145).** Keep $D$ nonzero. Allow either sign of the
common output by requiring $|D(a)|>Kb$. Keep the window and divisibility
conditions above. For each tolerance and each sufficiently large window, choose
the ratios before the targets. The gap may still depend on the target.

In Lean, $N$ assigns an index to each of $k$ slots. A target chooses a
slot $i$ and a gap $c$ with $n=N(i)$ in the window. Slots may repeat
or go unused. With $k=0$ this works exactly for the empty set.

**One ratio suffices at every precision exactly when the target set is
bounded, lies in the prime interval and does not contain both a positive
and a negative number.** The set need not be closed.

To see necessity, fix any reduced ratio $y/x>1$. Every collision at
that ratio has the form $a=gx$, $b=gy$. Expanding $D(gx)=D(gy)$ in [fixed_pair](Proof/CollisionRates/Ratios.lean#L37) gives
$(y-x)D(g)=g(D(x)-D(y))$, so

$$
\frac{D(gx)}{g}=\frac{yD(x)-xD(y)}{y-x}=:A.
$$

For $x=n$, $y=n+1$ this is the
[consecutive identity](Proof/Collisions/Slopes.lean#L174).
All the outputs have the same sign. Thus for $r_-<0<r_+$ one ratio
cannot serve both at tolerance $\varepsilon<\min\{-r_-,r_+\}$.
Also $R(gx)=A/(x\log(gx))$ for $gx>1$. These rates are bounded by
$|A|/(x\log 2)$ in absolute value. Taking just one window at tolerance
1 therefore bounds the entire target set. Membership in the closed
prime interval follows by approximation at every precision.

Conversely, suppose the set is bounded, lies in the prime interval and
has at most one sign apart from zero. If it contains a positive rate, some
prime rate must be positive, so uniform realization applies. If it
contains a negative rate, reflect both the set and $D$ and apply the
same theorem. For the singleton zero, choose whichever of $D$ and
$-D$ takes a positive value. The empty set imposes no target conditions.

**Two ratios suffice and are sometimes necessary.** For a bounded
subset of the prime interval meeting both signs, split at zero and
apply the preceding argument to each half. Take the larger of the two
window thresholds. Both ratios then work in the same window, and the
sign obstruction shows that two are necessary at sufficiently small
tolerances. No finite collection works for an unbounded set, since
each ratio gives bounded rates.

Even for a bounded interval of positive length the ratios must be
allowed to vary with precision. At any fixed ratio $R(gx)$ tends to
zero as $g$ grows. A fixed finite collection therefore gives only
finitely many rates outside any neighborhood of zero.

Lean includes zero among the natural numbers. The product rule forces
$D(0)=0$, and every rule on positive integers extends by this value.

## How to build a collision

For $n,c>0$, expand the product rule at $cn$ and $c(n+1)$. Then

$$
D(cn)=D(c(n+1))\quad\Longleftrightarrow\quad
\frac{D(c)}{c}=D(n)-D(n+1).
$$

The ratio is $1+1/n$ and the gap is $c$. For the opening example, take
$n=4$. The drop $D(4)-D(5)=4-1=3$ matches $D(64)/64=3$, so $c=64$
works. The smaller input $256=2^8$ even attains the largest ordinary
rate $1/(2\log 2)$.

[Emmons and Xiao (§3.2, p. 10)](https://cs.uwaterloo.ca/journals/JIS/VOL25/Xiao/xiao3.pdf#page=10)
give a collision for the partial derivative $D_p(x)=xv_p(x)/p$ at a
fixed prime $p$. In our notation their example takes $n=p^p$ and $c=n^n$.
For any $D$, the product rule gives $D(n^n)/n^n=D(n)$, so this choice
of $c$ works exactly when $D(n+1)=0$. If only finitely many primes
have nonzero derivative, taking $n$ divisible by all of them suffices.
For the ordinary derivative, $D(n+1)>0$ for every $n\ge 1$, so we need
other choices of $c$.

Write $L(s)=D(s)/s$. The product rule gives $L(xy)=L(x)+L(y)$.
To see how the construction works, first suppose $A=D(2)>0$.
Then $L(4)=A$ and $L(27)=D(3)$.

### Why the drops are unbounded

First [find two integers](Proof/Collisions/Slopes.lean#L125) $1<u<v$
whose slopes satisfy $L(u)>\max(0,L(v))$. If $D(3)\le 0$, take $4$ and
$27$. Otherwise $4^{D(3)}$ and $27^A$ are distinct and have the same
slope $A D(3)$. Call them $x<y$. Choose $h$ large enough that
$4x^h<y^h$. Multiplying $x^h$ by $4$ raises its slope by $A$, so
$u=4x^h$ and $v=y^h$ work.

Now [compare nearby multiples](Proof/Collisions/Steps.lean#L121).
Put $B=\max(0,L(v))$ and fix a positive integer $M$ large enough that
$M L(u)>(M+1)B$. For $q=u^k$, choose $j$ with $v^j\le q<v^{j+1}$.
Starting at $X=Mq$, let $Y=s v^j$ be the first multiple of $v^j$
strictly above $X$. Then $Y-X\le q$, $j\le k$ and $s\le Mv$.
In particular, $C=\max_{1\le z\le Mv}|D(z)|$ bounds $|D(s)|$
independently of $k$. The product rule gives

$$
\begin{aligned}
D(X)&=q\big(D(M)+MkL(u)\big),\\
D(Y)&=v^jD(s)+YjL(v)\le q\big(C+(M+1)kB\big).
\end{aligned}
$$

The coefficient of $k$ in the first bracket is larger. Given any
$H>0$, we can therefore choose $k$ so that $D(X)-D(Y)>qH$. This
difference is the sum of at most $q$ consecutive drops, so at least
one of them satisfies $D(n)-D(n+1)>H$.

### Matching a drop by its residue

There are only $A$ residue classes modulo $A$, so one contains
arbitrarily large drops. For a drop in this class at $x$, start with

$$
w=x^x\big((x+1)^{x+1}\big)^{A-1}.
$$

Since $L(y^y)=D(y)$, the slope $L(w)$ equals
$D(x)-D(x+1)+A D(x+1)$ and has the same residue. Each multiplication
by $2^2$ increases the slope by $A$. We can therefore match any
sufficiently large drop in the class with $c=w\cdot 4^j$.

### How the gap controls the rate

Fix an integer $t>1$ with $D(t)>0$. The
[general reversal](Proof/Collisions/Slopes.lean#L125) takes $u=t^t$
if $D(s)\le0$ for $s=2$ or $3$ and chooses $v=(s^s)^k>u$.
Then $L(u)=D(t)>0\ge L(v)$. If instead $D(2),D(3)>0$, order
$4^{D(3)}$ and $27^{D(2)}$ as $x<y$. Their slopes agree.
Choose $k$ so that $u=t^t x^k<v=y^k$. This gives
$L(u)=L(v)+D(t)>L(v)>0$. In either case use $A=D(t)$ for
the residue classes and the gap construction below.

A large drop alone need not control the rate at $cn$.
We need the drop to dominate both the initial slope and the logarithm
of the input. For every positive integer $T$, the
[stronger estimate](Proof/CollisionRates/Drops.lean#L21) gives
$n>T$ with $D(n)>0$ and

$$
\Delta=D(n)-D(n+1)>T\max\{1,L(n),\log(n+1)\}.
$$

To see where the slope bound comes from, choose the largest one-step
drop of $F=\max(0,D)$ between $X$ and $Y$ above. For large $k$ this
drop is positive, so at its starting point $n$ we have $D(n)=F(n)>0$
and $F(n)-F(n+1)\le\Delta$. Summing from $n$ to $Y$ gives
$D(n)\le F(Y)+q\Delta$. Write $\delta=L(u)-B>0$. The endpoint
estimates give $\Delta\ge (M\delta-B)k+D(M)-C$ and, since $n\ge Mq$,

$$
\frac{L(n)}{\Delta}\le
\frac{1}{M}+\frac{C+(M+1)kB}{M\Delta}.
$$

For large $M$ and then large $k$, we have $\Delta\ge M\delta k/2$.
Thus the last bound and $\log(n+1)/\Delta$ can both be made smaller
than $1/T$, since $n+1\le (M+1)u^k$. This is the key step in
[the window argument](Proof/Collisions/Steps.lean#L121).

One residue modulo $A$ still occurs for arbitrarily large $T$.
Fix its seed $w$ as above. For a fixed divisor $m$, choose
$c=w(m^m)^A(t^t)^j$. The middle factor ensures $m\mid c$ and adds
$A D(m)$ to the slope, preserving the residue. Each step in $j$ adds
$A$ to $L(c)$ and $t\log t$ to $\log c$. Thus matching $L(c)=\Delta$
gives $\log c=\Delta/R(t)+O(1)$, with the constant depending on
$D,t,w,m$. Dividing numerator and denominator by $\Delta$ now gives

$$
R(cn)=\frac{\Delta+L(n)}{\log c+\log n}\longrightarrow R(t).
$$

The other input has the same derivative and is larger by a factor
$1+1/n$, so its rate has the same limit. Meanwhile
$D(cn)/(c(n+1))=n(\Delta+L(n))/(n+1)>T/2$.

### Approximating a target by products of prime powers

Suppose $R(p)<r<R(q)$ for primes $p,q$. Put
$\alpha=(r-R(p))\log p$ and $\beta=(R(q)-r)\log q$.
For each positive integer $k$, take $j=\lfloor k\alpha/\beta\rfloor$
and $t=p^kq^j$. Complete additivity of $L$ gives

$$
(R(t)-r)\log t=j\beta-k\alpha,\qquad
|R(t)-r|<\frac{\beta}{k\log p}.
$$

Indeed, rounding down leaves an error of less than $\beta$ before
division. This [interpolation](Proof/CollisionRates/Spectrum.lean#L96)
approximates every interior point. At a finite endpoint, prime rates
alone get arbitrarily close by the definition of the interval.

For a negative target, apply the construction to $-D$. For a zero
target, choose the sign so that some prime rate is positive, then
approximate a small positive point of the interval to within half
its value. This gives $R(t)>0$ arbitrarily close to zero. Choosing
the drop after $t$ keeps the output bound even in this case.

The construction also gives $\gcd(a,b)=b-a=c$ and $c\mid D(a)$,
since $a=cn$, $b=c(n+1)$ and $D(a)=c(D(n)+n\Delta)$.
We can choose a new divisor at each step because the drop is chosen
after the divisor and the tolerance.

### From a sequence to every large window

To use whichever drop a window supplies, keep one seed for each
residue that occurs and take the largest of their finitely many
thresholds. For the desired drop bound, choose $Q>2S$ large enough
for the window argument above. Choose $k$ with
$Qu^k\le X<Qu^{k+1}$. The first full block of length $u^k$ starting
at a multiple of $u^k$ strictly after $X$ ends at most $2u^k$ past
$X$. Its multiplier lies between $Q$ and $Qu$, so one threshold on
$k$ works for every such block.

For uniform realization, fix one integer $p_0$ with $D(p_0)>0$ for
the window construction. This choice is independent of the integers
$t$ used to approximate individual targets. If the target set $I$ is bounded,
its closure is compact and stays in the nonnegative part of the closed
prime interval. Cover $\overline I$ by finitely many balls of radius
$\varepsilon/2$ centered at attainable positive rates $R(t)$. These
centers can lie outside the target set, as they must for $\{0\}$.
Take the largest drop threshold needed to approximate the finitely
many centers within $\varepsilon/2$. Use $p_0$ to find one drop above
that threshold in the given window. It works for every center, with a separate
gap for each. The triangle inequality gives the requested accuracy
throughout $\overline I$, hence on $I$ itself.

## Where to find the proofs

* [Slopes](Proof/Collisions/Slopes.lean)
  proves the collision identity.
  [Steps](Proof/Collisions/Steps.lean)
  finds large drops in a single residue class and constructs the gap.
* [Spectrum](Proof/CollisionRates/Spectrum.lean)
  approximates points of the interval using products of prime powers.
* [Drops](Proof/CollisionRates/Drops.lean)
  uses the size estimate on $n$ to bound $\log(n+1)$ in terms of the drop.
  [Gaps](Proof/CollisionRates/Gaps.lean)
  controls the error in both rates.
* [Limits](Proof/CollisionRates/Limits.lean)
  handles both signs and the zero rate. Its final theorem, `LeibnizZ.variable_gap_iff`,
  proves the interval criterion.
* [Windows](Proof/CollisionRates/Windows.lean)
  finds a suitable drop in every sufficiently large window.
  [Coverage](Proof/CollisionRates/Coverage.lean)
  proves local realization and the compact-set result.
* [Ratios](Proof/CollisionRates/Ratios.lean) passes from compact to bounded sets in
  [bounded_coverage](Proof/CollisionRates/Ratios.lean#L100), proves the fixed-pair
  identity and gives the exact criterion for coverage with at most $k$ ratios.

## Verification

This checkout contains the proofs. It needs Lean 4.37.1 and the dependencies
pinned in [lake-manifest.json](lake-manifest.json). With Elan installed, a
quick local build uses the Mathlib cache.

```sh
lake exe cache get
lake build
```

[Challenge.lean](Challenge.lean) imports only Mathlib and intentionally has
four `sorry` placeholders. [Solution.lean](Solution.lean) supplies the proofs.
The [comparison configuration](comparator.json) selects all four results
and permits only `propext`, `Classical.choice` and `Quot.sound`.

For a sandboxed comparison, use a **separate fresh checkout** on Linux
with `bubblewrap` installed. Run as a regular user. Lean's
`lake help comparator` assumes no pre-existing `.lake` directory, so skip
the cache and build commands above in this checkout. Compiling Mathlib
from source can take considerably longer than a cached build.

```sh
lake comparator
```

Use `lake comparator --paranoid` instead to run all six bundled checkers.

## Provenance and review

[Gakuto Furuya](https://orcid.org/0009-0001-7732-2716) directed the project.
OpenAI Codex developed the arguments, wrote the Lean proofs and prepared
this package. Furuya checked selected steps of the construction by hand.

The [first public version](https://github.com/gaato/arithmetic-derivative-collisions/tree/805c209dea223a965c0e88ab356d6a5db704f6d4)
presented limiting rates, local realization and compact uniform
realization alongside Conjectures 15 and 16 of Ufnarovski and Åhlander.
The [standalone rates package](https://github.com/gaato/arithmetic-derivative-collisions/tree/0b3f4e713df1f75ad6a3ae7c3e08c515d521d942)
contains the same Lean files as this directory. It extends uniform realization
to bounded sets and determines the minimum number of ratios.

An AI review of the original five statements suggested the one-ratio
criterion. Codex extended the classification to any finite number of
ratios and formalized it in [Ratios](Proof/CollisionRates/Ratios.lean).

The nine [support modules](Proof/) come from commit
`faeff78985afacd102bfb564ef83381270075e45` of the private research project
`arithmetic-derivative`. Only the local import prefix changed. The
package builds independently. See [formalization.yaml](formalization.yaml)
for the sources and [CITATION.cff](CITATION.cff) for citation details.

This package is licensed under the [Apache License 2.0](../../LICENSE).
