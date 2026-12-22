# Elementary proofs of Conjectures 15 and 16 of Ufnarovski and Åhlander

[![Palomar registration](https://data.palomar-registry.org/badges/PALOMAR-2026-12-20-000015.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000015)

[Hexagon v1](https://hexagonmath.org/2612.04826v1) · [Paper](../../papers/#integer-valued-arithmetic-derivatives-are-never-injective) · [LaTeX source](../../papers/integer-valued-collisions/main.tex)

Can a rule for multiplying numbers force two different inputs to give the
same output? Suppose $D$ assigns an integer to every integer and satisfies

$$
D(xy)=yD(x)+xD(y).
$$

This is the product rule for an arithmetic derivative. We do not prescribe
the values of $D$ at primes. Call two different positive integers with
the same output a **collision**.

- **Conjecture 15.** Can the positive inputs give every nonnegative integer
  exactly once, with no other outputs? No. In fact, if there are no
  collisions, the value $1$ alone already leads to a contradiction.
- **Conjecture 16.** Must there always be a collision? Yes, even if we
  make no assumptions about which outputs occur. We find positive
  integers $c,n$ with $D(cn)=D(c(n+1))$.

The second answer implies the first. The two direct proofs of 15
illustrate the idea behind the proof of 16. All three arguments use
only elementary arithmetic, powers and inequalities.

[Lean statements](Challenge.lean) · [Lean proofs](Solution.lean) · [Reading the source](#reading-the-source) · [Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000015&version=1)

## What changed since Palomar v1?

The two statements on $\mathbb Z$ from v1 remain comparison targets.
Two more targets assume the product rule only for positive inputs.
In Lean, $d:\mathbb N\to\mathbb Z$ can have any value at zero.
The proofs assign zero there temporarily to reuse the slope identities.

| Target in `ElementaryCollisions` | Claim |
| --- | --- |
| [`conjecture15`](Solution.lean#L22) | No bijection from positive to nonnegative integers. The direct proof uses $1,2,3$. |
| [`conjecture16`](Solution.lean#L27) | Two distinct positive integers have equal outputs. |
| [`PositiveRule.collision`](Solution.lean#L49) | The inputs have the form $cn,c(n+1)$, as in Theorem 1.1 of [Hexagon v1](https://hexagonmath.org/2612.04826v1). |
| [`PositiveRule.misses_one`](Solution.lean#L59) | If $D$ is injective on positive inputs, it misses $1$. The proof compares powers of 2 and 3. |

The v1 proof of Conjecture 16 already constructed this pair.
The third target records its shape in the statement. The last target
isolates a second proof of Conjecture 15. Its interest is in the direct
argument, since a general collision theorem would also imply it vacuously.

## The common identity

Try multiplying two consecutive integers $n,n+1$ by the same positive
integer $c$. Expanding both outputs gives

$$
\begin{aligned}
D(cn)     &= nD(c)+cD(n),\\
D(c(n+1)) &= (n+1)D(c)+cD(n+1).
\end{aligned}
$$

The second line has one extra copy of $D(c)$. To cancel it, we need
$cD(n)-cD(n+1)=D(c)$. Write $L(x)=D(x)/x$ for the **slope** at a
positive integer $x$, and $\Delta(n)=D(n)-D(n+1)$ for the **drop** at $n$.
The drop can be negative. We have proved

$$
D(cn)=D(c(n+1))\quad\Longleftrightarrow\quad L(c)=\Delta(n).
$$

How can we make a slope of the right size? Dividing the product rule by
$xy$ gives $L(xy)=L(x)+L(y)$. Repeated multiplication therefore gives
$L(x^k)=kL(x)$ for positive integers $k$. Taking $k=x$ gives the useful
identity $L(x^x)=D(x)$. Also $D(1)=0$ since $D(1)=2D(1)$.

**Example.** For the ordinary arithmetic derivative, $D(p)=1$ at every
prime. Then $D(4)=4$ and $D(5)=1$, so the drop at 4 is 3. Since
$L(4)=1$, we can take $c=4^3=64$. The two inputs are $64\cdot4=256$
and $64\cdot5=320$, and both outputs are 1024.

## Conjecture 15 from three outputs

Suppose there are no collisions and the outputs $1,2,3$ all occur.
Choose a positive integer $p$ with $D(p)=1$. Then $L(p^p)=1$, so
we can make **every positive integer** $k$ as a slope by taking
$c=(p^p)^k$.

If $D(n)>D(n+1)$ anywhere, the drop there is a positive integer.
Choosing $k$ equal to that drop gives a collision. So the outputs
never decrease, and since they never repeat, they strictly increase.

Now $D(1)=0$, so $D(2)\ge 1$. The product rule gives
$D(4)=2D(2)+2D(2)\ge 4$. Every input from 4 onward therefore gives
at least 4. That leaves only two inputs, 2 and 3, for three outputs,
$1,2,3$. This contradiction proves [Conjecture 15](Proof/Collisions/Direct.lean).

**An alternative using only output 1.** The strict increase proved above
uses only injectivity and the existence of an input with value 1.
Since $D(1)=0$ and the values are integers, that input must be 2.
Now $12=D(8)<D(9)=6D(3)$ forces $D(3)\ge3$. But then
$81\le D(27)=27D(3)<D(32)=80$, a contradiction. The two proofs
share [the strict increase argument](Proof/Collisions/Direct.lean#L20).
The [one-output proof](Proof/Collisions/Direct.lean#L42) uses neither
the three-output contradiction nor the general existence proof.

## Conjecture 16 without a surjectivity hypothesis

If $D(2)=0$, the inputs 1 and 2 already collide. If $D(2)<0$, replace
$D$ by $-D$, which preserves the product rule and all collisions.
We can now assume $A=D(2)>0$.

We may have lost the ability to make a slope of 1. We can still make
$L(4)=A$, so multiplying by 4 raises any slope by exactly $A$.
For example, if $A=3$, a starting slope of 2 lets us reach 5, 8, 11
and so on. We will first find arbitrarily large drops, then construct
a starting slope with the right remainder upon division by $A$.

### 1. Find a smaller input with a larger slope

We want [two integers](Proof/Collisions/Slopes.lean#L125) $1<u<v$
with $L(u)>\max(0,L(v))$. Powers will amplify this advantage.

Since $4=2^2$ and $27=3^3$, their slopes are $A$ and $D(3)$.
If $D(3)\le 0$, take $u=4$ and $v=27$. Otherwise the numbers

$$
4^{D(3)}\qquad\text{and}\qquad 27^A
$$

have the same slope $A D(3)$. One is even and the other odd, so we
can label them $x<y$. Their powers $x^h,y^h$ still have equal slopes.
Choose $h$ with $(y/x)^h>4$. Such an $h$ exists since, writing
$y/x=1+t$ with $t>0$, we have $(1+t)^h\ge 1+ht$ by induction.
Now $u=4x^h$ is still smaller than $v=y^h$, but the extra factor of 4
gives it the larger slope.

### 2. Turn the slope advantage into a large drop

Fix any positive threshold $H$. We want one step where the output
drops by more than $H$. It suffices to find an interval of at most
$q$ steps over which the total drop exceeds $qH$.

The difficulty is that $u^k$ and $v^k$ can be far apart. Instead,
[compare nearby multiples](Proof/Collisions/Steps.lean#L121).
Put $B=\max(0,L(v))$. Choose a positive integer $M$ so large that

$$
M(L(u)-B)>B,\qquad\text{equivalently}\qquad M L(u)>(M+1)B.
$$

This is possible because $L(u)-B>0$. Keep $M$ fixed as $k$ grows.
Set $q=u^k$ and choose the largest integer $j\ge 0$ with $v^j\le q$.
Start at $X=Mq$ and let $Y=s v^j$ be the first multiple of $v^j$
strictly above $X$. Three bounds explain these choices.

- Consecutive multiples are $v^j$ apart, so $0<Y-X\le v^j\le q$.
  In particular $Y\le(M+1)q$.
- We have $j\le k$ because $v^k>u^k$.
- The preceding multiple satisfies $(s-1)v^j\le Mq<Mv^{j+1}$.
  Hence $s-1<Mv$, so $s\le Mv$.

The last bound means that $D(s)$ can take only finitely many values,
however large $k$ gets. Let $C$ be the largest of
$|D(1)|,\ldots,|D(Mv)|$. Using $D(u^k)=qkL(u)$ and the corresponding
formula for $v^j$, we obtain

$$
\begin{aligned}
D(X)&=qD(M)+MqkL(u),\\
D(Y)&=v^jD(s)+YjL(v)\le qC+(M+1)qkB.
\end{aligned}
$$

Subtract and divide by $q$ to see why we chose $M$ first.

$$
\frac{D(X)-D(Y)}q\ge D(M)-C+k\big(M L(u)-(M+1)B\big).
$$

The coefficient of $k$ is positive and everything else on the right
is fixed. Choose $k$ large enough that the right side exceeds $H$.
The intermediate terms cancel in the sum

$$
\Delta(X)+\Delta(X+1)+\cdots+\Delta(Y-1)=D(X)-D(Y)>qH.
$$

If every drop were at most $H$, the sum of at most $q$ drops would
be at most $qH$. Hence some drop exceeds $H$, as required.

### 3. Match a drop by its remainder

There are only $A$ possible remainders. For at least one remainder
the positive drops must be unbounded. Otherwise we could take the
largest of the finitely many upper bounds and bound all positive drops.

Pick one drop $\Delta(x)$ with this remainder. We want a slope with
the same remainder as $D(x)-D(x+1)$. Multiplication adds slopes, so
we replace subtraction by adding $A-1$ copies of $D(x+1)$. Set

$$
w=x^x\big((x+1)^{x+1}\big)^{A-1}.
$$

Using $L(y^y)=D(y)$, we get

$$
L(w)=D(x)+(A-1)D(x+1)=\Delta(x)+A D(x+1).
$$

This slope has the right remainder, but it might exceed our first
drop. **Choose a second drop** $\Delta(n)>\max(L(w),\Delta(x))$ with the same
remainder. Then $j=(\Delta(n)-L(w))/A$ is a positive integer.
Taking $c=w\cdot 4^j$ gives

$$
L(c)=L(w)+jA=\Delta(n).
$$

By the common identity, $cn$ and $c(n+1)$ are distinct positive inputs
with equal outputs. This proves [Conjecture 16](Proof/Collisions/Existence.lean).

## Reading the source

We read the conjectures in
[How to Differentiate a Number, §11, pp. 18–19](https://cs.uwaterloo.ca/journals/JIS/VOL6/Ufnarovski/ufnarovski.pdf#page=19)
as statements about $f:\mathbb Z\to\mathbb Z$ satisfying the product
rule, with no normalization at primes. Theorem 21 uses maps from a
ring to itself. The authors then discuss the integers and return to
the rationals and reals immediately after Conjecture 16.

The codomain matters. Following the logarithmic example on p. 19,
set $f(0)=0$ and $f(n)=n\log|n|$ for nonzero integers. This real-valued
map satisfies the product rule and is strictly increasing on positive
integers, so the real-valued version of Conjecture 16 fails.

For Conjecture 15, including zero in the domain would give
$f(0)=f(1)=0$, making the failure of injectivity immediate.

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
ChatGPT suggested the direct argument for Conjecture 15 using a preimage
of 1. OpenAI Codex shortened it to the three-output argument, developed
the proof of Conjecture 16 independently and formalized both proofs.
Furuya read the two original arguments, checked selected steps by hand
and used ChatGPT to compare the statements with the original paper.
A separate AI review suggested the proof using just the output 1.
Codex formalized this argument and adapted both positive-input proofs
for this standalone project. Independent human review is pending.

An [earlier public selection](https://github.com/gaato/arithmetic-derivative-collisions/tree/805c209dea223a965c0e88ab356d6a5db704f6d4)
included the elementary construction for 16 and deduced 15 from 16.
The slope and drop lemmas also support the growth-rate results.
No proof here uses a growth-rate theorem.

The five [support modules](Proof/) in v1 came from commit
`faeff78985afacd102bfb564ef83381270075e45` of the research project
`arithmetic-derivative`. This revision factors out strict increase in
`Direct.lean` and keeps both witnesses in `Existence.lean`. The
[companion library](../paper-proofs/INDEX.md#collisions) gives both
positive-input results by extension to the integers. This project builds
independently of that library. See [formalization.yaml](formalization.yaml)
for the sources and [CITATION.cff](CITATION.cff) for citation details.

This Lean package is licensed under the [Apache License 2.0](../../LICENSE).
Only the accompanying paper and its LaTeX source are licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
