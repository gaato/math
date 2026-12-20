# Finite or dense rational solution sets for equations in arithmetic partial derivatives

[![Palomar registration](https://data.palomar-registry.org/badges/PALOMAR-2026-12-20-000017.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000017)

**Two fixed primes suffice to encode integer polynomial solvability.**
Given any polynomial with integer coefficients, we construct a single
homogeneous equation in one rational input. Its solutions are dense in
$\mathbb Q$ if the polynomial has an integer zero. Otherwise the sole
solution is zero. The construction uses just the arithmetic partial
derivatives at 3 and 5. For up to fifteen integer variables,
[depth four suffices](#four-nested-derivatives).

For a prime $p$, put $D_p(x)=xv_p(x)/p$ for nonzero rational $x$ and
$D_p(0)=0$. We first characterize when polynomial systems in these
operators have dense solutions, then give the
[two-prime construction](#how-two-primes-encode-arbitrarily-many-variables).

See the [companion project](../haukkanen-merikoski-tossavainen-conjectures-29-34/) for power equations and second derivatives.

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Sources and scope](formalization.yaml) · [Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000017&version=1)

## Which equations have dense solutions?

Start with rational scalar maps and the $D_p$. Close under addition,
subtraction and composition. Take finitely many polynomials in the outputs
of these operators, all evaluated at the same rational input $x$. The
identity is a scalar map, so $x$ itself can appear. Group terms in each
equation by total degree.

**The solution set is dense exactly when all the homogeneous parts have
a common nonzero solution. Otherwise it is finite.** Density is taken in
the usual order topology. For example, $(D_p(x))^2=D_q(x)$ has a dense
set where both sides vanish and at most finitely many other solutions.

| Compared theorem | Conclusion |
|---|---|
| [exceptionalFinite](Solution.lean#L322) | Only finitely many solutions require cancellation across degrees. |
| [classification](Solution.lean#L336) | The criterion above holds for every finite system. |
| [integerTest](Solution.lean#L391) | First derivatives suffice to encode integer polynomial solvability if we may use one prime per variable. |
| [twoPrimeTest](Solution.lean#L715) | Iteration allows the same reduction with just 3 and 5. |
| [Branching.prescribe](Solution.lean#L867) | A single nonzero input realizes any sixteen nonnegative valuation increments. |
| [Branching.depthFourTest](Solution.lean#L1008) | Up to fifteen variables can be encoded using only 3 and 5 at derivative depth at most four. |

### Why only finitely many exceptions occur

Write $H(x)$ for the larger of the absolute numerator and positive
denominator in lowest terms. With a fixed common denominator $m$, the
degree-$j$ part at $x\ne0$ has the form $x^j z_j(x)/m$ with $z_j(x)$ an
integer bounded by a fixed polynomial in $1+\log H(x)$.
[The operator estimates](../shared/operators/Operators.lean) control composition as well.

Fix a solution where one equation has a nonzero part. Freeze its
coefficients at that input. After removing the lowest power, the rational
root theorem bounds the absolute numerator and denominator by the extreme
nonzero coefficients. Thus $H(x)$ is at most polynomial in its logarithm,
which bounds the height. More precisely, if all the coefficients satisfy
$|z_j(x)|\le C(1+\lfloor\log_2 H(x)\rfloor)^d$, then
[exceptionalHeight](Solution.lean#L310) bounds each nonzero exceptional input by

$$
H(x)\le C\left(1+\left\lfloor\log_2\left(2(C(2d)^d)^2\right)\right\rfloor\right)^d.
$$

This [cutoff](../shared/operators/NumberTheory/RationalHeight/Bounds.lean#L129) uses Lean's
convention `Nat.log 2 0 = 0` when $C=0$. The lemma takes the coefficient
bounds as input. It is used in the proof of `exceptionalFinite`.

If all parts vanish at a nonzero input, multiply that input by any nonzero
rational with valuation zero at each prime used. Every part still vanishes.
For the product $P$ of those primes, $(1+mP)/(1+nP)$ with natural $m,n$
is dense on the positive half-line. The negatives give the other half.

## How two primes encode arbitrarily many variables

For distinct primes the values $pD_p(x)/x=v_p(x)$ independently realize
any integer tuple. Substitution in the input polynomial, homogenization
and an extra factor of $x$ give one equation with zero always a solution.

To use only two primes, put $F_0=x$ and $F_{i+1}=F_i+6D_3(F_i)$.
For nonzero $x$ the ratio $t_i=F_{i+1}/F_i=1+2v_3(F_i)$ is an odd integer,
so no iterate vanishes. With $s_i=5D_5(F_i)/F_i$ we have

$$
t_{i+1}=t_i+2v_3(t_i),\qquad s_{i+1}-s_i=v_5(t_i).
$$

We can prescribe any finite string of nonnegative values $d_i=v_5(t_i)$.
Choose $K$ larger than every $d_i$. Work backwards with positive integers
$m_i$ intended to equal $v_3(t_i)$. Choose the last one freely. At each
earlier step impose

$$
m_i\equiv 3^{m_{i+1}}\pmod{3^{m_{i+1}+1}},\qquad
2m_i\equiv 5^{d_{i+1}}-5^{d_i}\pmod{5^K}.
$$

The Chinese remainder theorem gives a positive choice. Choose a positive
odd $t_0$ with valuation $m_0$ at 3 and residue $5^{d_0}$ modulo $5^K$,
then take $x=3^{(t_0-1)/2}$. The two summands in $t_{i+1}=t_i+2m_i$ have
distinct 3-adic valuations because $v_3(m_i)<m_i$ for positive $m_i$. Thus

$$
v_3(t_{i+1})=\min\{m_i,v_3(m_i)\}=v_3(m_i)=m_{i+1}.
$$

The second congruence propagates $t_{i+1}\equiv 5^{d_{i+1}}\pmod{5^K}$,
so induction gives the prescribed valuations. Each difference
$2s_{2j+1}-s_{2j}-s_{2j+2}=d_{2j}-d_{2j+1}$ now represents an arbitrary
integer. Clearing denominators and multiplying by $x$ finishes the encoding.

An integral zero gives a nonzero solution and hence density. Without one,
the sole solution is zero.

The certificate `HomOn {3, 5} (f.encodingDegree + 1) f.atTwoPrimes`
restricts all derivative generators to 3 and 5. Each variable uses three
ratios with degree-one numerators and denominators. Clearing denominators
adds degrees for both sums and products. Thus an expression with $N$
variable occurrences gives a homogeneous equation of degree $3N+1$,
counting the final factor of $x$. This degree depends on the expression
chosen for the polynomial.

[Emmons and Xiao, Theorem 11](https://cs.uwaterloo.ca/journals/JIS/VOL25/Xiao/xiao3.pdf#page=8)
prescribe lengths of runs of valuation increments equal to $-1$ under
iteration of a single $D_p$. Here the iteration uses $\mathrm{id}+6D_3$ as an
operator, and a second prime reads arbitrary nonnegative increments.

## Four nested derivatives

The branching construction uses both primes at each step.
For a word $w$ over $\{3,5\}$, start at
$y_{\varnothing}=x\ne 0$ and set
$$
t_w(p)=1+2v_p(y_w),\qquad
y_{wp}=y_w+2pD_p(y_w)=y_w t_w(p).
$$
The multipliers are odd integers, so every branch stays nonzero. Read
$e_{wpq}=v_q(y_{wp})-v_q(y_w)=v_q(t_w(p))$.
The key identity is $t_{wp}(q)=t_w(q)+2e_{wpq}$.

`Branching.prescribe` realizes **any sixteen nonnegative integers** as
the readings on words of length four. Given these targets $a_s$, work
backwards at lengths three and two. Set
$a_s=2^{B_s}3^{a_{s3}}5^{a_{s5}}$, choosing $B_s$ large enough that
$a_{wqr}>a_{wpqr}$ for both choices of the inserted letter $p$.
At the root, prescribe $t_{\varnothing}(p)=3^{a_{p3}}5^{a_{p5}}$
by setting $v_p(x)=(t_{\varnothing}(p)-1)/2$ for each prime.
This realizes all length-two targets. At each subsequent level,
the two summands in the key identity have distinct $r$-adic valuations
$a_{wqr}$ and $a_{wpqr}$. The smaller one gives exactly the desired
next reading.

Subtract one common reading from the other fifteen. Choosing the common
offset large enough realizes any tuple of fifteen integers.
For example, targets $-3,2,0$
can use the four readings $3,0,5,3$, with the first as the offset. Each reading
uses two ratios $qD_q(y)/y$ with at most three steps inside the derivative.
Clearing denominators and multiplying by $x$ gives degree $4N+1$ for
$N$ variable occurrences. `Branching.depthFourTest` proves the density
equivalence and the zero-only alternative for up to fifteen variables.
Its `Form` certificate bounds derivative nesting by four.

## An informal consequence for decidability

By the negative solution to Hilbert's tenth problem (MRDP), no algorithm
can decide density for these equations. Given an integer polynomial,
the rules above effectively produce a finite expression using only
$D_3,D_5$, scalar maps, sums and products. A density test would decide
whether the polynomial has an integer zero. The height bound controls
exceptions due to cancellation across degrees, while this obstruction
already occurs for one homogeneous equation.

Combining the depth-four encoding with [Sun's eleven-variable result](https://arxiv.org/abs/1704.03504)
rules out a density algorithm for depth at most four. Use eleven of the
fifteen available variables. The polynomial degree is unrestricted.
Lean verifies the depth bound and the reduction. The computability
argument and Sun's theorem are outside the comparison targets.

## Verification

Keep [the shared operators library](../shared/operators/) in this checkout.
Run these commands from the project directory with Lean 4.37.1.

```sh
lake exe cache get
lake build
../shared/compare.sh
```

The six intentional `sorry` placeholders are confined to the challenge.
The [comparison script](../shared/compare.sh) builds and exports locally
in a trusted checkout, then runs the kernel and statement checks in the
sandbox. See the [requirements](../shared/operators/#verification).

## Provenance and review

Gakuto Furuya directed the research. OpenAI Codex developed the arguments
and wrote the Lean proofs. An earlier ChatGPT review suggested the
binary tree construction for the depth bound.

The proofs build on the private `arithmetic-derivative` project at
`018c7e44ef10f18ee39ac135e79efa7a0fa31acb`. The [source hashes](source.sha256)
identify the original files before trimming the supporting lemmas and
extending the statements. Run `sha256sum -c SHA256SUMS` to check the
files distributed here.
Run the same command in `../shared/operators` for the shared files.

[Sources and review](formalization.yaml) · [Citation](CITATION.cff) · [Apache License 2.0](../../LICENSE)
