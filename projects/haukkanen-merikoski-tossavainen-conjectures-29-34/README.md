# Power equations and second derivatives in arithmetic partial differential equations

For a prime $p$, set $D_p(x)=xv_p(x)/p$ on nonzero rationals and
$D_p(0)=0$. We strengthen the conclusion of Conjecture 29 and refute
Conjecture 34 of [Haukkanen, Merikoski and Tossavainen](https://cs.uwaterloo.ca/journals/JIS/VOL19/Tossavainen/tossa6.pdf#page=18).

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Sources and scope](formalization.yaml)

## One finite set for all exponents

[Pandey and Saxena, Theorem 1](https://cs.uwaterloo.ca/journals/JIS/VOL20/Pandey/pandey10.pdf#page=2)
settled Conjecture 29 for $D_p(x)=a x^j$ with fixed nonzero rational $a$
and fixed integer $j$ outside $\{0,1\}$.

[uniformPowers](Solution.lean#L25) allows any operator $F$ built from
rational scalar maps and the $D_p$ by addition, subtraction and composition.
For fixed $F$ and $a\ne0$, the set of rational $x$ satisfying $F(x)=a x^j$
for **some** integer $j\ne1$ is finite. Excluding 1 matters since $F(x)=ax$
is allowed. Lean takes $0^0=1$ and negative powers of zero to be zero.
Excluding zero for negative powers does not affect finiteness.

Let $H$ be the maximum of the absolute numerator and positive denominator
in lowest terms. For $x\ne0$, the [operator estimates](../shared/operators/Operators.lean)
give $F(x)/x=z/m$ with fixed positive integer $m$ and an integer $z$
bounded in absolute value by a fixed polynomial in $1+\log H(x)$.
Thus $x^{j-1}=z/(ma)$. The [height of this power](../shared/operators/NumberTheory/RationalHeight/Finite.lean)
is $H(x)^{|j-1|}\ge H(x)$, so the same height bound works for all $j\ne1$.
Only finitely many rationals have bounded height.

## Density only at zero

[hmt34](Solution.lean#L31) proves that each system has a dense solution
set in the usual topology on the rationals at $a=0$ and a finite solution
set at every $a\ne0$.

The systems in Conjecture 34 are
$D_p(D_q(x))=D_q(D_p(x))=a$, $D_p(D_p(x))=a$ and
$D_p(D_p(x))+D_q(D_q(x))=a$. The joint condition in the first system
includes both orders of differentiation. The result also allows $p=q$.
At zero this recovers the three second-order cases of Theorem 33.
The first two systems at nonzero levels already follow from finiteness
of nonzero first-order fibers by taking inverse images twice, since
$D_p(0)=0$. For the mixed system, either order on its own already has a finite
solution set by `uniformPowers` with $j=0$.
The sum of the two second derivatives requires a separate argument.

At nonzero levels apply the power bound with $j=0$, taking $F$ to be
the indicated composition or sum. At zero every nonzero rational with
$v_p(x)=v_q(x)=0$ solves all three systems. Such inputs are dense since
the ratios $\pm(1+mpq)/(1+npq)$ with natural $m,n$ form arbitrarily
fine grids as $n$ grows.

A concrete example comes from
[Conjecture 34 of Haukkanen, Merikoski and Tossavainen](https://cs.uwaterloo.ca/journals/JIS/VOL19/Tossavainen/tossa6.pdf#page=19).
The only solutions of $D_2(D_2(x))=4$ are $4$ and $8/3$.
Indeed, put $y=D_2(x)$ and $b=v_2(y)$. Then $yb=8$, so $b+v_2(b)=3$.
Negative $b$ give a negative sum, and the only possibilities are $b=2,3$.
Likewise $a=v_2(x)$ satisfies $a+v_2(a)=b+1$. The sum cannot be 4,
so $b=2$, $y=4$ and $x=8/a$ with $a=2,3$.
At level zero the solution set contains every ratio of odd integers and is dense.

See also the [classification of polynomial systems](../arithmetic-partial-differential-equations/).

## Verification

Keep [the shared operators library](../shared/operators/) in this checkout.
Run these commands from the project directory with Lean 4.37.1.

```sh
lake exe cache get
lake build
../shared/compare.sh
```

The two intentional `sorry` placeholders are confined to the challenge.
The [comparison script](../shared/compare.sh) builds and exports locally
in a trusted checkout, then runs the kernel and statement checks in the
sandbox. See the [requirements](../shared/operators/#verification).

## Provenance and review

Gakuto Furuya directed the research. OpenAI Codex developed the arguments
and wrote the Lean proofs.

The proofs build on the private `arithmetic-derivative` project at
`b5b470f69df1e61572d15de5f29d79033742bb52`. The [source hashes](source.sha256)
identify the original files before trimming the supporting lemmas and
extending the statements. Run `sha256sum -c SHA256SUMS` to check the
files distributed here.
Run the same command in `../shared/operators` for the shared files.

[Sources and review](formalization.yaml) · [Citation](CITATION.cff) · [Apache License 2.0](../../LICENSE)
