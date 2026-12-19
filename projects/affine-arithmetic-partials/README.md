# Sharp multiplicity thresholds for affine arithmetic partial differential equations

**How many rational solutions can a linear equation have?** For a prime
$p$, the arithmetic partial derivative is $D_p(x)=xv_p(x)/p$ for
$x\ne0$, with $D_p(0)=0$. Here $v_p$ counts factors of $p$ in the
numerator minus those in the denominator.

[Choque, Theorem 4.5](https://cmat.umsa.bo/revmat/rbm4/rchoque_ecuaciones.pdf#page=4)
asserts that $D_p(x)=ax+b$ has exactly two rational solutions when
$a,b$ are nonzero and both have valuation zero. Consider $D_2(x)=1-5x$.

| $x$ | $v_2(x)$ | $D_2(x)=1-5x$ |
|---|---|---|
| $1/5$ | $0$ | $0$ |
| $2/11$ | $1$ | $1/11$ |
| $1/4$ | $-2$ | $-1/4$ |

The proof in the paper excludes valuations other than zero and one.
In the third row the factor $v_2(x)=-2$ is itself divisible by 2.
[threeSolutions](Solution.lean#L160) proves that the table is exhaustive.
It also contradicts the degree-one case of the bound in Theorem 4.4.

## The first coefficient for each count

Fix any prime $p$. Among all natural $A$, how soon does
$D_p(x)=1-Ax$ have at least $k+2$ rational solutions? Define

$$
A_0=1,\qquad A_{k+1}=A_k+p^{pA_k}.
$$

[leastCoefficient](Solution.lean#L173) proves that every such equation
has finitely many solutions and the first coefficient reaching the
threshold is $A_k$. At that coefficient there are **exactly** $k+2$
solutions, and $p$ does not divide $A_k$. For $p=2$ the first three
thresholds are $1,5,1029$. Thus the number of solutions is unbounded
even with the prime and constant term fixed and both coefficients units.

## Why the recurrence works

Set $c=p^{pA}$. Since $D_p(c)=Ac$, the product rule gives

$$
D_p(x)=1-Ax \iff D_p(cx)=c.
$$

[Scaling](Solution.lean#L97) is bijective on the rationals. To count
the inputs $y=cx$, write $T=1+pA$ and $t=v_p(y)$. Then $yt=pc$,
so $t\ne0$ and $t+v_p(t)=T$. With $r=v_p(t)$, the
[eligible indices](Solution.lean#L62) are precisely the integers $r\ge0$
such that $T-r\ne0$ and $v_p(T-r)=r$. Each recovers one $y=pc/(T-r)$.

Two eligible indices $r<s$ satisfy $p^r\mid s-r$, hence $s\ge r+p^r$.
For positive $T$, every eligible $r$ also satisfies $T\ge r+p^r$.
Indeed $r\ge T$ would force $0<r-T<p^r$ despite divisibility.
So $j$ indices require $T\ge R_j$, where $R_0=0$ and
$R_{i+1}=R_i+p^{R_i}$. This is the recurrence of
[Emmons and Xiao, Lemma 19](https://cs.uwaterloo.ca/journals/JIS/VOL25/Xiao/xiao3.pdf#page=12).
At $T=R_j$ the indices $R_0,\ldots,R_{j-1}$ all work, since
$R_j-R_i$ is $p^{R_i}$ times a unit. Finally $1+pA_k=R_{k+2}$,
giving both attainment and [minimality](Solution.lean#L148).

## Verification and provenance

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Metadata](formalization.yaml) · [Citation](CITATION.cff)

For a local build with Lean and Mathlib 4.37.1, run the following here.

```sh
lake exe cache get
lake build
```

For a sandboxed build and comparison, run `lake comparator` as a regular
user on Linux with Bubblewrap in a fresh checkout before creating
`.lake`. The two intentional `sorry` placeholders are in the challenge.

The proof adapts the single-prime index calculation used in
[simultaneous arithmetic partials](../simultaneous-arithmetic-partials/).
The two supporting modules in [NumberTheory](NumberTheory/ValuationEquations/)
come from the private research repository. All proofs are included here.
