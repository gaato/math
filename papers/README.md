# Papers

A paper can draw on several [Lean formalizations](../formalizations/).
Each paper's formal verification section identifies the corresponding
theorems and links to the proof versions it uses.

## Collisions for integer-valued arithmetic derivatives

[LaTeX source](integer-valued-collisions/main.tex) · [Lean proofs](../formalizations/ufnarovski-ahlander-conjectures-15-16/) · [Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000015&version=1)

Every integer-valued function on the positive integers satisfying the
product rule takes equal values at $cn$ and $c(n+1)$ for some positive integers $c,n$.
The paper also gives a direct proof of Conjecture 15 using only the
outputs 1, 2 and 3.

The source includes its bibliography. To build the paper from this directory,
use pdfLaTeX with KOMA-Script, New PX, mathtools, amsthm, thmtools, microtype,
hyperref and cleveref installed.

```sh
cd integer-valued-collisions
latexmk -pdf main.tex
```
