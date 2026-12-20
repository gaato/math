# Papers

A paper can draw on several [Lean formalizations](../projects/).
Each paper's formal verification section identifies the corresponding
theorems and links to the proof versions it uses.

This directory tracks LaTeX sources. For papers published on Hexagon,
the versioned Hexagon record provides the PDF for that version.

## Integer-valued arithmetic derivatives are never injective

[Hexagon v1](https://hexagonmath.org/2612.04826v1) · [LaTeX source](integer-valued-collisions/main.tex) · [Lean proofs](../projects/ufnarovski-ahlander-conjectures-15-16/) · [Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000015&version=1)

Every integer-valued function on the positive integers satisfying the
product rule takes equal values at $cn$ and $c(n+1)$ for some positive integers $c,n$.
The paper also gives a direct proof of Conjecture 15 using only the
outputs 1, 2 and 3.

This paper and its LaTeX source are licensed under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The rest of the repository,
including the Lean proofs, uses the [Apache License 2.0](../LICENSE)
unless otherwise noted.

The source includes its bibliography. To build the paper from this directory,
use pdfLaTeX with KOMA-Script, New PX, mathtools, amsthm, thmtools, microtype,
hyperref and cleveref installed.

```sh
cd integer-valued-collisions
latexmk -pdf main.tex
```

## Checking all papers

From the repository root, run `bash papers/check.sh` with ChkTeX, lacheck
and latexmk installed. The script builds each paper in a fresh directory
so local PDFs stay untouched. It checks the final log for warnings,
missing characters and overfull boxes. Before submitting a revision,
inspect the page breaks, cross-references and mathematical notation.
