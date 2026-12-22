# Lean proofs for the arithmetic derivative papers

[Find a theorem in the proof index](INDEX.md) · [Build and test](#build-and-test) · [Optional proofs](#optional-proofs)

The [index](INDEX.md) links 65 comparison targets in the twelve
[standalone projects](../) and 98 library references in the drafts to
their Lean sources. Two results have proofs in both the first project
and the library.

For example, the direct proof of Conjecture 15 in
[Hexagon v1](https://hexagonmath.org/2612.04826v1) uses three outputs.
[Palomar v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000015&version=1)
covers that proof and the general collision argument over the integers.
Both the [current project](../ufnarovski-ahlander-conjectures-15-16/Solution.lean)
and [this library](ArithmeticDerivative/Conjectures/Collisions/Positive.lean#L97)
also give the proof using just the output 1. The library has its own tests
and no Palomar registration.

| Topic | Library entry point or comparison project |
| --- | --- |
| [Integer and rational values](INDEX.md#collisions) | [Collisions](PaperProofs/Collisions.lean) |
| [Growth rates at collisions](INDEX.md#growth-rates) | [Comparison project](../arithmetic-derivative-collisions/) |
| [Maximal growth and distance](INDEX.md#distances) | [Distances](PaperProofs/Distances.lean) |
| [Accuracy and cost at a fixed ratio](INDEX.md#accuracy) | [Comparison project](../collision-ratio-accuracy/) |
| [Log-periodic counts and gap distributions](INDEX.md#gap-laws) | [GapLaws](PaperProofs/GapLaws.lean) |
| [Finite or dense solution sets](INDEX.md#operators) | [Operators](PaperProofs/Operators.lean) |
| [Multiplicities and sharp bounds](INDEX.md#multiplicities) | [Multiplicities](PaperProofs/Multiplicities.lean) |
| [Ranks and ties for rational targets](INDEX.md#rational-fibers) | [Fibers](PaperProofs/Fibers.lean) |
| [Shift recovery and prime-power spacing](INDEX.md#correlations) | [Correlations](PaperProofs/Correlations.lean) |
| [Small derivatives on primitive sums](INDEX.md#small-derivatives) | [Weights](PaperProofs/Weights.lean) |
| [Small radicals and neighbours of powers](INDEX.md#radicals) | [Radicals](PaperProofs/Radicals.lean) |

## Build and test

Use Elan with the pinned Lean and Mathlib 4.37.1. From this directory,
build one topic or the full library.

```sh
lake exe cache get PaperProofs Tests
lake --wfail build PaperProofs.Collisions
lake --wfail build
lake --wfail test
```

To read a statement in Lean after the targeted build, use e.g.

```lean
import PaperProofs.Collisions

#check ArithmeticDerivative.Collision.PositiveRule.misses_one
#check ArithmeticDerivative.Collision.Rational.exists_injective
```

The [reference test](Tests/References.lean) resolves the 98 library entries
and 26 supporting results through the module interface. The [driver](Tests.lean)
loads their bodies, checks that they are theorems and audits every declaration
in the two core libraries for transitive dependencies on axioms. The allowed
axioms are `propext`, `Classical.choice` and `Quot.sound`.

The index calls out hypotheses such as the prime-cluster and power-equation
estimates. Such hypotheses are arguments to Lean theorems. An axiom audit
does not prove those hypotheses or check the correspondence with the text.

## Optional proofs

These two Lake workspaces each depend on the parent library. Run their
commands separately from this directory. Each has its own lockfile and
test driver. The default build uses neither dependency.

* [Hex](hex/) checks the primality of $487^{487}-30$ and applies it to
  the lower bound for a uniform cutoff in the rational fiber problem.
  A C compiler is needed for the arithmetic routines.
* [ATG](atg/) uses the [shared port](../shared/atg/) to supply the height
  input for the injective example and the radical estimate for small
  derivatives. Keep that sibling directory in the checkout.

## Source and review status

The proof modules and build inputs listed in
[SHA256SUMS](SHA256SUMS) are an extract of the `arithmetic-derivative`
research project at `fb4c5115dc560798a9dde6c98df8bd1de09413a9`.
Two test files in the manifest, `Tests/Audit.lean` and `hex/HexTests.lean`,
have been adapted here for the Lean module system. The audit reads private
proof bodies, including those in transitive imports.
The source paths are unchanged except for
[`atg/DerivativeATG/Injective.lean`](atg/DerivativeATG/Injective.lean),
copied from `atg/edge437/DerivativeATG/Injective.lean` for this ATG workspace.
Earlier drafts identified the full set of research build inputs by the
digest prefix `e92af91721ab`. The checksum file covers the selected
files as distributed here. Run `sha256sum --strict -c SHA256SUMS` in this directory.
The topic modules, reference checks and optional ATG application combining
the two bounds belong to this distribution.

Gakuto Furuya directed the research. OpenAI's GPT-6.3 Astra in Codex
developed the mathematical arguments and Lean proofs with contributions
from AI reviews described in the papers. The supplemental proofs have
not undergone independent human peer review. To cite a proof, give the
repository revision, the module and the fully qualified declaration name.
