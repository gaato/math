# Arithmetic partial operators

[Operators.lean](Operators.lean) proves height bounds and equivariance
under multiplication by rational units at the primes used by an operator.
The [classification](../../arithmetic-partial-differential-equations/) and
[power equations](../../haukkanen-merikoski-tossavainen-conjectures-29-34/) use these
lemmas through a Lake path dependency.

## Verification

Build the two projects one at a time because they write to the same library
build directory. From either project in a trusted checkout, use Elan,
Bash, jq and Bubblewrap as an unprivileged Linux user.

```sh
lake exe cache get
../shared/compare.sh
```

The default Lean 4.37.1 Comparator build sandbox cannot see the sibling
library. The [script](../compare.sh) builds and exports locally and passes
the exports to the sandboxed Comparator. Palomar runs its own verification.
