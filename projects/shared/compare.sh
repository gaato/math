#!/usr/bin/env bash
# Run from a consuming project. The build and exports use the local
# environment. Only the comparison runs in Lake's sandbox.
set -euo pipefail

if [[ $(<lean-toolchain) != leanprover/lean4:v4.37.0 ]]; then
  echo "Check the list of primitive targets against this Lean version." >&2
  exit 1
fi

# These configurations have no definition holes. Include the quotient
# primitives and the list in Lake/CLI/Check.lean at v4.37.0.
names=$(jq -er '
  select(.challenge_module == "Challenge" and .solution_module == "Solution"
    and (.definition_names // []) == [] and (.theorem_names | length) > 0)
  | .theorem_names[], .permitted_axioms[]
' comparator.json)
mapfile -t declarations <<< "$names"
targets=(
  Quot Quot.mk Quot.lift Quot.ind
  "${declarations[@]}"
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
  List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
)

lake build Challenge Solution
tmp=$(mktemp -d .lake/compare.XXXXXXXX)
trap 'rm -rf -- "$tmp"' EXIT
for module in Challenge Solution; do
  lake env leanexport "$module" -- "${targets[@]}" > "$tmp/$module.export"
done
lake comparator --challenge-from-export "$tmp/Challenge.export" \
  --solution-from-export "$tmp/Solution.export"
