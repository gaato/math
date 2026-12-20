# Shared arithmetic tensor geometry proofs

[Pasten bounds](../../pasten-conjecture-3-9/) and
[collision gaps](../../arithmetic-derivative-collision-gaps/) use the
same effective radical estimate. Each project imports this library
through its solution. Both challenges can be read and elaborated with
Mathlib alone.

## Source and scope

The 562 files under [OAI/](OAI/) are the transitive upstream imports
of the two copies of `DerivativeATG.Radical`. They come from
[OpenAI's Lean sources at d8a83e95](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI).
The [original license](OAI-LICENSE) is Apache 2.0.
The [revision](upstream/revision.txt) pins Lean 4.34.1 upstream.
The [compatibility patch](upstream/openai-math.patch) marks each of the
85 files modified for Lean and Mathlib 4.37.0. The same patch works with
4.37.1. It adjusts imports, names,
type inference and proofs. The remaining files are unchanged.

The entry points are the
[line nonvanishing](OAI/NumberTheory/ABC/Effective/Line/Nonvanishing.lean)
and [one-target](OAI/NumberTheory/ABC/Effective/OneTarget.lean) results,
combined by the [rational deduction](OAI/NumberTheory/ABC/Effective/Rational/Deduction.lean).
See the [statement](OAI/NumberTheory/ABC/Effective/Statement.lean) and
the [conversion to Mathlib's radical](../../pasten-conjecture-3-9/DerivativeATG/Radical.lean).
The port covers this proof chain. The mathematical background is in
[The abc conjecture](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-abc-conjecture-December-11-2026/paper.pdf).

To check the upstream files, set `upstream` to a local clone of
`openai/math` containing the pinned revision. From this directory, run
the following with Bash and GNU patch.

```bash
set -eo pipefail
tmp=$(mktemp -d .lake-audit.XXXXXXXX)
trap 'rm -rf -- "$tmp"' EXIT
rev=$(cat upstream/revision.txt)
mapfile -d '' -t files < <(find OAI -name '*.lean' -print0)
git -C "$upstream" archive "$rev:lean" LICENSE "${files[@]}" | tar -x -C "$tmp"
patch --batch --fuzz=0 -p1 -d "$tmp" < upstream/openai-math.patch
cmp OAI-LICENSE "$tmp/LICENSE"
for file in "${files[@]}"; do
  cmp "$file" "$tmp/$file"
done
```

## Local comparison

Keep `projects/shared/atg` in the checkout. Both applications use it as
a Lake path dependency. On Linux, run the commands below as a regular
user from either **application** directory with Elan, Bash, jq and
Bubblewrap installed.

### Compare local exports

For a quick check in a trusted checkout, run

```sh
lake exe cache get
../shared/compare.sh
```

[The script](../compare.sh) builds and exports locally, then compares
both exports in Lake's sandbox. Build one consumer at a time because
the two applications write to the same ATG build directory.

### Build from scratch in the sandbox

The standard Lean 4.37.1 sandbox hides sibling projects under the home
directory and only allows build output inside the application's `.lake`.
A nested path dependency alone would still write to `atg/.lake`.
The following Bash commands use GNU tar and sed to make a fresh copy
with ATG inside the project. Lake's `copy = true` puts the dependency
build in `.lake/packages/atg`. The Lean sources, dependency revisions
and `comparator.json` stay unchanged. Allow time to build Mathlib
and ATG from source.

```bash
(
  set -euo pipefail
  tmp=$(mktemp -d)
  trap 'rm -r -- "$tmp"' EXIT
  tar --exclude=.lake --exclude=.git -cf - . -C ../shared atg | tar -xf - -C "$tmp"
  cd "$tmp"
  sed -i 's|^path = "../shared/atg"$|path = "atg"\ncopy = true|' lakefile.toml
  jq '(.packages[] | select(.name == "atg")) |= (.dir = "atg" | .copy = true)' \
    lake-manifest.json > updated.json
  mv updated.json lake-manifest.json
  lake comparator
)
```

[Palomar's verifier](https://github.com/PalomarRegistry/PalomarSubmission/blob/376657d4d8127a301358b3f10bbcf535307ef954/scripts/verify_submission.py)
controls the checkout, build and exports separately. The submitted
projects use the shared path in this repository.
