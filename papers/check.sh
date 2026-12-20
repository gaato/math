#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

# A clean output directory keeps a local check from replacing a local PDF.
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
for source in */main.tex; do
  (
    paper=${source%/*}
    echo "Checking $paper"
    cd "$paper"
    chktex -q -l ../.chktexrc main.tex
    # lacheck can report problems while returning success.
    diagnostics=$(lacheck main.tex 2>&1) || { echo "$diagnostics"; exit 1; }
    if [[ -n "$diagnostics" ]]; then
      echo "$diagnostics"
      exit 1
    fi
    latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error \
      -outdir="$out/$paper" main.tex
    # First-pass reference warnings can disappear after latexmk reruns TeX.
    if grep -E 'Warning:|Overfull|Missing character:' "$out/$paper/main.log"; then
      exit 1
    fi
  )
done
