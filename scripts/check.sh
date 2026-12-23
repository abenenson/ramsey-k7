#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# Prebuild missing modules in dependency order. Lake checks freshness again
# on the whole library, including any modules already on disk.
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
targets=$(python3 scripts/sequence.py)
for target in $targets; do
  if [[ ! -f ".lake/build/lib/lean/${target//.//}.olean" ]]; then
    lake build --wfail "$target"
  fi
done
lake build --wfail
lake env lean -DwarningAsError=true scripts/Controls.lean
lake env lean -DwarningAsError=true scripts/Consumer.lean
actual=$(lake env lean -DwarningAsError=true scripts/Axioms.lean)
printf '%s\n' "$actual"
expected=$(awk '/^#print axioms / {
  choice = ($3 ~ /\.(allPairs|pairCover|doneMotion|scores)$/ ? "" : "Classical.choice, ")
  print "\047" $3 "\047 depends on axioms: [propext, " choice "Quot.sound]"
}' scripts/Axioms.lean)
if [[ -z $expected || $actual != "$expected" ]]; then
  echo "Unexpected axiom report" >&2
  exit 1
fi

if [[ -n ${STATEMENT_LINT:-} ]]; then
  python3 "$STATEMENT_LINT" run --strict --project . --module RamseySeven \
    --decl RamseySeven.convergence:0 \
    --decl RamseySeven.Short.lower:0 \
    --decl RamseySeven.Short.iid:5 \
    --decl RamseySeven.Short.finite:4 \
    --decl RamseySeven.Frontier.lower:0 \
    --decl RamseySeven.Frontier.iid:5 \
    --decl RamseySeven.Frontier.finite:4 \
    --decl RamseySeven.Short.strict:0 \
    --decl RamseySeven.Short.refined:4 \
    --decl RamseySeven.Frontier.strict:0 \
    --decl RamseySeven.Frontier.refined:4 \
    --decl RamseySeven.Mark.Short.ceiling:2 \
    --decl RamseySeven.Mark.Frontier.ceiling:2 \
    --decl RamseySeven.Mark.Frontier.deletion:0 \
    --decl RamseySeven.Mark.Frontier.deletion_fails:0 \
    --decl RamseySeven.Mark.Obstruction.Short.complete:0 \
    --decl RamseySeven.Mark.Obstruction.Frontier.complete:0 \
    --decl RamseySeven.Mark.Obstruction.Short.obstruction:3 \
    --decl RamseySeven.Mark.Obstruction.Frontier.obstruction:3 \
    --decl RamseySeven.Variation.Square.descent:4 \
    --decl RamseySeven.Mark.Tensor.nonneg:7 \
    --decl RamseySeven.Mark.Tensor.margins:0 \
    --decl RamseySeven.Mark.Tensor.separation:0
fi
