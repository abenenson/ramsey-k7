#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# Check the required names before building.
sed -n 's/^#print axioms //p' scripts/Axioms.lean | diff -u scripts/axioms.txt -

export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
python3 scripts/sequence.py
lake build --wfail
lake env lean -DwarningAsError=true scripts/Controls.lean
lake env lean -DwarningAsError=true scripts/Consumer.lean

# The script proofs have a separate, ordered audit. Lean can wrap long lists.
lake env lean -DwarningAsError=true scripts/Remarks.lean | awk '
function require_name(name, axioms) {
  if (!axioms) axioms = "propext, Classical.choice, Quot.sound"
  expected = expected "\047" name "\047 depends on axioms: [" axioms "] "
}
BEGIN {
  p = "RamseySeven.Remarks.ParityCutoffs."
  u = "RamseySeven.Remarks.UnequalSample."
  priv = "_private.scripts.Remarks.0."
  require_name(p "loopLoss_even_iff")
  require_name(priv p "odd_loss")
  require_name(priv p "odd_denominator_mono")
  require_name(p "loopLoss_odd_iff")
  require_name(p "coarse_iff")
  require_name(p "loopLoss_eventually")
  require_name(p "loopLoss_last_failure")
  require_name(u "X")
  require_name(u "Y")
  require_name(u "admissible")
  require_name(priv u "fields", "propext")
  require_name(priv u "evaluated")
  require_name(priv u "pX")
  require_name(priv u "bX")
  require_name(priv u "wX")
  require_name(priv u "oX")
  require_name(priv u "pY")
  require_name(priv u "bY")
  require_name(priv u "wY")
  require_name(priv u "oY")
  require_name(u "Lowest")
  require_name(u "rateX")
  require_name(u "rateY")
  require_name(u "intercept")
  require_name(u "slope")
  require_name(u "slope_neg")
  require_name(u "root")
  require_name(u "sample")
  require_name(u "affine_sum")
  require_name(u "at_root")
  require_name(u "positive_iff")
  require_name(u "ceiling")
  require_name(u "target_below")
  require_name(u "root_range")
}
{
  print
  for (i = 1; i <= NF; i++) actual = actual $i " "
}
END {
  if (actual != expected) {
    print "Unexpected Remarks axiom report" > "/dev/stderr"
    exit 1
  }
}'

actual=$(lake env lean -DwarningAsError=true scripts/Axioms.lean)
printf '%s\n' "$actual"
expected=$(awk '{
  choice = ($1 ~ /\.(allPairs|pairCover|doneMotion|scores)$/ ? "" : "Classical.choice, ")
  print "\047" $1 "\047 depends on axioms: [propext, " choice "Quot.sound]"
}' scripts/axioms.txt)
if [[ -z $expected || $actual != "$expected" ]]; then
  echo "Unexpected axiom report" >&2
  exit 1
fi
