#!/usr/bin/env bash
# The optional --fresh flag includes the imported Lean and Mathlib modules.
set -euo pipefail
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
cd "$(dirname "$0")"
python3 -I check.py
cd lean
lean --version
lake build Cofactors
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean -DautoImplicit=false Check.lean | tee "$log"
python3 - "$log" <<'PY'
import re
import sys

with open(sys.argv[1], encoding="utf-8") as source:
    report = source.read()
    got = re.findall(r"'(.*?)' depends on axioms: \[(.*?)\]", report)
    got.extend((name, "") for name in re.findall(r"'(.*?)' does not depend on any axioms", report))
expected = {'Cofactors.divisibility', 'Cofactors.equality', 'Cofactors.balanced_equality'}
if {name for name, _ in got} != expected:
    raise SystemExit("Missing conclusion in the axiom report")
for name, axioms in got:
    if axioms and not set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("Unexpected axioms in " + name)
print("Axiom lists checked.")
PY
lake env leanchecker -v Cofactors
echo "Replay of all local modules passed."
if [[ "${1:-}" = --fresh ]]; then
  lake env leanchecker --fresh -v Cofactors
  echo "Transitive replay passed."
fi
