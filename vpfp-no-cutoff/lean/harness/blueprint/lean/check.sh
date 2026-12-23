#!/usr/bin/env bash
# Compiles the statement files (only `sorry` warnings expected) into .lake/blueprint, in dependency order.
# Usage, from the package root, after the library modules they import are built: bash harness/blueprint/lean/check.sh [names]
set -euo pipefail
out="$PWD/.lake/blueprint"; mkdir -p "$out"
names=("$@"); [ ${#names[@]} -gt 0 ] || names=(Dynkin Hierarchy Girsanov Limit Stops Endgame Forward EMoll LimitD InitY Yineq LimitM)
for m in "${names[@]}"; do
  echo "== $m"
  lake env bash -c "LEAN_PATH=\$LEAN_PATH:$out lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o $out/$m.olean -i $out/$m.ilean harness/blueprint/lean/$m.lean" | { grep -v "declaration uses" || true; }
done
