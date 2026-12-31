#!/usr/bin/env bash
# Axiom audit of the long manuscript (rev3): headline theorems, remarks, sharpness.
# Rejects any axiom outside propext, Classical.choice, Quot.sound (hence any `sorry`).
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
cd "$root"
lake_cmd=${LAKE:-"$root/scripts/lake"}
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

cat > "$tmp/declarations" <<'LIST'
CoulombCutoff.long_main_holds
CoulombCutoff.visits_holds
CoulombCutoff.fluct_holds
CoulombCutoff.log_correction_holds
CoulombCutoff.paths_holds
CoulombCutoff.long_hypotheses_satisfiable
CoulombCutoff.trajectory_lower_bound
CoulombCutoff.trajectory_constant_lower_bound
CoulombCutoff.isLongDatum_of_decay_holder
CoulombCutoff.remark2i_values
CoulombCutoff.remark2i_dispersion
CoulombCutoff.remark2ii_entropy
CoulombCutoff.remark2ii_general
CoulombCutoff.aemeasurable_wasserstein1_pathEmpirical
CoulombCutoff.remark7_holds
CoulombCutoff.remark8_holds
CoulombCutoff.remark9_upper
CoulombCutoff.remark9_lower
CoulombCutoff.remark9_lln
CoulombCutoff.fournierGuillin_W1
CoulombCutoff.encounterCountLimit_holds
CoulombCutoff.fluctuationPathLimit_holds
CoulombCutoff.bump_isLongDatum
LIST

{
  printf 'import CoulombCutoff\n'
  while IFS= read -r name; do printf '#print axioms %s\n' "$name"; done < "$tmp/declarations"
} > "$tmp/Rev3Audit.lean"

"$lake_cmd" build CoulombCutoff
"$lake_cmd" env lean -DautoImplicit=false -DrelaxedAutoImplicit=false "$tmp/Rev3Audit.lean" 2>&1 |
  awk -v listfile="$tmp/declarations" -f scripts/check-axiom-audit.awk
