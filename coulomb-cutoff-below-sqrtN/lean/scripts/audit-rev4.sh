#!/usr/bin/env bash
# A scoped development check, not the combined rev3/rev4 release audit.
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
cd "$root"
lake_cmd=${LAKE:-"$root/scripts/lake"}
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

cat > "$tmp/declarations" <<'LIST'
CoulombCutoff.shortMainStatement_holds
CoulombCutoff.shortMainNonVacuity_holds
CoulombCutoff.fluctuation_clt_holds
CoulombCutoffChallenge.coulomb_cutoff_below_sqrtN
LIST

{
  printf 'import CoulombCutoff.MainTheorem\n'
  printf 'import CoulombCutoff.Short.S5Consequences.Fluctuations\n'
  printf 'import Solution\n'
  while IFS= read -r name; do printf '#print axioms %s\n' "$name"; done < "$tmp/declarations"
} > "$tmp/Rev4Audit.lean"

python3 scripts/check-solution-text.py
"$lake_cmd" build Solution +CoulombCutoff.MainTheorem +CoulombCutoff.Short.S5Consequences.Fluctuations
"$lake_cmd" env lean -DautoImplicit=false -DrelaxedAutoImplicit=false "$tmp/Rev4Audit.lean" 2>&1 |
  awk -v listfile="$tmp/declarations" -f scripts/check-axiom-audit.awk
