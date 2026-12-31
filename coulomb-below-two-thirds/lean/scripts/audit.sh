#!/usr/bin/env bash
# Check Part F. Run `lake build ChaosF` first; `Challenge.lean` is compiled here.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
LAKE=${LAKE:-lake}
# The compiled files must belong to the present sources.
"$LAKE" build --no-build ChaosF > /dev/null || { echo "run \`lake build ChaosF\` first" >&2; exit 1; }
# Comments may name a forbidden word in backquotes; the axioms are checked below in any case.
if grep -rnE '\b(sorry|admit|native_decide)\b|^\s*(axiom|opaque|unsafe|extern|partial def)\b|implemented_by' ChaosF ChaosF.lean | grep -vE '^[^:]*:[0-9]+:\s*(--|/-)|`sorry`'; then
  echo "forbidden word in the library" >&2; exit 1
fi
tmp=$(mktemp -d); trap 'rm -rf -- "$tmp"' EXIT
"$LAKE" env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$tmp/Challenge.olean" -i "$tmp/Challenge.ilean" Challenge.lean
# The claims of Challenge.lean are those of the library, term by term; the axioms of the proof.
"$LAKE" env bash -c 'LEAN_PATH="$0:$LEAN_PATH" lean --run scripts/CompareStatements.lean Challenge ChaosF \
  ChaosF.exponent_899685 ChaosF.main_result ChaosF.main_chaos ChaosF.main_trajectories ChaosF.main_thermal \
  ChaosF.thermal_all ChaosF.main_flux ChaosF.main_core_work ChaosF.main_weak ChaosF.main_example \
  ChaosF.main_tagged_core ChaosF.main_smooth_core ChaosF.main_signed_flux ChaosF.main_clt ChaosF.main_thermal_further \
  ChaosF.main_thermal_clt ChaosF.main_thermal_example ChaosF.flow_general ChaosF.density_general ChaosF.tail_barrier \
  ChaosF.tail_barrier_pair ChaosF.tail_barrier_at_q ChaosF.gaussian_barrier ChaosF.gaussian_barrier_uncut \
  ChaosF.gaussian_barrier_at_q ChaosF.barrierForce_flowKernel ChaosF.main_tagged_radius \
  ChaosF.main_tagged_radius_tendsto ChaosF.smooth_core_exists ChaosF.gaussian_barrier_exp \
  ChaosF.tail_barrier_confidence' "$tmp"
echo "audit passed"
