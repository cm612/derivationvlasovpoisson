#!/usr/bin/env bash
# Check Part C. Run `lake build VPFPChaos` first; `Challenge.lean` is compiled here.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
LAKE=${LAKE:-lake}
if grep -rnE '\b(sorry|admit|native_decide)\b|^\s*(axiom|opaque|unsafe|extern|partial def)\b|implemented_by' VPFPChaos VPFPChaos.lean | grep -vE '^[^:]*:[0-9]+:\s*(--|/-)'; then
  echo "forbidden word in the library" >&2; exit 1
fi
tmp=$(mktemp -d); trap 'rm -rf -- "$tmp"' EXIT
"$LAKE" env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$tmp/Challenge.olean" -i "$tmp/Challenge.ilean" Challenge.lean
# The claims of Challenge.lean are those of the library, term by term.
"$LAKE" env bash -c 'LEAN_PATH="$0:$LEAN_PATH" lean --run scripts/CompareStatements.lean Challenge VPFPChaos \
  VPFPChaos.VPFPMainStatement VPFPChaos.RepulsionNoExplosionPart VPFPChaos.RepulsiveIIDBoundClaim VPFPChaos.OccupationClaim' "$tmp"
# The proofs and their axioms.
printf '%s\n' 'import VPFPChaos' \
  'example : VPFPChaos.VPFPMainStatement := VPFPChaos.Endgame.vpfp_main' \
  'example : VPFPChaos.RepulsionNoExplosionPart := VPFPChaos.Stops.repulsion_no_explosion' \
  'example : VPFPChaos.RepulsiveIIDBoundClaim := VPFPChaos.Endgame.repulsive_iid_bound' \
  '#print axioms VPFPChaos.Endgame.vpfp_main' \
  '#print axioms VPFPChaos.Stops.repulsion_no_explosion' \
  '#print axioms VPFPChaos.Endgame.repulsive_iid_bound' > "$tmp/Axioms.lean"
"$LAKE" env lean "$tmp/Axioms.lean" | tee "$tmp/axioms.txt"
if grep "depends on axioms" "$tmp/axioms.txt" | grep -v '\[propext, Classical.choice, Quot.sound\]'; then
  echo "a proof uses an axiom which is not standard" >&2; exit 1
fi
[ "$(grep -c 'depends on axioms' "$tmp/axioms.txt")" = 3 ]
echo "audit passed; OccupationClaim is stated and not yet proved"
