#!/usr/bin/env bash
# Check Part D. Run `lake build RepulsiveChaos` first; `Challenge.lean` is compiled here.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
LAKE=${LAKE:-lake}
# The compiled files must belong to the present sources.
"$LAKE" build --no-build RepulsiveChaos > /dev/null || { echo "run \`lake build RepulsiveChaos\` first" >&2; exit 1; }
# Comments may name a forbidden word in backquotes; the axioms are checked below in any case.
if grep -rnE '\b(sorry|admit|native_decide)\b|^\s*(axiom|opaque|unsafe|extern|partial def)\b|implemented_by' RepulsiveChaos RepulsiveChaos.lean | grep -vE '^[^:]*:[0-9]+:\s*(--|/-)|`sorry`'; then
  echo "forbidden word in the library" >&2; exit 1
fi
tmp=$(mktemp -d); trap 'rm -rf -- "$tmp"' EXIT
"$LAKE" env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$tmp/Challenge.olean" -i "$tmp/Challenge.ilean" Challenge.lean
# The claims of Challenge.lean are those of the library, term by term; the axioms of the proof.
"$LAKE" env bash -c 'LEAN_PATH="$0:$LEAN_PATH" lean --run scripts/CompareStatements.lean Challenge RepulsiveChaos \
  RepulsiveChaos.repulsive_claims' "$tmp"
echo "audit passed"
