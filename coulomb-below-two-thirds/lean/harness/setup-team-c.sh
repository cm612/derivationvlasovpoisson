#!/usr/bin/env bash
# Environment for Part F: Lean 4.37.0, Mathlib v4.37.0 (cache), shared packages for Parts A, D, F.
# Run from any directory, once per container (needs internet; about 20 GB of disk). Safe to repeat.
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd -P)
A="$root/coulomb-cutoff-below-sqrtN/lean"; D="$root/coulomb-repulsive/lean"; F="$root/coulomb-below-two-thirds/lean"
missing=""
for c in curl sha256sum tar unzstd cc git flock python3; do command -v "$c" >/dev/null 2>&1 || missing="$missing $c"; done
if [ -n "$missing" ]; then
  sudo=""; [ "$(id -u)" = 0 ] || sudo="sudo"
  $sudo apt-get update -qq && $sudo apt-get install -y -qq zstd curl git gcc libc6-dev util-linux python3
fi
[ -f "$A/.toolchains/.coulomb-cutoff-ready" ] || bash "$A/scripts/bootstrap-lean.sh"
export PATH="$A/scripts:$PATH"
for P in "$D" "$F"; do mkdir -p "$P/.lake"; [ -e "$P/.lake/packages" ] || ln -s "$A/.lake/packages" "$P/.lake/packages"; done
mapfile -t mods < <(grep -rhE '^(public )?(meta )?import Mathlib' "$A" "$D" "$F" --include='*.lean' --exclude-dir=.lake --exclude-dir=.toolchains | awk '{print $NF}' | sort -u)
( cd "$A" && for i in 1 2 3 4 5; do lake exe cache get "${mods[@]}" && exit 0; done; exit 1 )
echo "Ready. In every shell:  export PATH=\"$A/scripts:\$PATH\"; cd \"$F\""
