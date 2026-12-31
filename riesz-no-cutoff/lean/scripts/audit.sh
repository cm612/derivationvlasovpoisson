#!/usr/bin/env bash
# Part B audit: forbidden words in the library, compilation of Challenge.lean, comparison of its statements with the
# library, and the axioms of the headline theorems and lemmas.
#
# usage: scripts/audit.sh
#   Build the library first with `lake build RieszChaos` in the directory above this one.
set -euo pipefail
PART=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
LIB=$PART
PARTA=$(cd -- "$PART/../../coulomb-cutoff-below-sqrtN/lean" && pwd)
LAKE=${LAKE:-lake}
cd -- "$LIB"

# The compiled library must belong to the present sources.
"$LAKE" build --no-build RieszChaos > /dev/null || { echo "build the library first: lake build RieszChaos" >&2; exit 1; }

# Forbidden words in code. Comments may mention them in backquotes.
if grep -rnE '\b(sorry|admit|native_decide)\b|^\s*(axiom|opaque|unsafe|extern)\b|implemented_by' RieszChaos RieszChaos.lean \
    | grep -vE '^[^:]*:[0-9]+:\s*(--|/-|\*)|`(sorry|admit|native_decide)`'; then
  echo "forbidden word in the library" >&2
  exit 1
fi

tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
# Challenge.lean imports only Mathlib; it is compiled into a temporary directory.
"$LAKE" env lean --root="$PART" -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -o "$tmp/Challenge.olean" "$PART/Challenge.lean"

# Names of the headline statements and of the lemmas which Challenge.lean states.
NAMES="RieszChaos.theorem_main RieszChaos.theorem_main_tv RieszChaos.theorem_main_contiguity \
RieszChaos.theorem_main_dichotomy RieszChaos.theorem_main_hilbertSchmidt RieszChaos.theorem_overlap \
RieszChaos.theorem_process RieszChaos.remark_timeShift RieszChaos.remark_gaussianWellDefined \
RieszChaos.lemma_micro_subcritical RieszChaos.lemma_micro_coulomb RieszChaos.lemma_micro_symbol \
RieszChaos.lemma_sign RieszChaos.lemma_mid RieszChaos.corollary_zero_tv \
RieszChaos.corollary_zero_contiguity RieszChaos.corollary_zero_process RieszChaos.corollary_zero_overlap \
RieszChaos.corollary_zero_subcritical RieszChaos.corollary_zero RieszChaos.concentration_criterion \
RieszChaos.concentration_weak_chaos RieszChaos.micro_symbol_flat RieszChaos.maxwell_layer \
RieszChaos.maxwell_layer_convergence RieszChaos.lemma_tubes RieszChaos.theorem_pathloss_gaussian \
RieszChaos.theorem_pathloss_mixture RieszChaos.theorem_pathloss RieszChaos.theorem_fixed_affinity_modulus \
RieszChaos.theorem_fixed_finite RieszChaos.theorem_fixed_distribution RieszChaos.corollary_short \
RieszChaos.corollary_dense RieszChaos.lemma_posterior RieszChaos.theorem_variant_tv \
RieszChaos.theorem_variant_finite RieszChaos.theorem_variant_supercritical RieszChaos.theorem_soft \
RieszChaos.lemma_backward RieszChaos.lemma_schatten RieszChaos.remark_limits_subcritical \
RieszChaos.remark_limits_coulomb RieszChaos.pathloss_maximum_necessary RieszChaos.pathloss_tv_necessary \
RieszChaos.corollary_dense_law RieszChaos.fixed_finite_tv RieszChaos.soft_full_law_iff \
RieszChaos.corollary_dense_law_data RieszChaos.ProofsB.dense_data_exists \
RieszChaos.theorem_fixed_prescribed RieszChaos.corollary_short_choice"

# 1. Statements: each name of Challenge.lean is compared with the library (the library is imported at level exported).
#    The directory of Challenge.olean comes after the library path, so that it cannot shadow the library.
export NAMES COMPOUT="$tmp" SCRIPT="$PART/scripts/CompareStatements.lean"
"$LAKE" env bash -c 'export LEAN_PATH="$LEAN_PATH:$COMPOUT"; lean --run "$SCRIPT" Challenge RieszChaos $NAMES'

# 2. Axioms: a module which publicly imports the library and states #print axioms for each name.
{
  echo "module"
  echo
  echo "public import RieszChaos"
  echo
  for n in $NAMES; do echo "#print axioms $n"; done
} > "$tmp/Axioms.lean"
"$LAKE" env lean --root="$tmp" "$tmp/Axioms.lean" > "$tmp/axioms.out"
cat "$tmp/axioms.out"
bad=$(grep -c "sorryAx\|depends on axioms" "$tmp/axioms.out" || true)
nonstd=$(grep "depends on axioms" "$tmp/axioms.out" \
  | grep -vE "depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$" || true)
if [ -n "$nonstd" ] || [ "$bad" -ne "$(echo $NAMES | wc -w)" ]; then
  echo "non-standard axioms or missing output" >&2
  exit 1
fi

# 3. Every compiled module of Parts A and B: no axiom, no sorryAx, no compiler axiom.
"$LAKE" env lean --run "$PART/scripts/Scan.lean" "$LIB/.lake/build/lib/lean/RieszChaos" \
  "$PARTA/.lake/build/lib/lean/CoulombCutoff"

echo "audit passed"
