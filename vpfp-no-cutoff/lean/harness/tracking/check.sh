#!/usr/bin/env bash
# check.sh : one check of the library for VPFP-tracking.tex, for the team and for the chief. Ends with "check: PASS" or "check: FAIL".
set -uo pipefail
cd "$(dirname "$0")/../.."
FROZEN=8c6a3c6de5ea9fe40bd7c61d45518504654ee002ca4caa91707f770f2ca75356
bad=0; fail() { echo "FAIL: $*"; bad=1; }
D=VPFPChaos/Tracking; H=harness/tracking
[ "$(sha256sum $D/Statements.lean | cut -d' ' -f1)" = "$FROZEN" ] || fail "Statements.lean has changed"
if git rev-parse -q --verify origin/main > /dev/null; then
  o=$(git diff --name-only origin/main...HEAD | grep -vE '^vpfp-no-cutoff/lean/(VPFPChaos/Tracking/|harness/tracking/)' | head -5)
  [ -z "$o" ] || fail "files outside the job changed: $o"
fi
w=$(grep -rnE '\b(sorry|admit|native_decide)\b|^\s*(axiom|opaque|unsafe|extern|partial def)\b|implemented_by|import Mathlib\s*$' $D --include=*.lean \
  | grep -vE '/Open[^/]*\.lean:|^[^:]*:[0-9]+:\s*(--|/-|\*)|`(sorry|admit|native_decide)`' | head -5)
[ -z "$w" ] || fail "forbidden words: $w"
i=$(grep -rlE 'import VPFPChaos\.Tracking\.(\w+\.)*Open' $D --include=*.lean | grep -vE '/Open[^/]*\.lean$' | head -5)
[ -z "$i" ] || fail "finished files import open files: $i"
mods=$(find $D -name '*.lean' ! -name 'Open*' | sed 's#/#.#g; s/\.lean$//' | sort)
lake build $mods > /tmp/tracking-build.log 2>&1 || { fail "build"; grep -aE '^error' /tmp/tracking-build.log | head -5; }
# scan of the compiled files: no axiom, no sorryAx (files Open*.lean are not built here)
lake env lean --run $H/Scan.lean .lake/build/lib/lean/$D > /tmp/tracking-scan.log 2>&1
grep -vE '/Open[^/]*\.olean' /tmp/tracking-scan.log | grep -E '^(AXIOM|USES)' | head -5 | grep . && fail "axioms"
tail -1 /tmp/tracking-scan.log
if [ -f $D/Claims.lean ]; then
  t=$(mktemp -d); printf 'module\npublic import VPFPChaos.Tracking.Claims\n#check (VPFPChaos.Tracking.all_claims : VPFPChaos.Tracking.AllClaims)\n#print axioms VPFPChaos.Tracking.all_claims\n' > "$t/A.lean"
  lake env lean "$t/A.lean" 2>&1 | tee "$t/out"; grep -qE 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' "$t/out" || fail "axioms of all_claims"
fi
echo "files: $(echo "$mods" | wc -l) finished, $(find $D -name 'Open*.lean' | wc -l) open"
[ $bad = 0 ] && echo "check: PASS" || echo "check: FAIL"; exit $bad
